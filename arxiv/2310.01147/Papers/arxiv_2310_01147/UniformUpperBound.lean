module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Vishwas Kalani, Meghana M.
   Reddy, Wouter Meulemans, Bettina Speckmann, Miloš Stojaković, "Optimizing Symbol Visibility
   through Displacement", arXiv:2310.01147, https://arxiv.org/abs/2310.01147, DOI:
   https://doi.org/10.1016/j.amc.2025.129529. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01147.MonotoneStructure

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_01147.UniformZigzag

/-!
# Section 4: Asymptotic Upper Bound for Uniformly Spaced Squares

This module formalizes Theorem 2 (`thm:main_uniform`, `main.tex:397-402, 532-544`) of
`arXiv:2310.01147`, together with a compiling small-height counterexample
(`main_uniform_counterexample_small_height`) and a non-degenerate joint witness
(`main_uniform_nonvacuity_witness`).

## Main results

- `main_uniform_upper_bound` and `main_uniform_asymptotic` (Theorem 2 `thm:main_uniform`,
  `main.tex:397-402`): every uniformly spaced layout with `y (n - 1) - y 0 ≥ 8` and `k ≥ 400`
  has gap at most `1 / k + (w - 1) / (2 * k - 70 * (log₂ k + 1))`.
- `main_uniform_counterexample_small_height`: explicit small-height (`h = 2`) counterexample.
- `main_uniform_nonvacuity_witness`: non-degenerate joint witness inhabiting Theorem 2.
-/

public section

namespace Papers.arxiv_2310_01147

section UniformUpperBoundCore

variable {n : ℕ} {inst : StripInstance n}

/-- Universal type property below the top square `tStar`:
for any surviving square `a < tStar`, `x (q a) ≠ x (q (a + 1))`, and if `a` is type L
(`x (q a) < x (q (a + 1))`), then every surviving square `r` with `a < r ≤ tStar` and
`y (q r) ≤ y (q a) + 1` lies strictly right of `a` (and symmetrically for type R). -/
private theorem goodEnum_type_universal (L : Layout inst)
    (hoverlap : ∀ (a : Fin L.goodSquares.card) (ha : a.1 + 1 < L.goodSquares.card),
      inst.y (L.goodEnum ⟨a.1 + 1, ha⟩) - inst.y (L.goodEnum a) ≤ 1)
    {tStar : Fin L.goodSquares.card}
    (hbeh : ∀ a b, a < b → b ≤ tStar → L.goodLayout.behind a b)
    {a : Fin L.goodSquares.card} (ha : a < tStar) :
    let ha1 : a.1 + 1 < L.goodSquares.card := by have := Fin.lt_def.mp ha; omega
    L.x (L.goodEnum a) ≠ L.x (L.goodEnum ⟨a.1 + 1, ha1⟩) ∧
    (L.x (L.goodEnum a) < L.x (L.goodEnum ⟨a.1 + 1, ha1⟩) →
      ∀ r : Fin L.goodSquares.card, a < r → r ≤ tStar →
        inst.y (L.goodEnum r) ≤ inst.y (L.goodEnum a) + 1 →
          L.x (L.goodEnum a) < L.x (L.goodEnum r)) ∧
    (L.x (L.goodEnum ⟨a.1 + 1, ha1⟩) < L.x (L.goodEnum a) →
      ∀ r : Fin L.goodSquares.card, a < r → r ≤ tStar →
        inst.y (L.goodEnum r) ≤ inst.y (L.goodEnum a) + 1 →
          L.x (L.goodEnum r) < L.x (L.goodEnum a)) := by
  have ha1 : a.1 + 1 < L.goodSquares.card := by have := Fin.lt_def.mp ha; omega
  let next : Fin L.goodSquares.card := ⟨a.1 + 1, ha1⟩
  have hanext : a < next := Fin.lt_def.mpr (Nat.lt_succ_self a.1)
  have hnext_le : next ≤ tStar := Fin.le_def.mpr (Fin.lt_def.mp ha)
  have hbeh_next : L.behind (L.goodEnum a) (L.goodEnum next) :=
    (L.goodLayout_behind_iff a next).mp (hbeh a next hanext hnext_le)
  have hy_next_lt : inst.y (L.goodEnum a) < inst.y (L.goodEnum next) :=
    inst.hy_strictMono (L.goodEnum_strictMono hanext)
  have hy_next_le : inst.y (L.goodEnum next) ≤ inst.y (L.goodEnum a) + 1 := by
    linarith [hoverlap a ha1]
  have hnb := L.goodEnum_not_bad a
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    apply hnb
    rw [L.isBadSquare_iff]
    refine ⟨.topLeft, .topRight, by decide, ?_, ?_⟩
    · exact (L.cornerCovered_topLeft_iff _).mpr
        ⟨L.goodEnum next, hbeh_next, le_of_eq heq.symm, hy_next_lt, hy_next_le⟩
    · exact (L.cornerCovered_topRight_iff _).mpr
        ⟨L.goodEnum next, hbeh_next, le_of_eq heq, hy_next_lt, hy_next_le⟩
  · intro htypeL r har hrt hyr
    by_contra hle
    push Not at hle
    apply hnb
    rw [L.isBadSquare_iff]
    refine ⟨.topLeft, .topRight, by decide, ?_, ?_⟩
    · exact (L.cornerCovered_topLeft_iff _).mpr
        ⟨L.goodEnum r, (L.goodLayout_behind_iff a r).mp (hbeh a r har hrt), hle,
          inst.hy_strictMono (L.goodEnum_strictMono har), hyr⟩
    · exact (L.cornerCovered_topRight_iff _).mpr
        ⟨L.goodEnum next, hbeh_next, le_of_lt htypeL, hy_next_lt, hy_next_le⟩
  · intro htypeR r har hrt hyr
    by_contra hge
    push Not at hge
    apply hnb
    rw [L.isBadSquare_iff]
    refine ⟨.topLeft, .topRight, by decide, ?_, ?_⟩
    · exact (L.cornerCovered_topLeft_iff _).mpr
        ⟨L.goodEnum next, hbeh_next, le_of_lt htypeR, hy_next_lt, hy_next_le⟩
    · exact (L.cornerCovered_topRight_iff _).mpr
        ⟨L.goodEnum r, (L.goodLayout_behind_iff a r).mp (hbeh a r har hrt), hge,
          inst.hy_strictMono (L.goodEnum_strictMono har), hyr⟩

/-- Shared suffix-box protrusion bound on any contiguous block `[lo, hi]` of surviving squares
below `tStar` whose total vertical span is at most `1`:
there exists `dx : ℕ → ℝ` (nonnegative) such that every `j ∈ [lo, hi)` satisfies
`L.squareGap (q j) ≤ dx j + (y (q (j + 1)) - y (q j))`, and for every `mid ∈ [lo, hi]`,
`∑ j ∈ Ico lo mid, dx j` equals the drop in horizontal span from `[lo, hi]` to `[mid, hi]`. -/
private theorem contiguous_block_protrusion (L : Layout inst)
    (hoverlap : ∀ (a : Fin L.goodSquares.card) (ha : a.1 + 1 < L.goodSquares.card),
      inst.y (L.goodEnum ⟨a.1 + 1, ha⟩) - inst.y (L.goodEnum a) ≤ 1)
    {tStar : Fin L.goodSquares.card}
    (hbeh : ∀ a b, a < b → b ≤ tStar → L.goodLayout.behind a b)
    {lo hi : ℕ} (hlohi : lo ≤ hi) (hhi : hi ≤ tStar.1)
    (hyspan : inst.y (L.goodEnum ⟨hi, by omega⟩) - inst.y (L.goodEnum ⟨lo, by omega⟩) ≤ 1) :
    let m := L.goodSquares.card
    let S : ℕ → Finset (Fin m) := fun s ↦ Finset.univ.filter fun r ↦ s ≤ r.1 ∧ r.1 ≤ hi
    let hSne : ∀ s ≤ hi, (S s).Nonempty := fun s hs ↦
      ⟨⟨hi, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, le_rfl⟩⟩
    let xSpan : ℕ → ℝ := fun s ↦
      if hs : s ≤ hi then
        (S s).sup' (hSne s hs) (fun r ↦ L.x (L.goodEnum r)) -
          (S s).inf' (hSne s hs) (fun r ↦ L.x (L.goodEnum r))
      else 0
    let dx : ℕ → ℝ := fun j ↦ xSpan j - xSpan (j + 1)
    (∀ j, lo ≤ j → j < hi → 0 ≤ dx j) ∧
    (∀ (j : ℕ) (_hj1 : lo ≤ j) (hj2 : j < hi),
      L.squareGap (L.goodEnum ⟨j, by omega⟩) ≤
        dx j + (inst.y (L.goodEnum ⟨j + 1, by omega⟩) - inst.y (L.goodEnum ⟨j, by omega⟩))) ∧
    (∀ mid, lo ≤ mid → mid ≤ hi → ∑ j ∈ Finset.Ico lo mid, dx j = xSpan lo - xSpan mid) := by
  let m := L.goodSquares.card
  let S : ℕ → Finset (Fin m) := fun s ↦ Finset.univ.filter fun r ↦ s ≤ r.1 ∧ r.1 ≤ hi
  have hSne : ∀ s ≤ hi, (S s).Nonempty := fun s hs ↦
    ⟨⟨hi, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, le_rfl⟩⟩
  let xSpan : ℕ → ℝ := fun s ↦
    if hs : s ≤ hi then
      (S s).sup' (hSne s hs) (fun r ↦ L.x (L.goodEnum r)) -
        (S s).inf' (hSne s hs) (fun r ↦ L.x (L.goodEnum r))
    else 0
  let dx : ℕ → ℝ := fun j ↦ xSpan j - xSpan (j + 1)
  have hS_insert : ∀ (j : ℕ) (hj : j < hi), S j = insert ⟨j, by omega⟩ (S (j + 1)) := by
    intro j hj
    ext r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hdx_nonneg : ∀ j, lo ≤ j → j < hi → 0 ≤ dx j := by
    intro j _ hj
    have hsub : S (j + 1) ⊆ S j := by rw [hS_insert j hj]; exact Finset.subset_insert _ _
    have h1 : j ≤ hi := le_of_lt hj
    have h2 : j + 1 ≤ hi := hj
    simp only [dx, xSpan, h1, h2, ↓reduceDIte]
    have hsup := Finset.sup'_mono (fun r ↦ L.x (L.goodEnum r)) hsub (hSne (j + 1) h2)
    have hinf := Finset.inf'_mono (fun r ↦ L.x (L.goodEnum r)) hsub (hSne (j + 1) h2)
    linarith
  have hgap_bd : ∀ (j : ℕ) (hj1 : lo ≤ j) (hj2 : j < hi),
      L.squareGap (L.goodEnum ⟨j, by omega⟩) ≤
        dx j + (inst.y (L.goodEnum ⟨j + 1, by omega⟩) - inst.y (L.goodEnum ⟨j, by omega⟩)) := by
    intro j hj1 hj2
    let a : Fin m := ⟨j, by omega⟩
    let next : Fin m := ⟨j + 1, by omega⟩
    have hat : a < tStar := Fin.lt_def.mpr (by dsimp only [a]; omega)
    have htype := goodEnum_type_universal L hoverlap hbeh hat
    have h1 : j ≤ hi := le_of_lt hj2
    have h2 : j + 1 ≤ hi := hj2
    have hS_eq : S j = insert a (S (j + 1)) := hS_insert j hj2
    have hdx_eq : dx j =
        ((S j).sup' (hSne j h1) (fun r ↦ L.x (L.goodEnum r)) -
          (S j).inf' (hSne j h1) (fun r ↦ L.x (L.goodEnum r))) -
        ((S (j + 1)).sup' (hSne (j + 1) h2) (fun r ↦ L.x (L.goodEnum r)) -
          (S (j + 1)).inf' (hSne (j + 1) h2) (fun r ↦ L.x (L.goodEnum r))) := by
      simp only [dx, xSpan, h1, h2, ↓reduceDIte]
    have hy_next_lt : inst.y (L.goodEnum a) < inst.y (L.goodEnum next) :=
      inst.hy_strictMono (L.goodEnum_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j)))
    have hy_next_le : inst.y (L.goodEnum next) ≤ inst.y (L.goodEnum a) + 1 := by
      linarith [hoverlap a (by omega)]
    have hbeh_next : L.behind (L.goodEnum a) (L.goodEnum next) :=
      (L.goodLayout_behind_iff a next).mp (hbeh a next
        (Fin.lt_def.mpr (Nat.lt_succ_self j)) (Fin.le_def.mpr (by dsimp only [next]; omega)))
    have hmem_hi : ∀ r ∈ S (j + 1), a < r ∧ r ≤ tStar ∧
        inst.y (L.goodEnum r) ≤ inst.y (L.goodEnum a) + 1 := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have har : a < r := Fin.lt_def.mpr (by dsimp only [a]; omega)
      have hrt : r ≤ tStar := Fin.le_def.mpr (by omega)
      have hy_lo_a : inst.y (L.goodEnum ⟨lo, by omega⟩) ≤ inst.y (L.goodEnum a) :=
        inst.hy_strictMono.monotone (L.goodEnum_strictMono.monotone (Fin.le_def.mpr hj1))
      have hy_r_hi : inst.y (L.goodEnum r) ≤ inst.y (L.goodEnum ⟨hi, by omega⟩) :=
        inst.hy_strictMono.monotone (L.goodEnum_strictMono.monotone (Fin.le_def.mpr hr.2))
      exact ⟨har, hrt, by linarith⟩
    rcases lt_or_gt_of_ne htype.1 with htypeL | htypeR
    · -- Type L: x (q a) < x (q r) for ALL r ∈ S (j + 1)!
      obtain ⟨rMin, hrMin_mem, hrMin_eq⟩ :=
        Finset.exists_mem_eq_inf' (hSne (j + 1) h2) (fun r ↦ L.x (L.goodEnum r))
      have hall_gt : ∀ r ∈ S (j + 1), L.x (L.goodEnum a) < L.x (L.goodEnum r) := fun r hr ↦
        htype.2.1 htypeL r (hmem_hi r hr).1 (hmem_hi r hr).2.1 (hmem_hi r hr).2.2
      have hmin_gt : L.x (L.goodEnum a) < L.x (L.goodEnum rMin) := hall_gt rMin hrMin_mem
      have hinf_eq : (S j).inf' (hSne j h1) (fun r ↦ L.x (L.goodEnum r)) = L.x (L.goodEnum a) := by
        apply le_antisymm
        · exact Finset.inf'_le (fun r ↦ L.x (L.goodEnum r))
            (by rw [hS_eq]; exact Finset.mem_insert_self _ _)
        · rw [Finset.le_inf'_iff]
          intro r hr
          rw [hS_eq, Finset.mem_insert] at hr
          rcases hr with rfl | hr'
          · exact le_rfl
          · exact le_of_lt (hall_gt r hr')
      have hsup_eq : (S j).sup' (hSne j h1) (fun r ↦ L.x (L.goodEnum r)) =
          (S (j + 1)).sup' (hSne (j + 1) h2) (fun r ↦ L.x (L.goodEnum r)) := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro r hr
          rw [hS_eq, Finset.mem_insert] at hr
          rcases hr with rfl | hr'
          · exact le_trans (le_of_lt hmin_gt)
              (Finset.le_sup' (fun r ↦ L.x (L.goodEnum r)) hrMin_mem)
          · exact Finset.le_sup' (fun r ↦ L.x (L.goodEnum r)) hr'
        · exact Finset.sup'_mono (fun r ↦ L.x (L.goodEnum r))
            (by rw [hS_eq]; exact Finset.subset_insert _ _) (hSne (j + 1) h2)
      have hdx_val : dx j = L.x (L.goodEnum rMin) - L.x (L.goodEnum a) := by
        rw [hdx_eq, hinf_eq, hsup_eq, ← hrMin_eq]; ring
      have hT : L.visibleTopLen (L.goodEnum a) ≤ L.x (L.goodEnum rMin) - L.x (L.goodEnum a) :=
        L.visibleTopLen_le_sub_of_right
          ((L.goodLayout_behind_iff a rMin).mp
            (hbeh a rMin (hmem_hi rMin hrMin_mem).1 (hmem_hi rMin hrMin_mem).2.1))
          (le_of_lt hmin_gt)
          (inst.hy_strictMono (L.goodEnum_strictMono (hmem_hi rMin hrMin_mem).1))
          (hmem_hi rMin hrMin_mem).2.2
      have hR : L.visibleRightLen (L.goodEnum a) ≤
          inst.y (L.goodEnum next) - inst.y (L.goodEnum a) :=
        L.visibleRightLen_le_sub_of_above hbeh_next (le_of_lt htypeL) hy_next_lt
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum, hdx_val]
      linarith [L.visibleLeftLen_le_one (L.goodEnum a), L.visibleBottomLen_le_one (L.goodEnum a)]
    · -- Type R: x (q r) < x (q a) for ALL r ∈ S (j + 1)!
      obtain ⟨rMax, hrMax_mem, hrMax_eq⟩ :=
        Finset.exists_mem_eq_sup' (hSne (j + 1) h2) (fun r ↦ L.x (L.goodEnum r))
      have hall_lt : ∀ r ∈ S (j + 1), L.x (L.goodEnum r) < L.x (L.goodEnum a) := fun r hr ↦
        htype.2.2 htypeR r (hmem_hi r hr).1 (hmem_hi r hr).2.1 (hmem_hi r hr).2.2
      have hmax_lt : L.x (L.goodEnum rMax) < L.x (L.goodEnum a) := hall_lt rMax hrMax_mem
      have hsup_eq : (S j).sup' (hSne j h1) (fun r ↦ L.x (L.goodEnum r)) = L.x (L.goodEnum a) := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro r hr
          rw [hS_eq, Finset.mem_insert] at hr
          rcases hr with rfl | hr'
          · exact le_rfl
          · exact le_of_lt (hall_lt r hr')
        · exact Finset.le_sup' (fun r ↦ L.x (L.goodEnum r))
            (by rw [hS_eq]; exact Finset.mem_insert_self _ _)
      have hinf_eq : (S j).inf' (hSne j h1) (fun r ↦ L.x (L.goodEnum r)) =
          (S (j + 1)).inf' (hSne (j + 1) h2) (fun r ↦ L.x (L.goodEnum r)) := by
        apply le_antisymm
        · exact Finset.inf'_mono (fun r ↦ L.x (L.goodEnum r))
            (by rw [hS_eq]; exact Finset.subset_insert _ _) (hSne (j + 1) h2)
        · rw [Finset.le_inf'_iff]
          intro r hr
          rw [hS_eq, Finset.mem_insert] at hr
          rcases hr with rfl | hr'
          · exact le_trans (Finset.inf'_le (fun r ↦ L.x (L.goodEnum r)) hrMax_mem)
              (le_of_lt hmax_lt)
          · exact Finset.inf'_le (fun r ↦ L.x (L.goodEnum r)) hr'
      have hdx_val : dx j = L.x (L.goodEnum a) - L.x (L.goodEnum rMax) := by
        rw [hdx_eq, hinf_eq, hsup_eq, ← hrMax_eq]; ring
      have hT : L.visibleTopLen (L.goodEnum a) ≤ L.x (L.goodEnum a) - L.x (L.goodEnum rMax) :=
        L.visibleTopLen_le_sub_of_left
          ((L.goodLayout_behind_iff a rMax).mp
            (hbeh a rMax (hmem_hi rMax hrMax_mem).1 (hmem_hi rMax hrMax_mem).2.1))
          (le_of_lt hmax_lt)
          (inst.hy_strictMono (L.goodEnum_strictMono (hmem_hi rMax hrMax_mem).1))
          (hmem_hi rMax hrMax_mem).2.2
      have hL : L.visibleLeftLen (L.goodEnum a) ≤
          inst.y (L.goodEnum next) - inst.y (L.goodEnum a) :=
        L.visibleLeftLen_le_sub_of_above hbeh_next (le_of_lt htypeR) hy_next_lt
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum, hdx_val]
      linarith [L.visibleRightLen_le_one (L.goodEnum a), L.visibleBottomLen_le_one (L.goodEnum a)]
  have htel : ∀ mid, lo ≤ mid → mid ≤ hi →
      ∑ j ∈ Finset.Ico lo mid, dx j = xSpan lo - xSpan mid := by
    intro mid hlo_mid _
    have haux : ∀ d, ∑ j ∈ Finset.Ico lo (lo + d), dx j = xSpan lo - xSpan (lo + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show lo + (d + 1) = (lo + d) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), ih]
        simp only [dx]
        ring
    have heq : lo + (mid - lo) = mid := by omega
    simpa [heq] using haux (mid - lo)
  exact ⟨hdx_nonneg, hgap_bd, htel⟩

/-- Cardinality lower bound for original indices inside `[a, b]` that are both non-bad and directly
followed by a non-bad square (`(goodEnum (j + 1)).1 = (goodEnum j).1 + 1`). -/
private theorem count_good_pairs_in_Icc (L : Layout inst) {a b : ℕ} (hb : b < n)
    {B : ℝ} (hB : ({s : Fin n | a ≤ s.1 ∧ s.1 ≤ b ∧ L.IsBadSquare s}.ncard : ℝ) ≤ B) :
    let G : Finset (Fin L.goodSquares.card) :=
      Finset.univ.filter fun j ↦
        a ≤ (L.goodEnum j).1 ∧ (L.goodEnum j).1 < b ∧
        ∃ hnext : j.1 + 1 < L.goodSquares.card,
          (L.goodEnum ⟨j.1 + 1, hnext⟩).1 = (L.goodEnum j).1 + 1
    ((b - a : ℕ) : ℝ) - 2 * B ≤ (G.card : ℝ) := by
  classical
  let G : Finset (Fin L.goodSquares.card) :=
    Finset.univ.filter fun j ↦
      a ≤ (L.goodEnum j).1 ∧ (L.goodEnum j).1 < b ∧
      ∃ hnext : j.1 + 1 < L.goodSquares.card,
        (L.goodEnum ⟨j.1 + 1, hnext⟩).1 = (L.goodEnum j).1 + 1
  let Bad : Finset (Fin n) := Finset.univ.filter fun s ↦ a ≤ s.1 ∧ s.1 ≤ b ∧ L.IsBadSquare s
  have hBad_card : (Bad.card : ℝ) ≤ B := by
    have hset : ({s : Fin n | a ≤ s.1 ∧ s.1 ≤ b ∧ L.IsBadSquare s} : Set (Fin n)) =
        (Bad : Set (Fin n)) := by
      ext s; simp [Bad]
    rw [hset, Set.ncard_coe_finset] at hB
    exact hB
  let I : Finset (Fin n) := Finset.univ.filter fun s ↦ a ≤ s.1 ∧ s.1 < b
  have hI_card : I.card = b - a := by
    have hbij : I = (Finset.Ico a b).attach.image fun x ↦ (⟨x.1, by
        have := (Finset.mem_Ico.mp x.2).2; omega⟩ : Fin n) := by
      ext s
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨s.1, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact Finset.mem_Ico.mp hx
    rw [hbij, Finset.card_image_of_injective _ (fun x y h ↦
      Subtype.ext (by have := congrArg Fin.val h; exact this)),
      Finset.card_attach, Nat.card_Ico]
  -- Partition I into those where s is bad, s+1 is bad, or both s and s+1 are good (mapping to G).
  let Bad0 : Finset (Fin n) := I.filter fun s ↦ L.IsBadSquare s
  let Bad1 : Finset (Fin n) := I.filter fun s ↦
    ∃ hs : s.1 + 1 < n, L.IsBadSquare ⟨s.1 + 1, hs⟩
  let GoodPair : Finset (Fin n) := I.filter fun s ↦
    ¬ L.IsBadSquare s ∧ ∀ hs : s.1 + 1 < n, ¬ L.IsBadSquare ⟨s.1 + 1, hs⟩
  have hcov : I ⊆ Bad0 ∪ Bad1 ∪ GoodPair := by
    intro s hs
    by_cases h1 : L.IsBadSquare s
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h1⟩))
    · by_cases h2 : ∃ hsn : s.1 + 1 < n, L.IsBadSquare ⟨s.1 + 1, hsn⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, h2⟩))
      · push Not at h2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, h1, h2⟩)
  have hBad0_le : Bad0.card ≤ Bad.card := Finset.card_le_card fun s hs ↦ by
    simp only [Bad0, I, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hs.1.1, le_of_lt hs.1.2, hs.2⟩
  have hBad1_le : Bad1.card ≤ Bad.card := by
    let f : Fin n → Fin n := fun s ↦ if h : s.1 + 1 < n then ⟨s.1 + 1, h⟩ else s
    apply Finset.card_le_card_of_injOn f
    · intro s hs
      simp only [Finset.mem_coe, Bad1, I, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨⟨hs1, hs2⟩, hsn, hbad⟩
      simp only [Finset.mem_coe, Bad, Finset.mem_filter, Finset.mem_univ, true_and, f, hsn,
        ↓reduceDIte]
      exact ⟨by omega, by omega, hbad⟩
    · intro s₁ hs₁ s₂ hs₂ hfeq
      simp only [Finset.mem_coe, Bad1, I, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      have h1 : s₁.1 + 1 < n := hs₁.2.1
      have h2 : s₂.1 + 1 < n := hs₂.2.1
      simp only [f, h1, h2, ↓reduceDIte, Fin.mk.injEq] at hfeq
      exact Fin.ext (by omega)
  have hGood_le : GoodPair.card ≤ G.card := by
    let inv : Fin n → Fin L.goodSquares.card := fun s ↦
      if h : ¬ L.IsBadSquare s then (L.exists_goodEnum_eq h).choose
      else ⟨0, L.goodSquares_card_pos (by omega)⟩
    apply Finset.card_le_card_of_injOn inv
    · intro s hs
      simp only [Finset.mem_coe, GoodPair, I, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨⟨hs1, hs2⟩, hnb0, hnb1⟩
      have hsn : s.1 + 1 < n := by omega
      have hj_eq : L.goodEnum (inv s) = s := by
        simp only [inv, hnb0]
        exact (L.exists_goodEnum_eq hnb0).choose_spec
      obtain ⟨j1, hj1_eq⟩ := L.exists_goodEnum_eq (hnb1 hsn)
      have hj_lt_j1 : inv s < j1 := by
        by_contra hge; push Not at hge
        have hle := L.goodEnum_strictMono.monotone hge
        rw [hj_eq, hj1_eq] at hle
        have hval := Fin.le_def.mp hle
        dsimp only at hval
        omega
      have hnext_lt : (inv s).1 + 1 < L.goodSquares.card := by
        have := Fin.lt_def.mp hj_lt_j1; omega
      have hnext_eq : L.goodEnum ⟨(inv s).1 + 1, hnext_lt⟩ = ⟨s.1 + 1, hsn⟩ := by
        have h1 : s < L.goodEnum ⟨(inv s).1 + 1, hnext_lt⟩ := by
          have hstep : L.goodEnum (inv s) < L.goodEnum ⟨(inv s).1 + 1, hnext_lt⟩ :=
            L.goodEnum_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _))
          rwa [hj_eq] at hstep
        have h2 : L.goodEnum ⟨(inv s).1 + 1, hnext_lt⟩ ≤ ⟨s.1 + 1, hsn⟩ := by
          rw [← hj1_eq]
          exact L.goodEnum_strictMono.monotone (Fin.le_def.mpr (Fin.lt_def.mp hj_lt_j1))
        have hv1 := Fin.lt_def.mp h1
        have hv2 := Fin.le_def.mp h2
        dsimp only at hv2
        exact Fin.ext (show (L.goodEnum ⟨(inv s).1 + 1, hnext_lt⟩).1 = s.1 + 1 by omega)
      simp only [Finset.mem_coe, G, Finset.mem_filter, Finset.mem_univ, true_and, hj_eq]
      exact ⟨hs1, hs2, hnext_lt, by rw [hnext_eq]⟩
    · intro s₁ hs₁ s₂ hs₂ hinv
      simp only [Finset.mem_coe, GoodPair, Finset.mem_filter] at hs₁ hs₂
      have h1 : L.goodEnum (inv s₁) = s₁ := by
        simp only [inv, hs₁.2.1]
        exact (L.exists_goodEnum_eq hs₁.2.1).choose_spec
      have h2 : L.goodEnum (inv s₂) = s₂ := by
        simp only [inv, hs₂.2.1]
        exact (L.exists_goodEnum_eq hs₂.2.1).choose_spec
      rw [← h1, ← h2, hinv]
  have hcard_nat : b - a ≤ Bad.card + Bad.card + G.card := by
    calc b - a = I.card := hI_card.symm
      _ ≤ (Bad0 ∪ Bad1 ∪ GoodPair).card := Finset.card_le_card hcov
      _ ≤ (Bad0 ∪ Bad1).card + GoodPair.card := Finset.card_union_le _ _
      _ ≤ Bad0.card + Bad1.card + GoodPair.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ Bad.card + Bad.card + G.card := by omega
  have hcard_real : ((b - a : ℕ) : ℝ) ≤ (Bad.card : ℝ) + (Bad.card : ℝ) + (G.card : ℝ) := by
    exact_mod_cast hcard_nat
  linarith

/-- Discrete intermediate-value helper: if a predicate `P` is neither everywhere true nor
everywhere false on an integer interval `[a, b]`, there exist adjacent indices `r, r + 1 ∈ [a, b]`
with `P r ≠ P (r + 1)`. -/
private theorem exists_adj_flip (P : ℕ → Prop) {a b : ℕ} (_hab : a ≤ b)
    (h1 : ∃ x, a ≤ x ∧ x ≤ b ∧ P x) (h2 : ∃ y, a ≤ y ∧ y ≤ b ∧ ¬ P y) :
    ∃ r, a ≤ r ∧ r + 1 ≤ b ∧ ((P r ∧ ¬ P (r + 1)) ∨ (¬ P r ∧ P (r + 1))) := by
  by_contra hno
  push Not at hno
  have hconst : ∀ d, a + d ≤ b → (P (a + d) ↔ P a) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hstep := hno (a + d) (by omega) (by omega)
      have hiff : P (a + d) ↔ P (a + d + 1) :=
        ⟨fun hp ↦ hstep.1 hp, fun hp1 ↦ by by_contra hnp; exact hstep.2 hnp hp1⟩
      rw [show a + (d + 1) = a + d + 1 by omega]
      exact hiff.symm.trans hprev
  obtain ⟨x, hx1, hx2, hPx⟩ := h1
  obtain ⟨y, hy1, hy2, hPy⟩ := h2
  have hax : P x ↔ P a := by
    have h := hconst (x - a) (by omega)
    rwa [show a + (x - a) = x by omega] at h
  have hay : P y ↔ P a := by
    have h := hconst (y - a) (by omega)
    rwa [show a + (y - a) = y by omega] at h
  exact hPy (hay.mpr (hax.mp hPx))

/-- Weighted-sum averaging helper: if `C * g ≤ W + C * (1 / k)` with `0 < D ≤ C` and `0 ≤ W`,
then `g ≤ 1 / k + W / D`. -/
private theorem gap_le_of_weighted_bound {g W k C D : ℝ}
    (hW : 0 ≤ W) (hD : 0 < D) (hDC : D ≤ C) (hsum : C * g ≤ W + C * (1 / k)) :
    g ≤ 1 / k + W / D := by
  have hC : 0 < C := lt_of_lt_of_le hD hDC
  have hdiv1 : g ≤ 1 / k + W / C := by
    have h := (le_div_iff₀ hC).mpr (by linarith : g * C ≤ (1 / k) * C + W)
    have hring : ((1 / k) * C + W) / C = 1 / k + W / C := by field_simp
    linarith
  have hdiv2 : W / C ≤ W / D := div_le_div_of_nonneg_left hW hD hDC
  linarith

/-- Half-instance upper bound (`main.tex:532-544`):
in a `1/k`-reasonable uniformly spaced layout where the top square lies at height at least
`y 0 + 4` and `k` satisfies both thresholds, the layout gap is at most
`1 / k + (w - 1) / (2 * k - 70 * (log₂ k + 1))`. -/
private theorem uniform_gap_le_of_top_high {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k))
    (hk1 : 6 * (Real.logb 2 k + 1) < k - 2)
    (hk2 : 70 * (Real.logb 2 k + 1) < 2 * k)
    (htop : inst.y ⟨0, hn⟩ + 4 ≤ inst.y (L.top hn)) :
    L.gap hn ≤ 1 / k + (inst.w - 1) / (2 * k - 70 * (Real.logb 2 k + 1)) := by
  classical
  let q := L.goodEnum
  let m := L.goodSquares.card
  have hm_pos : 0 < m := L.goodSquares_card_pos hn
  let tStar : Fin m := L.goodLayout.top hm_pos
  have htStar_y : inst.y ⟨0, hn⟩ + 4 ≤ inst.y (q tStar) := by
    have htop_eq : q tStar = L.top hn := L.goodEnum_top_eq hn
    rwa [htop_eq]
  have hmon := monotone_after_removing_badSquares hu hk hn L hreas hk1
  have hbeh : ∀ a b : Fin m, a < b → b ≤ tStar → L.goodLayout.behind a b := hmon.2.2.1
  have hoverlap : ∀ (a : Fin m) (ha : a.1 + 1 < m),
      inst.y (q ⟨a.1 + 1, ha⟩) - inst.y (q a) ≤ 1 := fun a ha ↦
    (L.goodEnum_step_le hu hk hn hreas hk1 ha).2
  have hk_pos : 0 < k := by linarith
  have hlog_ge : 1 ≤ Real.logb 2 k := by
    have h1 : Real.logb 2 2 ≤ Real.logb 2 k :=
      Real.logb_le_logb_of_le one_lt_two (by norm_num) hk
    simpa [Real.logb_self_eq_one one_lt_two] using h1
  have hden_pos : 0 < 2 * k - 70 * (Real.logb 2 k + 1) := by linarith
  have hW_nonneg : 0 ≤ inst.w - 1 := by linarith [inst.hw_gt]
  -- Middle window [y 0 + 1, y 0 + 3] in original index coordinates: [sLo, sHi].
  let sLo : ℕ := Nat.ceil k
  let sHi : ℕ := Nat.floor (3 * k)
  have hsHi_lt_top : sHi < (q tStar).1 := by
    have hdiff := hu.y_sub_eq ⟨0, hn⟩ (q tStar)
    have h1 : 4 * k ≤ ((q tStar).1 : ℝ) := by
      have hdiv : 4 ≤ ((q tStar).1 : ℝ) / k := by
        simp only [Nat.cast_zero, sub_zero] at hdiff
        linarith
      exact (le_div_iff₀ hk_pos).mp hdiv
    have h2 : (sHi : ℝ) ≤ 3 * k := Nat.floor_le (by linarith)
    have h3 : (sHi : ℝ) < ((q tStar).1 : ℝ) := by linarith
    exact Nat.cast_lt.mp h3
  have hsHi_lt_n : sHi < n := lt_trans hsHi_lt_top (q tStar).2
  have hsLo_lt_sHi : sLo < sHi := by
    have h1 : (sLo : ℝ) < k + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : 3 * k - 1 < (sHi : ℝ) := by linarith [Nat.lt_floor_add_one (3 * k)]
    have h3 : (sLo : ℝ) < (sHi : ℝ) := by linarith
    exact Nat.cast_lt.mp h3
  -- Count bad squares and good consecutive pairs inside [sLo, sHi].
  have hBadM : ({s : Fin n | sLo ≤ s.1 ∧ s.1 ≤ sHi ∧ L.IsBadSquare s}.ncard : ℝ) ≤
      18 * (Real.logb 2 k + 1) := by
    have hsub : {s : Fin n | sLo ≤ s.1 ∧ s.1 ≤ sHi ∧ L.IsBadSquare s} ⊆
        {s : Fin n | inst.y ⟨0, hn⟩ + 1 ≤ inst.y s ∧
          inst.y s ≤ inst.y ⟨0, hn⟩ + 3 ∧ L.IsBadSquare s} := by
      rintro s ⟨h1, h2, hbad⟩
      have hdiff := hu.y_sub_eq ⟨0, hn⟩ s
      simp only [Nat.cast_zero, sub_zero] at hdiff
      have hlo_y : 1 ≤ (s.1 : ℝ) / k := by
        rw [one_le_div hk_pos]
        exact le_trans (Nat.le_ceil k) (Nat.cast_le.mpr h1)
      have hhi_y : (s.1 : ℝ) / k ≤ 3 := by
        rw [div_le_iff₀ hk_pos]
        exact le_trans (Nat.cast_le.mpr h2) (Nat.floor_le (by linarith))
      exact ⟨by linarith, by linarith, hbad⟩
    have hle : ({s : Fin n | sLo ≤ s.1 ∧ s.1 ≤ sHi ∧ L.IsBadSquare s}.ncard : ℝ) ≤
        ({s : Fin n | inst.y ⟨0, hn⟩ + 1 ≤ inst.y s ∧
          inst.y s ≤ inst.y ⟨0, hn⟩ + 3 ∧ L.IsBadSquare s}.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub)
    have hwin := card_badSquares_twoWindow_le hu hk hn L hreas
      (lo := inst.y ⟨0, hn⟩ + 1) (hi := inst.y ⟨0, hn⟩ + 3) (by linarith)
    linarith
  let GM : Finset (Fin m) := Finset.univ.filter fun j ↦
    sLo ≤ (q j).1 ∧ (q j).1 < sHi ∧
    ∃ hnext : j.1 + 1 < m, (q ⟨j.1 + 1, hnext⟩).1 = (q j).1 + 1
  have hGM_card : 2 * k - 70 * (Real.logb 2 k + 1) ≤ (GM.card : ℝ) := by
    have hcnt := count_good_pairs_in_Icc L hsHi_lt_n hBadM
    have h1 : (sLo : ℝ) < k + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : 3 * k - 1 < (sHi : ℝ) := by linarith [Nat.lt_floor_add_one (3 * k)]
    have hsub_cast : ((sHi - sLo : ℕ) : ℝ) = (sHi : ℝ) - (sLo : ℝ) :=
      Nat.cast_sub (le_of_lt hsLo_lt_sHi)
    linarith
  have hGM_ne : GM.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (GM.card : ℝ) := by linarith
    exact Nat.cast_pos.mp hpos)
  let JM : Finset (Fin m) := Finset.univ.filter fun j ↦ sLo ≤ (q j).1 ∧ (q j).1 ≤ sHi
  have hGM_sub_JM : GM ⊆ JM := fun j hj ↦ by
    simp only [GM, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [JM, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj.1, le_of_lt hj.2.1⟩
  have hJM_ne : JM.Nonempty := hGM_ne.mono hGM_sub_JM
  have hJM_lt_top : ∀ j ∈ JM, j < tStar := fun j hj ↦ by
    simp only [JM, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hge; push Not at hge
    have hle : (q tStar).1 ≤ (q j).1 := Fin.le_def.mp (L.goodEnum_strictMono.monotone hge)
    omega
  let jMin : Fin m := JM.min' hJM_ne
  let jMax : Fin m := JM.max' hJM_ne
  have hjMin_le_jMax : jMin.1 ≤ jMax.1 :=
    Fin.le_def.mp (Finset.min'_le JM jMax (Finset.max'_mem JM hJM_ne))
  have hjMax_lt_top : jMax < tStar := hJM_lt_top jMax (Finset.max'_mem JM hJM_ne)
  have hIcc_in_JM : ∀ r : ℕ, jMin.1 ≤ r → r ≤ jMax.1 → ∃ hr : r < m, ⟨r, hr⟩ ∈ JM := by
    intro r hr1 hr2
    have hr_lt : r < m := by omega
    refine ⟨hr_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · have h1 : sLo ≤ (q jMin).1 := (Finset.mem_filter.mp (Finset.min'_mem JM hJM_ne)).2.1
      have h2 : (q jMin).1 ≤ (q ⟨r, hr_lt⟩).1 :=
        Fin.le_def.mp (L.goodEnum_strictMono.monotone (Fin.le_def.mpr hr1 : jMin ≤ ⟨r, hr_lt⟩))
      omega
    · have h1 : (q jMax).1 ≤ sHi := (Finset.mem_filter.mp (Finset.max'_mem JM hJM_ne)).2.2
      have h2 : (q ⟨r, hr_lt⟩).1 ≤ (q jMax).1 :=
        Fin.le_def.mp (L.goodEnum_strictMono.monotone (Fin.le_def.mpr hr2 : ⟨r, hr_lt⟩ ≤ jMax))
      omega
  -- Define type L on indices r < m - 1: x (q r) < x (q (r + 1)).
  let typeL : ℕ → Prop := fun r ↦
    ∃ hr1 : r + 1 < m, L.x (q ⟨r, by omega⟩) < L.x (q ⟨r + 1, hr1⟩)
  by_cases hallL : ∀ r, jMin.1 ≤ r → r ≤ jMax.1 → typeL r
  · -- Case 1a: all squares in JM are type L.
    let f : ℕ → ℝ := fun r ↦
      if hr : r + 1 < m then L.x (q ⟨r + 1, hr⟩) - L.x (q ⟨r, by omega⟩) else 0
    have hsum_dx : ∑ j ∈ GM, f j.1 ≤ inst.w - 1 := by
      have hf_nonneg : ∀ r ∈ Finset.Ico jMin.1 jMax.1, 0 ≤ f r := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        obtain ⟨hr1, hlt⟩ := hallL r hr.1 (le_of_lt hr.2)
        simp only [f, hr1, ↓reduceDIte]
        linarith
      have htel : ∑ r ∈ Finset.Ico jMin.1 jMax.1, f r = L.x (q jMax) - L.x (q jMin) := by
        have haux : ∀ d (hd : jMin.1 + d ≤ jMax.1),
            ∑ r ∈ Finset.Ico jMin.1 (jMin.1 + d), f r =
              L.x (q ⟨jMin.1 + d, by omega⟩) - L.x (q jMin) := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hstep : ∑ r ∈ Finset.Ico jMin.1 (jMin.1 + (d + 1)), f r =
                (∑ r ∈ Finset.Ico jMin.1 (jMin.1 + d), f r) + f (jMin.1 + d) := by
              rw [show jMin.1 + (d + 1) = (jMin.1 + d) + 1 by omega,
                Finset.sum_Ico_succ_top (by omega)]
            rw [hstep, ih (by omega)]
            have hr1 : jMin.1 + d + 1 < m := by omega
            have hfin : (⟨jMin.1 + d + 1, hr1⟩ : Fin m) = ⟨jMin.1 + (d + 1), by omega⟩ :=
              Fin.ext (show jMin.1 + d + 1 = jMin.1 + (d + 1) by omega)
            simp only [f, hr1, ↓reduceDIte, hfin]
            ring
        have h := haux (jMax.1 - jMin.1) (by omega)
        have heq1 : jMin.1 + (jMax.1 - jMin.1) = jMax.1 := by omega
        have hfin : (⟨jMin.1 + (jMax.1 - jMin.1), by omega⟩ : Fin m) = jMax := Fin.ext heq1
        simpa [heq1, hfin] using h
      have himg_sub : GM.image Fin.val ⊆ Finset.Ico jMin.1 jMax.1 := by
        intro r hr
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_Ico]
        have hjJM : j ∈ JM := hGM_sub_JM hj
        have h1 : jMin.1 ≤ j.1 := Fin.le_def.mp (Finset.min'_le JM j hjJM)
        simp only [GM, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨_, hj_lt, hnext, hnext_eq⟩ := hj
        have hnext_JM : (⟨j.1 + 1, hnext⟩ : Fin m) ∈ JM :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
        have h2 : j.1 + 1 ≤ jMax.1 := Fin.le_def.mp (Finset.le_max' JM _ hnext_JM)
        exact ⟨h1, by omega⟩
      have hsum_eq : ∑ j ∈ GM, f j.1 = ∑ r ∈ GM.image Fin.val, f r :=
        (Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)).symm
      rw [hsum_eq]
      calc ∑ r ∈ GM.image Fin.val, f r
          ≤ ∑ r ∈ Finset.Ico jMin.1 jMax.1, f r :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun r hr _ ↦ hf_nonneg r hr)
        _ = L.x (q jMax) - L.x (q jMin) := htel
        _ ≤ inst.w - 1 := L.x_sub_le_w_sub_one (q jMax) (q jMin)
    have hterm : ∀ j ∈ GM, L.gap hn ≤ f j.1 + 1 / k := by
      intro j hj
      have hjJM : j ∈ JM := hGM_sub_JM hj
      have hjt : j < tStar := hJM_lt_top j hjJM
      have hnext : j.1 + 1 < m := by have := Fin.lt_def.mp hjt; omega
      have hj1 : jMin.1 ≤ j.1 := Fin.le_def.mp (Finset.min'_le JM j hjJM)
      have hj2 : j.1 ≤ jMax.1 := Fin.le_def.mp (Finset.le_max' JM j hjJM)
      obtain ⟨_, htypeL⟩ := hallL j.1 hj1 hj2
      simp only [GM, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨_, _, _, hnext_eq⟩ := hj
      have hbeh_next : L.behind (q j) (q ⟨j.1 + 1, hnext⟩) :=
        (L.goodLayout_behind_iff j ⟨j.1 + 1, hnext⟩).mp
          (hbeh j ⟨j.1 + 1, hnext⟩ (Fin.lt_def.mpr (Nat.lt_succ_self j.1))
            (Fin.le_def.mpr (Fin.lt_def.mp hjt)))
      have hy_eq : inst.y (q ⟨j.1 + 1, hnext⟩) - inst.y (q j) = 1 / k := by
        have hd := hu.y_sub_eq (q j) (q ⟨j.1 + 1, hnext⟩)
        rw [hnext_eq, Nat.cast_add, Nat.cast_one] at hd
        rw [hd]; ring
      have hy_lt : inst.y (q j) < inst.y (q ⟨j.1 + 1, hnext⟩) := by
        have : 0 < 1 / k := by positivity
        linarith
      have hy_le : inst.y (q ⟨j.1 + 1, hnext⟩) ≤ inst.y (q j) + 1 := by
        linarith [hoverlap j hnext]
      have hT := L.visibleTopLen_le_sub_of_right hbeh_next (le_of_lt htypeL) hy_lt hy_le
      have hR := L.visibleRightLen_le_sub_of_above hbeh_next (le_of_lt htypeL) hy_lt
      have hgap := L.gap_le hn (q j)
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap
      have hfj : f j.1 = L.x (q ⟨j.1 + 1, hnext⟩) - L.x (q j) := by
        simp only [f, hnext, ↓reduceDIte, Fin.eta]
      rw [hfj]
      linarith [L.visibleLeftLen_le_one (q j), L.visibleBottomLen_le_one (q j)]
    have hsum_gap : (GM.card : ℝ) * L.gap hn ≤ (inst.w - 1) + (GM.card : ℝ) * (1 / k) := by
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul] at h1
      linarith
    exact gap_le_of_weighted_bound hW_nonneg hden_pos hGM_card hsum_gap
  · by_cases hallR : ∀ r, jMin.1 ≤ r → r ≤ jMax.1 → ¬ typeL r
    · -- Case 1b: all squares in JM are type R.
      have hallR_lt : ∀ (r : ℕ) (hr1 : jMin.1 ≤ r) (hr2 : r ≤ jMax.1) (hnext : r + 1 < m),
          L.x (q ⟨r + 1, hnext⟩) < L.x (q ⟨r, by omega⟩) := by
        intro r hr1 hr2 hnext
        obtain ⟨hr_lt, hr_JM⟩ := hIcc_in_JM r hr1 hr2
        have hne := (goodEnum_type_universal L hoverlap hbeh (hJM_lt_top ⟨r, hr_lt⟩ hr_JM)).1
        have hnotL := hallR r hr1 hr2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd ⟨hnext, hlt⟩ hnotL
        · exact hgt
      let f : ℕ → ℝ := fun r ↦
        if hr : r + 1 < m then L.x (q ⟨r, by omega⟩) - L.x (q ⟨r + 1, hr⟩) else 0
      have hsum_dx : ∑ j ∈ GM, f j.1 ≤ inst.w - 1 := by
        have hf_nonneg : ∀ r ∈ Finset.Ico jMin.1 jMax.1, 0 ≤ f r := by
          intro r hr
          rw [Finset.mem_Ico] at hr
          have hr1 : r + 1 < m := by omega
          have hlt := hallR_lt r hr.1 (le_of_lt hr.2) hr1
          simp only [f, hr1, ↓reduceDIte]
          linarith
        have htel : ∑ r ∈ Finset.Ico jMin.1 jMax.1, f r = L.x (q jMin) - L.x (q jMax) := by
          have haux : ∀ d (hd : jMin.1 + d ≤ jMax.1),
              ∑ r ∈ Finset.Ico jMin.1 (jMin.1 + d), f r =
                L.x (q jMin) - L.x (q ⟨jMin.1 + d, by omega⟩) := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              have hstep : ∑ r ∈ Finset.Ico jMin.1 (jMin.1 + (d + 1)), f r =
                  (∑ r ∈ Finset.Ico jMin.1 (jMin.1 + d), f r) + f (jMin.1 + d) := by
                rw [show jMin.1 + (d + 1) = (jMin.1 + d) + 1 by omega,
                  Finset.sum_Ico_succ_top (by omega)]
              rw [hstep, ih (by omega)]
              have hr1 : jMin.1 + d + 1 < m := by omega
              have hfin : (⟨jMin.1 + d + 1, hr1⟩ : Fin m) = ⟨jMin.1 + (d + 1), by omega⟩ :=
                Fin.ext (show jMin.1 + d + 1 = jMin.1 + (d + 1) by omega)
              simp only [f, hr1, ↓reduceDIte, hfin]
              ring
          have h := haux (jMax.1 - jMin.1) (by omega)
          have heq1 : jMin.1 + (jMax.1 - jMin.1) = jMax.1 := by omega
          have hfin : (⟨jMin.1 + (jMax.1 - jMin.1), by omega⟩ : Fin m) = jMax := Fin.ext heq1
          simpa [heq1, hfin] using h
        have himg_sub : GM.image Fin.val ⊆ Finset.Ico jMin.1 jMax.1 := by
          intro r hr
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          rw [Finset.mem_Ico]
          have hjJM : j ∈ JM := hGM_sub_JM hj
          have h1 : jMin.1 ≤ j.1 := Fin.le_def.mp (Finset.min'_le JM j hjJM)
          simp only [GM, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨_, hj_lt, hnext, hnext_eq⟩ := hj
          have hnext_JM : (⟨j.1 + 1, hnext⟩ : Fin m) ∈ JM :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
          have h2 : j.1 + 1 ≤ jMax.1 := Fin.le_def.mp (Finset.le_max' JM _ hnext_JM)
          exact ⟨h1, by omega⟩
        have hsum_eq : ∑ j ∈ GM, f j.1 = ∑ r ∈ GM.image Fin.val, f r :=
          (Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)).symm
        rw [hsum_eq]
        calc ∑ r ∈ GM.image Fin.val, f r
            ≤ ∑ r ∈ Finset.Ico jMin.1 jMax.1, f r :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun r hr _ ↦ hf_nonneg r hr)
          _ = L.x (q jMin) - L.x (q jMax) := htel
          _ ≤ inst.w - 1 := L.x_sub_le_w_sub_one (q jMin) (q jMax)
      have hterm : ∀ j ∈ GM, L.gap hn ≤ f j.1 + 1 / k := by
        intro j hj
        have hjJM : j ∈ JM := hGM_sub_JM hj
        have hjt : j < tStar := hJM_lt_top j hjJM
        have hnext : j.1 + 1 < m := by have := Fin.lt_def.mp hjt; omega
        have hj1 : jMin.1 ≤ j.1 := Fin.le_def.mp (Finset.min'_le JM j hjJM)
        have hj2 : j.1 ≤ jMax.1 := Fin.le_def.mp (Finset.le_max' JM j hjJM)
        have htypeR := hallR_lt j.1 hj1 hj2 hnext
        simp only [GM, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨_, _, _, hnext_eq⟩ := hj
        have hbeh_next : L.behind (q j) (q ⟨j.1 + 1, hnext⟩) :=
          (L.goodLayout_behind_iff j ⟨j.1 + 1, hnext⟩).mp
            (hbeh j ⟨j.1 + 1, hnext⟩ (Fin.lt_def.mpr (Nat.lt_succ_self j.1))
              (Fin.le_def.mpr (Fin.lt_def.mp hjt)))
        have hy_eq : inst.y (q ⟨j.1 + 1, hnext⟩) - inst.y (q j) = 1 / k := by
          have hd := hu.y_sub_eq (q j) (q ⟨j.1 + 1, hnext⟩)
          rw [hnext_eq, Nat.cast_add, Nat.cast_one] at hd
          rw [hd]; ring
        have hy_lt : inst.y (q j) < inst.y (q ⟨j.1 + 1, hnext⟩) := by
          have : 0 < 1 / k := by positivity
          linarith
        have hy_le : inst.y (q ⟨j.1 + 1, hnext⟩) ≤ inst.y (q j) + 1 := by
          linarith [hoverlap j hnext]
        have hT := L.visibleTopLen_le_sub_of_left hbeh_next (le_of_lt htypeR) hy_lt hy_le
        have hL := L.visibleLeftLen_le_sub_of_above hbeh_next (le_of_lt htypeR) hy_lt
        have hgap := L.gap_le hn (q j)
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap
        have hfj : f j.1 = L.x (q j) - L.x (q ⟨j.1 + 1, hnext⟩) := by
          simp only [f, hnext, ↓reduceDIte, Fin.eta]
        rw [hfj]
        linarith [L.visibleRightLen_le_one (q j), L.visibleBottomLen_le_one (q j)]
      have hsum_gap : (GM.card : ℝ) * L.gap hn ≤ (inst.w - 1) + (GM.card : ℝ) * (1 / k) := by
        have h1 := Finset.sum_le_sum hterm
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul] at h1
        linarith
      exact gap_le_of_weighted_bound hW_nonneg hden_pos hGM_card hsum_gap
    · -- Case 2: two consecutive squares i, i + 1 in JM have different types!
      push Not at hallL hallR
      obtain ⟨r₁, hr₁1, hr₁2, hnotL₁⟩ := hallL
      obtain ⟨r₂, hr₂1, hr₂2, hL₂⟩ := hallR
      obtain ⟨iIdx, hi1, hi2, hflip⟩ :=
        exists_adj_flip typeL hjMin_le_jMax ⟨r₂, hr₂1, hr₂2, hL₂⟩ ⟨r₁, hr₁1, hr₁2, hnotL₁⟩
      obtain ⟨hi_lt, hi_JM⟩ := hIcc_in_JM iIdx hi1 (by omega)
      obtain ⟨hi1_lt, hi1_JM⟩ := hIcc_in_JM (iIdx + 1) (by omega) hi2
      let i : Fin m := ⟨iIdx, hi_lt⟩
      let i1 : Fin m := ⟨iIdx + 1, hi1_lt⟩
      have hit : i < tStar := hJM_lt_top i hi_JM
      have hi1t : i1 < tStar := hJM_lt_top i1 hi1_JM
      have hi_mem := (Finset.mem_filter.mp hi_JM).2
      have hi1_mem := (Finset.mem_filter.mp hi1_JM).2
      set bGap : ℕ := (q i1).1 - (q i).1 - 1
      have hbGap_le : (bGap : ℝ) ≤ 6 * (Real.logb 2 k + 1) :=
        (L.goodEnum_step_le hu hk hn hreas hk1 (a := i) hi1_lt).1
      have hi_lt_i1 : (q i).1 < (q i1).1 :=
        Fin.lt_def.mp (L.goodEnum_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self iIdx)))
      have hi_y_ge : inst.y ⟨0, hn⟩ + 1 ≤ inst.y (q i) := by
        have hd := hu.y_sub_eq ⟨0, hn⟩ (q i)
        simp only [Nat.cast_zero, sub_zero] at hd
        have h1 : 1 ≤ ((q i).1 : ℝ) / k := by
          rw [one_le_div hk_pos]
          exact le_trans (Nat.le_ceil k) (Nat.cast_le.mpr hi_mem.1)
        linarith
      have hi_y_le : inst.y (q i) ≤ inst.y ⟨0, hn⟩ + 3 := by
        have hd := hu.y_sub_eq ⟨0, hn⟩ (q i)
        simp only [Nat.cast_zero, sub_zero] at hd
        have h1 : ((q i).1 : ℝ) / k ≤ 3 := by
          rw [div_le_iff₀ hk_pos]
          exact le_trans (Nat.cast_le.mpr hi_mem.2) (Nat.floor_le (by linarith))
        linarith
      have hi1_y_ge : inst.y ⟨0, hn⟩ + 1 ≤ inst.y (q i1) :=
        le_trans hi_y_ge (le_of_lt (inst.hy_strictMono
          (L.goodEnum_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self iIdx) : i < i1))))
      -- Key sandwich: any surviving square r > i1 with r ≤ tStar and y (q r) ≤ y (q i) + 1
      -- has x (q r) strictly between x (q i) and x (q i1)!
      have hbetween_x : ∀ r : Fin m, i1 < r → r ≤ tStar →
          inst.y (q r) ≤ inst.y (q i) + 1 →
          min (L.x (q i)) (L.x (q i1)) ≤ L.x (q r) ∧
          L.x (q r) ≤ max (L.x (q i)) (L.x (q i1)) := by
        intro r hr1 hr2 hry
        have hri : i < r := lt_trans (Fin.lt_def.mpr (Nat.lt_succ_self iIdx) : i < i1) hr1
        have hy_i1 : inst.y (q r) ≤ inst.y (q i1) + 1 := by
          linarith [inst.hy_strictMono
            (L.goodEnum_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self iIdx) : i < i1))]
        have hui := goodEnum_type_universal L hoverlap hbeh hit
        have hui1 := goodEnum_type_universal L hoverlap hbeh hi1t
        rcases hflip with ⟨hLi, hnotLi1⟩ | ⟨hnotLi, hLi1⟩
        · obtain ⟨_, hxi⟩ := hLi
          have hxi1 : L.x (q ⟨i1.1 + 1, by have := Fin.lt_def.mp hi1t; omega⟩) < L.x (q i1) := by
            rcases lt_or_gt_of_ne hui1.1 with hlt | hgt
            · exact absurd ⟨by have := Fin.lt_def.mp hi1t; omega, hlt⟩ hnotLi1
            · exact hgt
          have h1 : L.x (q i) < L.x (q r) := hui.2.1 hxi r hri hr2 hry
          have h2 : L.x (q r) < L.x (q i1) := hui1.2.2 hxi1 r hr1 hr2 hy_i1
          exact ⟨le_trans (min_le_left _ _) (le_of_lt h1),
            le_trans (le_of_lt h2) (le_max_right _ _)⟩
        · obtain ⟨_, hxi1⟩ := hLi1
          have hxi : L.x (q i1) < L.x (q i) := by
            rcases lt_or_gt_of_ne hui.1 with hlt | hgt
            · exact absurd ⟨hi1_lt, hlt⟩ hnotLi
            · exact hgt
          have h1 : L.x (q r) < L.x (q i) := hui.2.2 hxi r hri hr2 hry
          have h2 : L.x (q i1) < L.x (q r) := hui1.2.1 hxi1 r hr1 hr2 hy_i1
          exact ⟨le_trans (min_le_right _ _) (le_of_lt h2),
            le_trans (le_of_lt h1) (le_max_left _ _)⟩
      -- Upper window [aU, bU]: original indices strictly above q i1 up to q i + ⌊k⌋₊.
      let fk : ℕ := Nat.floor k
      have hfk_le : (fk : ℝ) ≤ k := Nat.floor_le (by linarith)
      have hfk_gt : k - 1 < (fk : ℝ) := by linarith [Nat.lt_floor_add_one k]
      let aU : ℕ := (q i1).1 + 1
      let bU : ℕ := (q i).1 + fk
      have hbU_le_top : bU ≤ (q tStar).1 := by
        have hd := hu.y_sub_eq (q i) (q tStar)
        have h1 : 1 ≤ (((q tStar).1 : ℝ) - ((q i).1 : ℝ)) / k := by linarith
        have h2 : k ≤ ((q tStar).1 : ℝ) - ((q i).1 : ℝ) := (one_le_div hk_pos).mp h1
        have h3 : (bU : ℝ) ≤ ((q tStar).1 : ℝ) := by
          simp only [bU, Nat.cast_add]; linarith
        exact Nat.cast_le.mp h3
      have hbU_lt_n : bU < n := lt_of_le_of_lt hbU_le_top (q tStar).2
      have haU_le_bU : aU ≤ bU := by
        have h1 : (bGap : ℝ) + 2 < (fk : ℝ) := by linarith
        have h2 : bGap + 2 ≤ fk := by
          have : ((bGap + 2 : ℕ) : ℝ) < (fk : ℝ) := by push_cast; linarith
          exact le_of_lt (Nat.cast_lt.mp this)
        omega
      have hBadU : ({s : Fin n | aU ≤ s.1 ∧ s.1 ≤ bU ∧ L.IsBadSquare s}.ncard : ℝ) ≤
          12 * (Real.logb 2 k + 1) := by
        have hsub : {s : Fin n | aU ≤ s.1 ∧ s.1 ≤ bU ∧ L.IsBadSquare s} ⊆
            {s : Fin n | inst.y (q i) ≤ inst.y s ∧
              inst.y s ≤ inst.y (q i) + 1 ∧ L.IsBadSquare s} := by
          rintro s ⟨h1, h2, hbad⟩
          have hd := hu.y_sub_eq (q i) s
          have hlo_s : inst.y (q i) ≤ inst.y s :=
            inst.hy_strictMono.monotone (Fin.le_def.mpr (by omega))
          have hhi_s : ((s.1 : ℝ) - ((q i).1 : ℝ)) / k ≤ 1 := by
            rw [div_le_one hk_pos]
            have hcast : (s.1 : ℝ) ≤ ((q i).1 : ℝ) + (fk : ℝ) := by
              have : s.1 ≤ (q i).1 + fk := h2
              exact_mod_cast this
            linarith
          exact ⟨hlo_s, by linarith, hbad⟩
        have hle : ({s : Fin n | aU ≤ s.1 ∧ s.1 ≤ bU ∧ L.IsBadSquare s}.ncard : ℝ) ≤
            ({s : Fin n | inst.y (q i) ≤ inst.y s ∧
              inst.y s ≤ inst.y (q i) + 1 ∧ L.IsBadSquare s}.ncard : ℝ) :=
          Nat.cast_le.mpr (Set.ncard_le_ncard hsub)
        have hwin := card_badSquares_unitWindow_le hu hk hn L hreas
          (lo := inst.y (q i)) (hi := inst.y (q i) + 1) (by linarith)
        linarith
      let GU : Finset (Fin m) := Finset.univ.filter fun j ↦
        aU ≤ (q j).1 ∧ (q j).1 < bU ∧
        ∃ hnext : j.1 + 1 < m, (q ⟨j.1 + 1, hnext⟩).1 = (q j).1 + 1
      have hGU_card : k - 3 - 30 * (Real.logb 2 k + 1) ≤ (GU.card : ℝ) := by
        have hcnt := count_good_pairs_in_Icc L hbU_lt_n hBadU
        have hdiff_nat : bU - aU = fk - bGap - 2 := by omega
        have hcast : ((bU - aU : ℕ) : ℝ) = (fk : ℝ) - (bGap : ℝ) - 2 := by
          rw [hdiff_nat]
          have hle1 : bGap + 2 ≤ fk := by
            have : ((bGap + 2 : ℕ) : ℝ) < (fk : ℝ) := by push_cast; linarith
            exact le_of_lt (Nat.cast_lt.mp this)
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
        linarith
      have hGU_ne : GU.Nonempty :=
        Finset.card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (GU.card : ℝ) by linarith))
      let U : Finset (Fin m) := Finset.univ.filter fun j ↦ aU ≤ (q j).1 ∧ (q j).1 ≤ bU
      have hGU_sub_U : GU ⊆ U := fun j hj ↦ by
        simp only [GU, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj.1, le_of_lt hj.2.1⟩
      have hU_ne : U.Nonempty := hGU_ne.mono hGU_sub_U
      let uLo : Fin m := U.min' hU_ne
      let uHi : Fin m := U.max' hU_ne
      have huLo_le_uHi : uLo.1 ≤ uHi.1 :=
        Fin.le_def.mp (Finset.min'_le U uHi (Finset.max'_mem U hU_ne))
      have huHi_le_top : uHi.1 ≤ tStar.1 := by
        have hmem := (Finset.mem_filter.mp (Finset.max'_mem U hU_ne)).2.2
        by_contra hgt; push Not at hgt
        have hlt := Fin.lt_def.mp (L.goodEnum_strictMono (Fin.lt_def.mpr hgt : tStar < uHi))
        dsimp only [uHi, q, bU] at hmem hlt hbU_le_top
        omega
      have huSpan_y : inst.y (q uHi) - inst.y (q uLo) ≤ 1 := by
        have hmemHi := (Finset.mem_filter.mp (Finset.max'_mem U hU_ne)).2
        have hmemLo := (Finset.mem_filter.mp (Finset.min'_mem U hU_ne)).2
        have hd := hu.y_sub_eq (q uLo) (q uHi)
        have hle : ((q uHi).1 : ℝ) - ((q uLo).1 : ℝ) ≤ (fk : ℝ) := by
          have h1 : (q uHi).1 ≤ (q i).1 + fk := hmemHi.2
          have h2 : (q i).1 ≤ (q uLo).1 := by
            dsimp only [uLo, aU] at hmemLo ⊢
            omega
          have hcast1 : ((q uHi).1 : ℝ) ≤ ((q i).1 : ℝ) + (fk : ℝ) := by exact_mod_cast h1
          have hcast2 : ((q i).1 : ℝ) ≤ ((q uLo).1 : ℝ) := by exact_mod_cast h2
          linarith
        have hdiv : (((q uHi).1 : ℝ) - ((q uLo).1 : ℝ)) / k ≤ 1 := by
          rw [div_le_one hk_pos]; linarith
        linarith
      -- Apply contiguous_block_protrusion to U = [uLo, uHi].
      have hprotU := contiguous_block_protrusion L hoverlap hbeh huLo_le_uHi huHi_le_top huSpan_y
      -- Lower window [aD, bD]: original indices in [(q i1).1 - fk, (q i).1].
      have hfk_le_i1 : fk ≤ (q i1).1 := by
        have hd := hu.y_sub_eq ⟨0, hn⟩ (q i1)
        simp only [Nat.cast_zero, sub_zero] at hd
        have h1 : 1 ≤ ((q i1).1 : ℝ) / k := by linarith
        have h2 : k ≤ ((q i1).1 : ℝ) := (one_le_div hk_pos).mp h1
        exact Nat.cast_le.mp (le_trans hfk_le h2)
      let aD : ℕ := (q i1).1 - fk
      let bD : ℕ := (q i).1
      have hbD_lt_n : bD < n := (q i).2
      have haD_le_bD : aD ≤ bD := by
        have h1 : bGap + 2 ≤ fk := by
          have : ((bGap + 2 : ℕ) : ℝ) < (fk : ℝ) := by push_cast; linarith
          exact le_of_lt (Nat.cast_lt.mp this)
        omega
      have hBadD : ({s : Fin n | aD ≤ s.1 ∧ s.1 ≤ bD ∧ L.IsBadSquare s}.ncard : ℝ) ≤
          12 * (Real.logb 2 k + 1) := by
        have hsub : {s : Fin n | aD ≤ s.1 ∧ s.1 ≤ bD ∧ L.IsBadSquare s} ⊆
            {s : Fin n | inst.y (q i1) - 1 ≤ inst.y s ∧
              inst.y s ≤ inst.y (q i1) ∧ L.IsBadSquare s} := by
          rintro s ⟨h1, h2, hbad⟩
          have hd := hu.y_sub_eq s (q i1)
          have hhi_s : inst.y s ≤ inst.y (q i1) :=
            inst.hy_strictMono.monotone (Fin.le_def.mpr (by omega))
          have hlo_s : (((q i1).1 : ℝ) - (s.1 : ℝ)) / k ≤ 1 := by
            rw [div_le_one hk_pos]
            have hcast : ((q i1).1 : ℝ) ≤ (s.1 : ℝ) + (fk : ℝ) := by
              have : (q i1).1 ≤ s.1 + fk := by omega
              exact_mod_cast this
            linarith
          exact ⟨by linarith, hhi_s, hbad⟩
        have hle : ({s : Fin n | aD ≤ s.1 ∧ s.1 ≤ bD ∧ L.IsBadSquare s}.ncard : ℝ) ≤
            ({s : Fin n | inst.y (q i1) - 1 ≤ inst.y s ∧
              inst.y s ≤ inst.y (q i1) ∧ L.IsBadSquare s}.ncard : ℝ) :=
          Nat.cast_le.mpr (Set.ncard_le_ncard hsub)
        have hwin := card_badSquares_unitWindow_le hu hk hn L hreas
          (lo := inst.y (q i1) - 1) (hi := inst.y (q i1)) (by linarith)
        linarith
      let GD : Finset (Fin m) := Finset.univ.filter fun j ↦
        aD ≤ (q j).1 ∧ (q j).1 < bD ∧
        ∃ hnext : j.1 + 1 < m, (q ⟨j.1 + 1, hnext⟩).1 = (q j).1 + 1
      have hGD_card : k - 2 - 30 * (Real.logb 2 k + 1) ≤ (GD.card : ℝ) := by
        have hcnt := count_good_pairs_in_Icc L hbD_lt_n hBadD
        have hdiff_nat : bD - aD = fk - bGap - 1 := by omega
        have hcast : ((bD - aD : ℕ) : ℝ) = (fk : ℝ) - (bGap : ℝ) - 1 := by
          rw [hdiff_nat]
          have hle1 : bGap + 2 ≤ fk := by
            have : ((bGap + 2 : ℕ) : ℝ) < (fk : ℝ) := by push_cast; linarith
            exact le_of_lt (Nat.cast_lt.mp this)
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
        linarith
      have hGD_ne : GD.Nonempty :=
        Finset.card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < (GD.card : ℝ) by linarith))
      let dLo : Fin m := GD.min' hGD_ne
      have hdLo_lt_i : dLo.1 < i.1 := by
        have hmem := (Finset.mem_filter.mp (Finset.min'_mem GD hGD_ne)).2.2.1
        by_contra hge; push Not at hge
        have hle := Fin.le_def.mp (L.goodEnum_strictMono.monotone (Fin.le_def.mpr hge : i ≤ dLo))
        dsimp only [dLo, bD, q] at hmem hle
        omega
      have hdLo_le_i1 : dLo.1 ≤ i1.1 := by dsimp only [i, i1] at hdLo_lt_i ⊢; omega
      have hi1_le_top : i1.1 ≤ tStar.1 := le_of_lt (Fin.lt_def.mp hi1t)
      have hdSpan_y : inst.y (q i1) - inst.y (q dLo) ≤ 1 := by
        have hmem := (Finset.mem_filter.mp (Finset.min'_mem GD hGD_ne)).2.1
        have hd := hu.y_sub_eq (q dLo) (q i1)
        have hcast : ((q i1).1 : ℝ) ≤ ((q dLo).1 : ℝ) + (fk : ℝ) := by
          have : (q i1).1 ≤ (q dLo).1 + fk := by
            dsimp only [dLo, aD] at hmem ⊢
            omega
          exact_mod_cast this
        have hdiv : (((q i1).1 : ℝ) - ((q dLo).1 : ℝ)) / k ≤ 1 := by
          rw [div_le_one hk_pos]; linarith
        linarith
      -- Apply contiguous_block_protrusion to D⁺ = [dLo, i1] with mid = i.
      have hprotD := contiguous_block_protrusion L hoverlap hbeh hdLo_le_i1 hi1_le_top hdSpan_y
      -- Bound the sum of gaps on GU using hprotU.
      let SU : ℕ → Finset (Fin m) := fun s ↦ Finset.univ.filter fun r ↦ s ≤ r.1 ∧ r.1 ≤ uHi.1
      have hSUne : ∀ s ≤ uHi.1, (SU s).Nonempty := fun s hs ↦
        ⟨uHi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, le_rfl⟩⟩
      let xSpanU : ℕ → ℝ := fun s ↦
        if hs : s ≤ uHi.1 then
          (SU s).sup' (hSUne s hs) (fun r ↦ L.x (q r)) -
            (SU s).inf' (hSUne s hs) (fun r ↦ L.x (q r))
        else 0
      let dxU : ℕ → ℝ := fun j ↦ xSpanU j - xSpanU (j + 1)
      have hxSpanU_hi : xSpanU uHi.1 = 0 := by
        simp only [xSpanU, le_rfl, ↓reduceDIte]
        have hsing : SU uHi.1 = {uHi} := by
          ext r; simp only [SU, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff]; omega
        simp [hsing]
      have hxSpanU_lo_le : xSpanU uLo.1 ≤
          max (L.x (q i)) (L.x (q i1)) - min (L.x (q i)) (L.x (q i1)) := by
        simp only [xSpanU, huLo_le_uHi, ↓reduceDIte]
        have hall : ∀ r ∈ SU uLo.1,
            min (L.x (q i)) (L.x (q i1)) ≤ L.x (q r) ∧
            L.x (q r) ≤ max (L.x (q i)) (L.x (q i1)) := by
          intro r hr
          simp only [SU, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hmemLo := (Finset.mem_filter.mp (Finset.min'_mem U hU_ne)).2
          have hmemHi := (Finset.mem_filter.mp (Finset.max'_mem U hU_ne)).2
          have hqr_ge : aU ≤ (q r).1 := le_trans hmemLo.1
            (Fin.le_def.mp (L.goodEnum_strictMono.monotone (Fin.le_def.mpr hr.1 : uLo ≤ r)))
          have hqr_le : (q r).1 ≤ bU := le_trans
            (Fin.le_def.mp (L.goodEnum_strictMono.monotone (Fin.le_def.mpr hr.2 : r ≤ uHi)))
            hmemHi.2
          have hi1_lt_r : i1 < r := by
            by_contra hge; push Not at hge
            have hle := Fin.le_def.mp (L.goodEnum_strictMono.monotone hge)
            dsimp only [q, aU] at hqr_ge hle
            omega
          have hr_le_t : r ≤ tStar := Fin.le_def.mpr (le_trans hr.2 huHi_le_top)
          have hr_y : inst.y (q r) ≤ inst.y (q i) + 1 := by
            have hd := hu.y_sub_eq (q i) (q r)
            have hcast : ((q r).1 : ℝ) ≤ ((q i).1 : ℝ) + (fk : ℝ) := by
              have : (q r).1 ≤ (q i).1 + fk := hqr_le
              exact_mod_cast this
            have hdiv : (((q r).1 : ℝ) - ((q i).1 : ℝ)) / k ≤ 1 := by
              rw [div_le_one hk_pos]; linarith
            linarith
          exact hbetween_x r hi1_lt_r hr_le_t hr_y
        have hsup_le : (SU uLo.1).sup' (hSUne uLo.1 huLo_le_uHi) (fun r ↦ L.x (q r)) ≤
            max (L.x (q i)) (L.x (q i1)) := by
          rw [Finset.sup'_le_iff]; exact fun r hr ↦ (hall r hr).2
        have hinf_ge : min (L.x (q i)) (L.x (q i1)) ≤
            (SU uLo.1).inf' (hSUne uLo.1 huLo_le_uHi) (fun r ↦ L.x (q r)) := by
          rw [Finset.le_inf'_iff]; exact fun r hr ↦ (hall r hr).1
        linarith
      have hGU_img : GU.image Fin.val ⊆ Finset.Ico uLo.1 uHi.1 := by
        intro r hr
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_Ico]
        have hjU : j ∈ U := hGU_sub_U hj
        have h1 : uLo.1 ≤ j.1 := Fin.le_def.mp (Finset.min'_le U j hjU)
        simp only [GU, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨_, hj_lt, hnext, hnext_eq⟩ := hj
        have hnextU : (⟨j.1 + 1, hnext⟩ : Fin m) ∈ U :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
        have h2 : j.1 + 1 ≤ uHi.1 := Fin.le_def.mp (Finset.le_max' U _ hnextU)
        exact ⟨h1, by omega⟩
      have hGU_sum : (GU.card : ℝ) * L.gap hn ≤
          (max (L.x (q i)) (L.x (q i1)) - min (L.x (q i)) (L.x (q i1))) +
            (GU.card : ℝ) * (1 / k) := by
        have htermU : ∀ j ∈ GU, L.gap hn ≤ dxU j.1 + 1 / k := by
          intro j hj
          have hj_ico := Finset.mem_Ico.mp (hGU_img (Finset.mem_image_of_mem Fin.val hj))
          have hbd := hprotU.2.1 j.1 hj_ico.1 hj_ico.2
          simp only [GU, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨_, _, hnext, hnext_eq⟩ := hj
          have hy_eq : inst.y (q ⟨j.1 + 1, hnext⟩) - inst.y (q j) = 1 / k := by
            have hd := hu.y_sub_eq (q j) (q ⟨j.1 + 1, hnext⟩)
            rw [hnext_eq, Nat.cast_add, Nat.cast_one] at hd
            rw [hd]; ring
          have hgap := L.gap_le hn (q j)
          change L.squareGap (q j) ≤ dxU j.1 +
            (inst.y (q ⟨j.1 + 1, hnext⟩) - inst.y (q j)) at hbd
          linarith
        have hsum1 := Finset.sum_le_sum htermU
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul] at hsum1
        have hsum_dxU : ∑ j ∈ GU, dxU j.1 ≤
            max (L.x (q i)) (L.x (q i1)) - min (L.x (q i)) (L.x (q i1)) := by
          have heq : ∑ j ∈ GU, dxU j.1 = ∑ r ∈ GU.image Fin.val, dxU r :=
            (Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)).symm
          rw [heq]
          calc ∑ r ∈ GU.image Fin.val, dxU r
              ≤ ∑ r ∈ Finset.Ico uLo.1 uHi.1, dxU r :=
                Finset.sum_le_sum_of_subset_of_nonneg hGU_img fun r hr _ ↦ by
                  rw [Finset.mem_Ico] at hr
                  exact hprotU.1 r hr.1 hr.2
            _ = xSpanU uLo.1 - xSpanU uHi.1 := hprotU.2.2 uHi.1 huLo_le_uHi le_rfl
            _ ≤ max (L.x (q i)) (L.x (q i1)) - min (L.x (q i)) (L.x (q i1)) := by linarith
        linarith
      -- Bound the sum of gaps on GD using hprotD.
      let SD : ℕ → Finset (Fin m) := fun s ↦ Finset.univ.filter fun r ↦ s ≤ r.1 ∧ r.1 ≤ i1.1
      have hSDne : ∀ s ≤ i1.1, (SD s).Nonempty := fun s hs ↦
        ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, le_rfl⟩⟩
      let xSpanD : ℕ → ℝ := fun s ↦
        if hs : s ≤ i1.1 then
          (SD s).sup' (hSDne s hs) (fun r ↦ L.x (q r)) -
            (SD s).inf' (hSDne s hs) (fun r ↦ L.x (q r))
        else 0
      let dxD : ℕ → ℝ := fun j ↦ xSpanD j - xSpanD (j + 1)
      have hxSpanD_i : xSpanD i.1 =
          max (L.x (q i)) (L.x (q i1)) - min (L.x (q i)) (L.x (q i1)) := by
        have hle_i : i.1 ≤ i1.1 := by dsimp only [i, i1]; omega
        simp only [xSpanD, hle_i, ↓reduceDIte]
        have hpair : SD i.1 = {i, i1} := by
          ext r
          simp only [SD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, i, i1]
          omega
        have hsup : (SD i.1).sup' (hSDne i.1 hle_i) (fun r ↦ L.x (q r)) =
            max (L.x (q i)) (L.x (q i1)) := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]
            intro r hr
            rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact le_max_left _ _
            · exact le_max_right _ _
          · exact max_le
              (Finset.le_sup' (fun r ↦ L.x (q r)) (by rw [hpair]; simp))
              (Finset.le_sup' (fun r ↦ L.x (q r)) (by rw [hpair]; simp))
        have hinf : (SD i.1).inf' (hSDne i.1 hle_i) (fun r ↦ L.x (q r)) =
            min (L.x (q i)) (L.x (q i1)) := by
          apply le_antisymm
          · exact le_min
              (Finset.inf'_le (fun r ↦ L.x (q r)) (by rw [hpair]; simp))
              (Finset.inf'_le (fun r ↦ L.x (q r)) (by rw [hpair]; simp))
          · rw [Finset.le_inf'_iff]
            intro r hr
            rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact min_le_left _ _
            · exact min_le_right _ _
        rw [hsup, hinf]
      have hxSpanD_lo_le : xSpanD dLo.1 ≤ inst.w - 1 := by
        simp only [xSpanD, hdLo_le_i1, ↓reduceDIte]
        obtain ⟨rMax, _, hrMax_eq⟩ :=
          Finset.exists_mem_eq_sup' (hSDne dLo.1 hdLo_le_i1) (fun r ↦ L.x (q r))
        obtain ⟨rMin, _, hrMin_eq⟩ :=
          Finset.exists_mem_eq_inf' (hSDne dLo.1 hdLo_le_i1) (fun r ↦ L.x (q r))
        rw [hrMax_eq, hrMin_eq]
        exact L.x_sub_le_w_sub_one (q rMax) (q rMin)
      have hGD_img : GD.image Fin.val ⊆ Finset.Ico dLo.1 i.1 := by
        intro r hr
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_Ico]
        have h1 : dLo.1 ≤ j.1 := Fin.le_def.mp (Finset.min'_le GD j hj)
        have h2 : j.1 < i.1 := by
          have hj_lt := (Finset.mem_filter.mp hj).2.2.1
          by_contra hge; push Not at hge
          have hle := Fin.le_def.mp (L.goodEnum_strictMono.monotone (Fin.le_def.mpr hge : i ≤ j))
          dsimp only [q, bD] at hj_lt hle
          omega
        exact ⟨h1, h2⟩
      have hGD_sum : (GD.card : ℝ) * L.gap hn ≤
          ((inst.w - 1) - (max (L.x (q i)) (L.x (q i1)) - min (L.x (q i)) (L.x (q i1)))) +
            (GD.card : ℝ) * (1 / k) := by
        have htermD : ∀ j ∈ GD, L.gap hn ≤ dxD j.1 + 1 / k := by
          intro j hj
          have hj_ico := Finset.mem_Ico.mp (hGD_img (Finset.mem_image_of_mem Fin.val hj))
          have hbd := hprotD.2.1 j.1 hj_ico.1 (by dsimp only [i, i1] at hj_ico ⊢; omega)
          simp only [GD, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨_, _, hnext, hnext_eq⟩ := hj
          have hy_eq : inst.y (q ⟨j.1 + 1, hnext⟩) - inst.y (q j) = 1 / k := by
            have hd := hu.y_sub_eq (q j) (q ⟨j.1 + 1, hnext⟩)
            rw [hnext_eq, Nat.cast_add, Nat.cast_one] at hd
            rw [hd]; ring
          have hgap := L.gap_le hn (q j)
          change L.squareGap (q j) ≤ dxD j.1 +
            (inst.y (q ⟨j.1 + 1, hnext⟩) - inst.y (q j)) at hbd
          linarith
        have hsum1 := Finset.sum_le_sum htermD
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul] at hsum1
        have hsum_dxD : ∑ j ∈ GD, dxD j.1 ≤
            (inst.w - 1) - (max (L.x (q i)) (L.x (q i1)) - min (L.x (q i)) (L.x (q i1))) := by
          have heq : ∑ j ∈ GD, dxD j.1 = ∑ r ∈ GD.image Fin.val, dxD r :=
            (Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)).symm
          rw [heq]
          calc ∑ r ∈ GD.image Fin.val, dxD r
              ≤ ∑ r ∈ Finset.Ico dLo.1 i.1, dxD r :=
                Finset.sum_le_sum_of_subset_of_nonneg hGD_img fun r hr _ ↦ by
                  rw [Finset.mem_Ico] at hr
                  exact hprotD.1 r hr.1 (by dsimp only [i, i1] at hr ⊢; omega)
            _ = xSpanD dLo.1 - xSpanD i.1 :=
                hprotD.2.2 i.1 (le_of_lt hdLo_lt_i) (by dsimp only [i, i1]; omega)
            _ ≤ (inst.w - 1) -
                  (max (L.x (q i)) (L.x (q i1)) - min (L.x (q i)) (L.x (q i1))) := by
                linarith
        linarith
      -- Combine GU and GD: the max - min terms cancel!
      exact gap_le_of_weighted_bound hW_nonneg hden_pos (by linarith :
        2 * k - 70 * (Real.logb 2 k + 1) ≤ (GU.card : ℝ) + (GD.card : ℝ)) (by linarith)

/-- Theorem 2 (`thm:main_uniform`, `main.tex:397-402`):
For any uniformly spaced strip instance with `1 < w ≤ 2`, `k ≥ 400`, and vertical span
`y (n - 1) - y 0 ≥ 8` (ensuring a height-`4` window on the majority side of the unique top
square), every layout `L` has gap at most
`1 / k + (w - 1) / (2 * k - 70 * (log₂ k + 1))`. -/
theorem main_uniform_upper_bound {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 400 ≤ k) (hn : 2 ≤ n)
    (hspan : 8 ≤ inst.y ⟨n - 1, by omega⟩ - inst.y ⟨0, by omega⟩)
    (L : Layout inst) :
    L.gap (by omega) ≤ 1 / k + (inst.w - 1) / (2 * k - 70 * (Real.logb 2 k + 1)) := by
  have hk1 : 6 * (Real.logb 2 k + 1) < k - 2 := six_mul_logb_add_one_lt_sub_two (by linarith)
  have hk2 : 70 * (Real.logb 2 k + 1) < 2 * k := seventy_mul_logb_add_one_lt hk
  have hden_pos : 0 < 2 * k - 70 * (Real.logb 2 k + 1) := by linarith
  have hW_pos : 0 < inst.w - 1 := by linarith [inst.hw_gt]
  by_cases hreas : L.IsEpsReasonable (by omega) (1 / k)
  · rcases le_total (inst.y ⟨0, by omega⟩ + 4) (inst.y (L.top (by omega))) with hhigh | hlow
    · exact uniform_gap_le_of_top_high hu (by linarith) (by omega) L hreas hk1 hk2 hhigh
    · -- Majority side lies above L.top: reflect vertically!
      have huY := inst.reflectY_isUniformSpacing hu
      have hreasY : L.reflectY.IsEpsReasonable (by omega) (1 / k) := by
        rw [L.reflectY.isEpsReasonable_iff (by omega), L.reflectY_gap (by omega)]
        exact (L.isEpsReasonable_iff (by omega)).mp hreas
      have htopY : inst.reflectY.y ⟨0, by omega⟩ + 4 ≤
          inst.reflectY.y (L.reflectY.top (by omega)) := by
        rw [L.reflectY_top (by omega), inst.reflectY_y, inst.reflectY_y, Fin.rev_rev]
        have hrev0 : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
        rw [hrev0]
        linarith
      have hbd := uniform_gap_le_of_top_high huY (by linarith) (by omega) L.reflectY hreasY
        hk1 hk2 htopY
      rw [L.reflectY_gap (by omega), inst.reflectY_w] at hbd
      exact hbd
  · rw [L.isEpsReasonable_iff (by omega)] at hreas
    have hk_inv_pos : 0 < 1 / k := by positivity
    have hgap_le : L.gap (by omega) ≤ 1 / k := by
      by_contra hgt; push Not at hgt
      exact hreas ⟨hk_inv_pos, hgt⟩
    have hfrac : 0 < (inst.w - 1) / (2 * k - 70 * (Real.logb 2 k + 1)) :=
      div_pos hW_pos hden_pos
    linarith

/-- Asymptotic form of Theorem 2 (`thm:main_uniform`, `main.tex:397-402`) matching the paper's
`1 / k + 1 / (2k - c log k)` statement for `w ≤ 2`: there exist explicit constants `c = 80` and
`K₀ = 400` such that for all `k ≥ K₀` and all uniformly spaced layouts with vertical span
`y (n - 1) - y 0 ≥ 8`, `L.gap ≤ 1 / k + 1 / (2 * k - c * log₂ k)`. -/
theorem main_uniform_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℝ, 2 ≤ K₀ ∧
      ∀ {n : ℕ} {inst : StripInstance n} {k : ℝ},
        inst.IsUniformSpacing k → K₀ ≤ k → (hn : 2 ≤ n) →
        8 ≤ inst.y ⟨n - 1, by omega⟩ - inst.y ⟨0, by omega⟩ →
        ∀ L : Layout inst,
          0 < 2 * k - c * Real.logb 2 k ∧
          L.gap (by omega) ≤ 1 / k + 1 / (2 * k - c * Real.logb 2 k) := by
  refine ⟨80, by norm_num, 400, by norm_num, ?_⟩
  intro n inst k hu hk hn hspan L
  have hlog_ge : 7 ≤ Real.logb 2 k := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ 7) ≤ Real.logb 2 k :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by norm_num; linarith)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
    simpa using h1
  have h80 : 80 * Real.logb 2 k < 2 * k := by
    have hlog2 : (7 / 12 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.log (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have hprod : Real.log (2 / 3 : ℝ) + Real.log (3 / 4 : ℝ) = -Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num),
          show (2 / 3 : ℝ) * (3 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hsplit : Real.logb 2 k = 8 + Real.log (k / 256) / Real.log 2 := by
      rw [Real.logb, Real.log_div (by linarith) (by norm_num),
        show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
      field_simp
      ring
    have hlin : Real.log (k / 256) ≤ k / 256 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hdiv : Real.log (k / 256) / Real.log 2 ≤ (12 / 7 : ℝ) * (k / 256 - 1) := by
      have h1 : Real.log (k / 256) / Real.log 2 ≤ (k / 256 - 1) / Real.log 2 :=
        div_le_div_of_nonneg_right hlin (le_of_lt hlog2_pos)
      have h2 : (k / 256 - 1) / Real.log 2 ≤ (12 / 7 : ℝ) * (k / 256 - 1) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      linarith
    linarith
  have hden1 : 0 < 2 * k - 80 * Real.logb 2 k := by linarith
  have hden_le : 2 * k - 80 * Real.logb 2 k ≤ 2 * k - 70 * (Real.logb 2 k + 1) := by linarith
  have hbd := main_uniform_upper_bound hu hk hn hspan L
  have hW_le : inst.w - 1 ≤ 1 := by linarith [inst.hw_le]
  have hstep1 : (inst.w - 1) / (2 * k - 70 * (Real.logb 2 k + 1)) ≤
      1 / (2 * k - 70 * (Real.logb 2 k + 1)) :=
    div_le_div_of_nonneg_right hW_le (by linarith)
  have hstep2 : 1 / (2 * k - 70 * (Real.logb 2 k + 1)) ≤ 1 / (2 * k - 80 * Real.logb 2 k) :=
    div_le_div_of_nonneg_left zero_le_one hden1 hden_le
  exact ⟨hden1, by linarith⟩

end UniformUpperBoundCore

section UniformCounterexampleAndWitness

/-- Elementary exponential growth: `r + 1 ≤ 2 ^ r` for all `r : ℕ`. -/
private theorem succ_le_two_pow (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

/-- Counterexample showing Theorem 2 (`thm:main_uniform`, `main.tex:397-402`) requires sufficient
strip height (`y (n - 1) - y 0 ≥ 8`): for every constant `C : ℝ`, there exist arbitrarily large
`k ≥ 2`, a height-`2` (`w = 2`) uniformly spaced instance, and a staircase layout achieving
`L.gap = 2 / k > 1 / k + 1 / (2 * k - C * log₂ k)`. -/
theorem main_uniform_counterexample_small_height (C : ℝ) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (inst : StripInstance n) (k : ℝ),
      inst.w = 2 ∧ inst.h = 2 ∧ 2 ≤ k ∧ inst.IsUniformSpacing k ∧
      0 < 2 * k - C * Real.logb 2 k ∧
      ∃ L : Layout inst,
        1 / k + 1 / (2 * k - C * Real.logb 2 k) < L.gap (by omega) := by
  let r : ℕ := Nat.ceil (2 * max 1 C) + 2
  let m : ℕ := 2 ^ (2 * r)
  have hr_ge : 2 ≤ r := by omega
  have hm_ge : 4 ≤ m := by
    have h1 : 4 ≤ 2 * r := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let inst : StripInstance (m + 1) := {
    w := 2
    h := 2
    y i := 1 / 2 + (i.1 : ℝ) / (m : ℝ)
    hw_gt := by norm_num
    hw_le := by norm_num
    hh_gt := by norm_num
    hy_strictMono := fun a b hab ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hab)
      have := div_lt_div_of_pos_right hlt hm_pos
      linarith
    hy_lo := fun i ↦ by
      have : 0 ≤ (i.1 : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    hy_hi := fun i ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hi : (i.1 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      have : (i.1 : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hi
      linarith }
  have hu : inst.IsUniformSpacing (m : ℝ) := by
    rw [inst.isUniformSpacing_iff]
    refine ⟨Nat.cast_pos.mpr (by omega), fun i _ ↦ ?_⟩
    simp only [inst, Nat.cast_add, Nat.cast_one]
    ring
  let L : Layout inst := {
    x i := 1 / 2 + (i.1 : ℝ) / (m : ℝ)
    rank := Equiv.refl (Fin (m + 1))
    hx_lo := fun i ↦ by
      have : 0 ≤ (i.1 : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    hx_hi := fun i ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hi : (i.1 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      have : (i.1 : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hi
      simp only [inst]; linarith }
  have hprop : L.IsProperStaircaseUpRight := by
    rw [L.isProperStaircaseUpRight_iff]
    refine ⟨fun a b hab ↦ ?_, fun _ ↦ rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hab)
    have := div_lt_div_of_pos_right hlt hm_pos
    simp only [L]; linarith
  have hgap : (2 : ℝ) / (m : ℝ) ≤ L.gap (by omega) := by
    rw [L.le_gap_iff (by omega)]
    intro i
    by_cases hi : i.1 + 1 < m + 1
    · have hsq := L.squareGap_properStaircaseUpRight hprop hi (by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 1 ≤ m))
        have hsplit : ((i.1 : ℝ) + 1) / (m : ℝ) = (i.1 : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by ring
        simp only [inst, Nat.cast_add, Nat.cast_one]
        linarith)
      simp only [L, inst, Nat.cast_add, Nat.cast_one] at hsq
      have hring : ((1 / 2 + ((i.1 : ℝ) + 1) / (m : ℝ)) - (1 / 2 + (i.1 : ℝ) / (m : ℝ))) +
          ((1 / 2 + ((i.1 : ℝ) + 1) / (m : ℝ)) - (1 / 2 + (i.1 : ℝ) / (m : ℝ))) =
          2 / (m : ℝ) := by ring
      linarith
    · have htop : i = L.top (by omega) := by
        rw [L.eq_top_iff (by omega)]
        exact Fin.ext (by simp [L]; omega)
      rw [htop, L.squareGap_top]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hm_pos]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith
  -- Show C * log₂ m < m!
  have hlogm : Real.logb 2 (m : ℝ) = (2 * r : ℕ) := by
    have hcast : (m : ℝ) = (2 : ℝ) ^ (2 * r) := by simp [m]
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hCm_lt : C * Real.logb 2 (m : ℝ) < (m : ℝ) := by
    rw [hlogm]
    have h2r : r + 1 ≤ 2 ^ r := succ_le_two_pow r
    have hpow_nat : (r + 1) * (r + 1) ≤ m := by
      have hm_eq : m = 2 ^ r * 2 ^ r := by simp only [m, ← pow_add, two_mul]
      rw [hm_eq]
      exact Nat.mul_le_mul h2r h2r
    have hpow_real : ((r : ℝ) + 1) * ((r : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hpow_nat
    have hCr : 2 * C ≤ (r : ℝ) := by
      have h1 : 2 * max 1 C ≤ (Nat.ceil (2 * max 1 C) : ℝ) := Nat.le_ceil _
      have h2 : (r : ℝ) = (Nat.ceil (2 * max 1 C) : ℝ) + 2 := by simp [r]
      have h3 : C ≤ max 1 C := le_max_right _ _
      linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by linarith [hr_ge])
    have hcast2r : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hcast2r]
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by linarith [hm_ge])
  have hden_pos : 0 < 2 * (m : ℝ) - C * Real.logb 2 (m : ℝ) := by linarith
  have hfrac_lt : 1 / (2 * (m : ℝ) - C * Real.logb 2 (m : ℝ)) < 1 / (m : ℝ) :=
    one_div_lt_one_div_of_lt hm_pos (by linarith)
  refine ⟨m + 1, by linarith [hm_ge], inst, (m : ℝ), rfl, rfl,
    by exact_mod_cast (by linarith [hm_ge] : 2 ≤ m), hu, hden_pos, L, ?_⟩
  have hring : (2 : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 / (m : ℝ) := by ring
  linarith

/-- Joint non-vacuity witness for Lemma `lem:monotone` and Theorem 2 (`thm:main_uniform`):
constructs a concrete non-degenerate uniformly spaced strip instance (`n = 3201`, `k = 400`,
`w = 2`, `h = 9`, `y 3200 - y 0 = 8`) together with its `(1/k)`-reasonable `zigzagLayout`
satisfying all standing and theorem hypotheses of `monotone_after_removing_badSquares_of_ge` and
`main_uniform_upper_bound`. -/
theorem main_uniform_nonvacuity_witness :
    ∃ (n : ℕ) (hn : 2 ≤ n) (inst : StripInstance n) (k : ℝ) (L : Layout inst),
      inst.IsUniformSpacing k ∧ 400 ≤ k ∧
      8 ≤ inst.y ⟨n - 1, by omega⟩ - inst.y ⟨0, by omega⟩ ∧
      L.IsEpsReasonable (by omega) (1 / k) ∧
      L.gap (by omega) ≤ 1 / k + (inst.w - 1) / (2 * k - 70 * (Real.logb 2 k + 1)) := by
  let inst : StripInstance 3201 := {
    w := 2
    h := 9
    y i := 1 / 2 + (i.1 : ℝ) / 400
    hw_gt := by norm_num
    hw_le := by norm_num
    hh_gt := by norm_num
    hy_strictMono := fun a b hab ↦ by
      have hlt : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hab)
      linarith
    hy_lo := fun i ↦ by
      have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
      linarith
    hy_hi := fun i ↦ by
      have hi : (i.1 : ℝ) ≤ 3200 := by exact_mod_cast (by omega : i.1 ≤ 3200)
      linarith }
  have hu : inst.IsUniformSpacing 400 := by
    rw [inst.isUniformSpacing_iff]
    refine ⟨by norm_num, fun i _ ↦ ?_⟩
    simp only [inst, Nat.cast_add, Nat.cast_one]
    ring
  have hspan : 8 ≤ inst.y ⟨3200, by omega⟩ - inst.y ⟨0, by omega⟩ := by
    simp [inst]; norm_num
  let L : Layout inst := zigzagLayout inst 400 (by norm_num)
  have hreas : L.IsEpsReasonable (by omega) (1 / 400) := by
    rw [L.isEpsReasonable_iff]
    have hge := zigzagLayout_gap_ge (by rfl : inst.w = 2) hu (by norm_num) (by omega)
    exact ⟨by norm_num, by linarith⟩
  exact ⟨3201, by omega, inst, 400, L, hu, le_rfl, hspan, hreas,
    main_uniform_upper_bound hu le_rfl (by omega) hspan L⟩

end UniformCounterexampleAndWitness

end Papers.arxiv_2310_01147

