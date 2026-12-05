module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Generalizing the
   Concept of Bounded Variation", arXiv:2306.03113 (v1), https://arxiv.org/abs/2306.03113.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.03113/README.md.
-/

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Power-Dependent Bounded Variation: Section 3 Definitions and Core Propositions

Formalization of the foundational Section 3 definitions and propositions of `arXiv:2306.03113v1`
(*Generalizing the Concept of Bounded Variation*, Angshuman R. Goswami), proved unconditionally
under standard Lean axioms on canonical `PaperLib` $p$-variation carriers:

- `Partition` and `partitionPVariation`: endpoint-pinned strictly increasing partitions of `[a, b]`
  and the discrete $r$-variation sum `V^r(f, P)`, bridged to `ePVariationOn`,
  `HasFinitePVariationOn`, and `pVariationSeminorm`.
- `rVarFun`: the $r$-variation function `${}^r v_f(x) = V_a^x{}^r(f)`.
- `dirichletIndicator`: bounded Dirichlet function `1_{ℚ}` failing finite $r$-variation for all
  `0 < r`.
- `prp_91`: monotonicity of `${}^r v_f` on `[a, b]`.
- `prp_9991_superadditive`, `prp_9991_eq_of_le_one`, `prp_9991_toReal_eq_of_le_one`:
  superadditivity of total $r$-variation (`0 < r`) and exact additivity for `0 < r ≤ 1`.
-/

public section

namespace Papers.arxiv_2306_03113

open Filter Set
open scoped ENNReal

/-! ### 1. Endpoint-Pinned Partitions and Bridge to `ePVariationOn` -/

/-- An endpoint-pinned partition `P = {a = x₀ < x₁ < ... < x_{n+1} = b}` of the closed
non-singleton interval `[a, b]`. -/
@[ext]
structure Partition (a b : ℝ) where
  /-- Number of interior partition points (`n + 2` grid points in total). -/
  n : ℕ
  /-- Strictly increasing grid points `x₀ < x₁ < ... < x_{n+1}`. -/
  pts : Fin (n + 2) → ℝ
  /-- Strict monotonicity of the partition grid. -/
  strictMono : StrictMono pts
  /-- Left endpoint condition `x₀ = a`. -/
  fst_eq : pts 0 = a
  /-- Right endpoint condition `x_{n+1} = b`. -/
  last_eq : pts (Fin.last (n + 1)) = b

namespace Partition

/-- Extracting `n` from a constructed `Partition a b` recovers the given interior count. -/
@[simp]
theorem n_mk {a b : ℝ} (n : ℕ) (pts : Fin (n + 2) → ℝ) (hmono : StrictMono pts)
    (hfst : pts 0 = a) (hlast : pts (Fin.last (n + 1)) = b) :
    (Partition.mk n pts hmono hfst hlast).n = n := by rfl

/-- Extracting `pts` from a constructed `Partition a b` recovers the given grid function. -/
@[simp]
theorem pts_mk {a b : ℝ} (n : ℕ) (pts : Fin (n + 2) → ℝ) (hmono : StrictMono pts)
    (hfst : pts 0 = a) (hlast : pts (Fin.last (n + 1)) = b) :
    (Partition.mk n pts hmono hfst hlast).pts = pts := by rfl

/-- Left endpoint evaluation `P.pts 0 = a`. -/
@[simp, grind =]
theorem pts_zero {a b : ℝ} (P : Partition a b) : P.pts 0 = a := P.fst_eq

/-- Right endpoint evaluation `P.pts (Fin.last (P.n + 1)) = b`. -/
@[simp, grind =]
theorem pts_last {a b : ℝ} (P : Partition a b) : P.pts (Fin.last (P.n + 1)) = b := P.last_eq

/-- Any `Partition a b` forces `a < b`. -/
theorem left_lt_right {a b : ℝ} (P : Partition a b) : a < b := by
  have h : P.pts 0 < P.pts (Fin.last (P.n + 1)) := P.strictMono (by simp [Fin.lt_def])
  rwa [P.fst_eq, P.last_eq] at h

/-- Grid points of `P : Partition a b` are monotone in the index. -/
theorem pts_monotone {a b : ℝ} (P : Partition a b) : Monotone P.pts := P.strictMono.monotone

/-- Every grid point of `P : Partition a b` lies in `Set.Icc a b`. -/
theorem pts_mem_Icc {a b : ℝ} (P : Partition a b) (i : Fin (P.n + 2)) : P.pts i ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · have h := P.pts_monotone (Fin.zero_le i)
    rwa [P.fst_eq] at h
  · have h := P.pts_monotone (Fin.le_last i)
    rwa [P.last_eq] at h

/-- Adjacent grid points satisfy `P.pts i.castSucc < P.pts i.succ`. -/
theorem pts_castSucc_lt_succ {a b : ℝ} (P : Partition a b) (i : Fin (P.n + 1)) :
    P.pts i.castSucc < P.pts i.succ :=
  P.strictMono Fin.castSucc_lt_succ

/-- Adjacent grid points satisfy `P.pts i.castSucc ≤ P.pts i.succ`. -/
theorem pts_castSucc_le_succ {a b : ℝ} (P : Partition a b) (i : Fin (P.n + 1)) :
    P.pts i.castSucc ≤ P.pts i.succ :=
  (P.pts_castSucc_lt_succ i).le

/-- The trivial two-point partition `{a, b}` when `a < b`. -/
@[expose]
def pair {a b : ℝ} (hab : a < b) : Partition a b where
  n := 0
  pts := ![a, b]
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  fst_eq := rfl
  last_eq := rfl

/-- The two-point partition `Partition.pair hab` has `0` interior points. -/
@[simp, grind =]
theorem pair_n {a b : ℝ} (hab : a < b) : (pair hab).n = 0 := rfl

/-- The grid function of `Partition.pair hab` is `![a, b]`. -/
theorem pair_pts {a b : ℝ} (hab : a < b) : (pair hab).pts = ![a, b] := rfl

/-- Evaluating `Partition.pair hab` at `0` gives `a`. -/
@[simp, grind =]
theorem pair_pts_zero {a b : ℝ} (hab : a < b) : (pair hab).pts 0 = a := rfl

/-- Evaluating `Partition.pair hab` at `1` gives `b`. -/
@[simp, grind =]
theorem pair_pts_one {a b : ℝ} (hab : a < b) : (pair hab).pts 1 = b := rfl

end Partition

/-- A partition of `[a, b]` exists if and only if `a < b`. -/
@[simp, grind =]
theorem nonempty_partition_iff {a b : ℝ} : Nonempty (Partition a b) ↔ a < b :=
  ⟨fun ⟨P⟩ ↦ P.left_lt_right, fun hab ↦ ⟨Partition.pair hab⟩⟩

/-- Discrete $r$-variation sum `∑ i, |f (x_{i+1}) - f (x_i)| ^ r` over an endpoint-pinned
partition `P : Partition a b`. -/
noncomputable def partitionPVariation (r : ℝ) (f : ℝ → ℝ) {a b : ℝ} (P : Partition a b) : ℝ :=
  ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r

/-- Defining formula for `partitionPVariation`. -/
theorem partitionPVariation_def (r : ℝ) (f : ℝ → ℝ) {a b : ℝ} (P : Partition a b) :
    partitionPVariation r f P =
      ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r := by rfl

/-- `partitionPVariation r f P` is nonnegative for every `r : ℝ`. -/
theorem partitionPVariation_nonneg (r : ℝ) (f : ℝ → ℝ) {a b : ℝ} (P : Partition a b) :
    0 ≤ partitionPVariation r f P := by
  rw [partitionPVariation_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r

/-- Evaluating `partitionPVariation` on `{a, b}` yields `|f b - f a| ^ r`. -/
@[simp, grind =]
theorem partitionPVariation_pair (r : ℝ) (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    partitionPVariation r f (Partition.pair hab) = |f b - f a| ^ r := by
  simp [partitionPVariation_def, Partition.pair]

/-- `partitionPVariation` depends only on the values of `f` on `Set.Icc a b`. -/
theorem partitionPVariation_congr {r : ℝ} {f g : ℝ → ℝ} {a b : ℝ} (h : EqOn f g (Icc a b))
    (P : Partition a b) : partitionPVariation r f P = partitionPVariation r g P := by
  rw [partitionPVariation_def, partitionPVariation_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [h (P.pts_mem_Icc i.succ), h (P.pts_mem_Icc i.castSucc)]

/-- Lifting `partitionPVariation r f P` into `ℝ≥0∞` expresses it as a sum of `edist ^ r` terms
for `0 ≤ r`. -/
theorem ofReal_partitionPVariation_eq_sum_edist {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) {a b : ℝ}
    (P : Partition a b) :
    ENNReal.ofReal (partitionPVariation r f P) =
      ∑ i : Fin (P.n + 1), edist (f (P.pts i.succ)) (f (P.pts i.castSucc)) ^ r := by
  rw [partitionPVariation_def,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]

/-- Every partition $r$-variation sum is bounded above by `ePVariationOn r f (Set.Icc a b)` for
`0 ≤ r`. -/
theorem ofReal_partitionPVariation_le_ePVariationOn {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) {a b : ℝ}
    (P : Partition a b) :
    ENNReal.ofReal (partitionPVariation r f P) ≤ ePVariationOn r f (Icc a b) := by
  rw [ofReal_partitionPVariation_eq_sum_edist hr f P]
  let u : ℕ → ℝ := fun i ↦ if h : i < P.n + 2 then P.pts ⟨i, h⟩ else b
  have hu_mono : Monotone u := by
    intro i j hij
    dsimp only [u]
    split_ifs with hi hj hj
    · exact P.pts_monotone (Fin.mk_le_mk.mpr hij)
    · simpa [Partition.pts_last] using (P.pts_mem_Icc ⟨i, hi⟩).2
    · omega
    · exact le_rfl
  have hu_mem : ∀ i, u i ∈ Icc a b := by
    intro i
    dsimp only [u]
    split_ifs with hi
    · exact P.pts_mem_Icc ⟨i, hi⟩
    · exact right_mem_Icc.mpr P.left_lt_right.le
  have hsum : (∑ i : Fin (P.n + 1), edist (f (P.pts i.succ)) (f (P.pts i.castSucc)) ^ r) =
      ∑ i ∈ Finset.range (P.n + 1), edist (f (u (i + 1))) (f (u i)) ^ r := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi0 : (i : ℕ) < P.n + 2 := Nat.lt_succ_of_lt i.2
    have hi1 : (i : ℕ) + 1 < P.n + 2 := Nat.succ_lt_succ i.2
    simp only [u, hi0, hi1, ↓reduceDIte]
    rfl
  rw [hsum]
  exact ePVariationOn.sum_le hu_mono hu_mem

/-- Real upper bound on `partitionPVariation` when `f` has finite $r$-variation on `[a, b]`. -/
theorem partitionPVariation_le_of_hasFinitePVariationOn {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ}
    {a b : ℝ} (hf : HasFinitePVariationOn r f (Icc a b)) (P : Partition a b) :
    partitionPVariation r f P ≤ (ePVariationOn r f (Icc a b)).toReal := by
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hasFinitePVariationOn_iff.mp hf)]
  exact ofReal_partitionPVariation_le_ePVariationOn hr f P

private lemma exists_strictMonoOn_fst_eq {r : ℝ} (f : ℝ → ℝ) {a b : ℝ}
    {k : ℕ} {u : ℕ → ℝ} (hu_mono : StrictMonoOn u (Iic (k + 1)))
    (hu_mem : ∀ i ∈ Iic (k + 1), u i ∈ Icc a b) :
    ∃ (k' : ℕ) (w : ℕ → ℝ), StrictMonoOn w (Iic (k' + 1)) ∧ (∀ i ∈ Iic (k' + 1), w i ∈ Icc a b) ∧
      w 0 = a ∧
      (∑ i ∈ Finset.range (k + 1), edist (f (u (i + 1))) (f (u i)) ^ r) ≤
        ∑ i ∈ Finset.range (k' + 1), edist (f (w (i + 1))) (f (w i)) ^ r := by
  rcases (hu_mem 0 (by simp)).1.eq_or_lt with ha | ha
  · exact ⟨k, u, hu_mono, hu_mem, ha.symm, le_rfl⟩
  · refine ⟨k + 1, fun i ↦ if i = 0 then a else u (i - 1), ?_, ?_, rfl, ?_⟩
    · intro i hi j hj hij
      simp only [mem_Iic] at hi hj
      rcases eq_or_ne i 0 with rfl | hi0
      · have hj0 : j ≠ 0 := by omega
        simp only [↓reduceIte, hj0]
        exact ha.trans_le (hu_mono.monotoneOn (by simp) (by simp; omega) (by omega))
      · have hj0 : j ≠ 0 := by omega
        simp only [hi0, hj0, ↓reduceIte]
        exact hu_mono (by simp; omega) (by simp; omega) (by omega)
    · intro i hi
      simp only [mem_Iic] at hi
      rcases eq_or_ne i 0 with rfl | hi0
      · exact ⟨le_rfl, (ha.trans_le (hu_mem 0 (by simp)).2).le⟩
      · simp only [hi0, ↓reduceIte]
        exact hu_mem (i - 1) (by simp; omega)
    · nth_rw 2 [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right]
      refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)) bot_le
      simp
private lemma exists_partition_of_strictMonoOn {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) {a b : ℝ}
    {k : ℕ} {u : ℕ → ℝ} (hu_mono : StrictMonoOn u (Iic (k + 1)))
    (hu_mem : ∀ i ∈ Iic (k + 1), u i ∈ Icc a b) :
    ∃ P : Partition a b,
      (∑ i ∈ Finset.range (k + 1), edist (f (u (i + 1))) (f (u i)) ^ r) ≤
        ENNReal.ofReal (partitionPVariation r f P) := by
  obtain ⟨m, w, hw_mono, hw_mem, hw0, hsum1⟩ :=
    exists_strictMonoOn_fst_eq (r := r) f hu_mono hu_mem
  rcases (hw_mem (m + 1) (by simp)).2.eq_or_lt with hb | hb
  · refine ⟨⟨m, fun i ↦ w i.1, fun i j hij ↦ hw_mono (by simp; omega) (by simp; omega) hij,
      hw0, hb⟩, ?_⟩
    rw [ofReal_partitionPVariation_eq_sum_edist hr f]
    refine hsum1.trans_eq ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (f (w (i + 1))) (f (w i)) ^ r) (m + 1)]
    rfl
  · let z : Fin (m + 3) → ℝ := fun i ↦ if i.1 ≤ m + 1 then w i.1 else b
    have hz_mono : StrictMono z := by
      intro i j hij
      dsimp only [z]
      split_ifs with hi hj hj
      · exact hw_mono (by simp; omega) (by simp; omega) hij
      · exact (hw_mono.monotoneOn (by simp; omega) (by simp) (by omega)).trans_lt hb
      · omega
      · omega
    refine ⟨⟨m + 1, z, hz_mono, by simp [z, hw0], by simp [z]⟩, ?_⟩
    rw [ofReal_partitionPVariation_eq_sum_edist hr f]
    have hcast :
        (∑ i : Fin (m + 2), edist (f (z i.succ)) (f (z i.castSucc)) ^ r) =
          ∑ i ∈ Finset.range (m + 2),
            edist (f (if i + 1 ≤ m + 1 then w (i + 1) else b))
              (f (if i ≤ m + 1 then w i else b)) ^ r := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    rw [hcast]
    nth_rw 2 [Finset.sum_range_succ]
    refine hsum1.trans (le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_))
      bot_le)
    rw [Finset.mem_range] at hi
    have h1 : i + 1 ≤ m + 1 := hi
    have h0 : i ≤ m + 1 := Nat.le_of_lt hi
    simp [h1, h0]

/-- For `0 < r` and `a < b`, `ePVariationOn r f (Set.Icc a b)` equals the supremum of
`ENNReal.ofReal (partitionPVariation r f P)` over `P : Partition a b`. -/
theorem ePVariationOn_Icc_eq_iSup_partition {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) {a b : ℝ}
    (hab : a < b) :
    ePVariationOn r f (Icc a b) =
      ⨆ P : Partition a b, ENNReal.ofReal (partitionPVariation r f P) := by
  refine le_antisymm ?_ (iSup_le fun P ↦ ofReal_partitionPVariation_le_ePVariationOn hr.le f P)
  rw [ePVariationOn_eq_strictMonoOn hr f (Icc a b)]
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  cases m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact le_iSup_of_le (Partition.pair hab) bot_le
  | succ k =>
    obtain ⟨P, hP⟩ := exists_partition_of_strictMonoOn hr.le f hu_mono hu_mem
    exact hP.trans (le_iSup (fun Q : Partition a b ↦ ENNReal.ofReal (partitionPVariation r f Q)) P)

/-- For `0 < r` and `a < b`, `f` has finite $r$-variation on `[a, b]` if and only if the set of
partition $r$-variations `partitionPVariation r f P` is bounded above. -/
theorem hasFinitePVariationOn_Icc_iff_bddAbove {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) {a b : ℝ}
    (hab : a < b) :
    HasFinitePVariationOn r f (Icc a b) ↔
      BddAbove (range (partitionPVariation r f (a := a) (b := b))) := by
  refine ⟨fun hf ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · refine ⟨(ePVariationOn r f (Icc a b)).toReal, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact partitionPVariation_le_of_hasFinitePVariationOn hr.le hf P
  · rw [hasFinitePVariationOn_iff_lt_top, ePVariationOn_Icc_eq_iSup_partition hr f hab]
    have hle : (⨆ P : Partition a b, ENNReal.ofReal (partitionPVariation r f P)) ≤
        ENNReal.ofReal B :=
      iSup_le fun P ↦ ENNReal.ofReal_le_ofReal (hB ⟨P, rfl⟩)
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- For `0 < r`, `a < b`, and `HasFinitePVariationOn r f (Set.Icc a b)`, the total $r$-variation
`(ePVariationOn r f (Set.Icc a b)).toReal` equals `sSup` of all `partitionPVariation r f P`. -/
theorem toReal_ePVariationOn_Icc_eq_sSup {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : HasFinitePVariationOn r f (Icc a b)) :
    (ePVariationOn r f (Icc a b)).toReal =
      sSup (range (partitionPVariation r f (a := a) (b := b))) := by
  have hbdd : BddAbove (range (partitionPVariation r f (a := a) (b := b))) :=
    (hasFinitePVariationOn_Icc_iff_bddAbove hr f hab).mp hf
  have hne : (range (partitionPVariation r f (a := a) (b := b))).Nonempty :=
    ⟨_, ⟨Partition.pair hab, rfl⟩⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hnonneg : 0 ≤ sSup (range (partitionPVariation r f (a := a) (b := b))) :=
      Real.sSup_nonneg fun _ ⟨P, hP⟩ ↦ hP ▸ partitionPVariation_nonneg r f P
    rw [← ENNReal.ofReal_le_ofReal_iff hnonneg,
      ENNReal.ofReal_toReal (hasFinitePVariationOn_iff.mp hf),
      ePVariationOn_Icc_eq_iSup_partition hr f hab]
    exact iSup_le fun P ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨P, rfl⟩)
  · rintro _ ⟨P, rfl⟩
    exact partitionPVariation_le_of_hasFinitePVariationOn hr.le hf P

/-- Every partition $r$-variation sum is bounded above by the supremum over partitions when `f` has
finite $r$-variation on `[a, b]`. -/
theorem partitionPVariation_le_sSup {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : HasFinitePVariationOn r f (Icc a b)) (P : Partition a b) :
    partitionPVariation r f P ≤ sSup (range (partitionPVariation r f (a := a) (b := b))) :=
  le_csSup ((hasFinitePVariationOn_Icc_iff_bddAbove hr f hab).mp hf) ⟨P, rfl⟩

/-- Any function with finite $r$-variation (`0 < r`) on `[a, b]` (`a ≤ b`) is bounded on `[a, b]`.
-/
theorem exists_abs_le_of_hasFinitePVariationOn_Icc {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : HasFinitePVariationOn r f (Icc a b)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a b, |f x| ≤ K := by
  refine ⟨pVariationSeminorm r f (Icc a b) + |f a|,
    add_nonneg (pVariationSeminorm_nonneg r f (Icc a b)) (abs_nonneg _), fun x hx ↦ ?_⟩
  have hdist : |f x - f a| ≤ pVariationSeminorm r f (Icc a b) := by
    simpa only [Real.dist_eq] using
      hf.dist_le_pVariationSeminorm hr hx (left_mem_Icc.mpr hab)
  calc |f x| = |(f x - f a) + f a| := by ring_nf
    _ ≤ |f x - f a| + |f a| := abs_add_le _ _
    _ ≤ pVariationSeminorm r f (Icc a b) + |f a| := by gcongr

/-! ### 2. The $r$-Variation Function `rVarFun` -/

/-- The $r$-variation function `${}^r v_f(x) := V_a^x{}^r(f)$` of `f : ℝ → ℝ` with basepoint `a`. -/
noncomputable def rVarFun (r : ℝ) (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  (ePVariationOn r f (Icc a x)).toReal

/-- Defining formula for `rVarFun`. -/
theorem rVarFun_def (r : ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    rVarFun r f a x = (ePVariationOn r f (Icc a x)).toReal := by rfl

/-- Applying `rVarFun r f a` to `x` evaluates `(ePVariationOn r f (Set.Icc a x)).toReal`. -/
theorem rVarFun_apply (r : ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    rVarFun r f a x = (ePVariationOn r f (Icc a x)).toReal := by rfl

/-- The $r$-variation function vanishes at its basepoint `a` for `0 < r`. -/
@[simp, grind =]
theorem rVarFun_self {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (a : ℝ) : rVarFun r f a a = 0 := by
  rw [rVarFun_def, Icc_self, ePVariationOn_subsingleton hr f subsingleton_singleton,
    ENNReal.toReal_zero]

/-- The $r$-variation function vanishes for `x < a`. -/
theorem rVarFun_of_lt (r : ℝ) (f : ℝ → ℝ) {a x : ℝ} (hxa : x < a) : rVarFun r f a x = 0 := by
  rw [rVarFun_def, Icc_eq_empty_of_lt hxa, ePVariationOn_empty, ENNReal.toReal_zero]

/-- `rVarFun r f a x` is nonnegative everywhere. -/
theorem rVarFun_nonneg (r : ℝ) (f : ℝ → ℝ) (a x : ℝ) : 0 ≤ rVarFun r f a x :=
  ENNReal.toReal_nonneg

/-- For `0 < r`, `rVarFun r f a x` equals `pVariationSeminorm r f (Set.Icc a x) ^ r`. -/
theorem rVarFun_eq_pVariationSeminorm_rpow {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (a x : ℝ) :
    rVarFun r f a x = pVariationSeminorm r f (Icc a x) ^ r := by
  rw [rVarFun_def, pVariationSeminorm_rpow hr]

/-- Lifting `rVarFun r f a x` into `ℝ≥0∞` recovers `ePVariationOn r f (Set.Icc a x)` when `f` has
finite $r$-variation on `[a, b]` and `x ≤ b`. -/
theorem ofReal_rVarFun {r : ℝ} {f : ℝ → ℝ} {a b x : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hx : x ≤ b) :
    ENNReal.ofReal (rVarFun r f a x) = ePVariationOn r f (Icc a x) := by
  rw [rVarFun_def,
    ENNReal.ofReal_toReal (hasFinitePVariationOn_iff.mp (hf.mono (Icc_subset_Icc_right hx)))]

/-- Partition-supremum representation of `rVarFun r f a x` for `a < x ≤ b`. -/
theorem rVarFun_eq_sSup_partition {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b x : ℝ}
    (hax : a < x) (hxb : x ≤ b) (hf : HasFinitePVariationOn r f (Icc a b)) :
    rVarFun r f a x = sSup (range (partitionPVariation r f (a := a) (b := x))) := by
  rw [rVarFun_def]
  exact toReal_ePVariationOn_Icc_eq_sSup hr hax (hf.mono (Icc_subset_Icc_right hxb))

/-- `rVarFun` depends only on the values of `f` on `Set.Icc a x`. -/
theorem rVarFun_congr {r : ℝ} {f g : ℝ → ℝ} {a x : ℝ} (h : EqOn f g (Icc a x)) :
    rVarFun r f a x = rVarFun r g a x := by
  rw [rVarFun_def, rVarFun_def, ePVariationOn.congr h]

/-! ### 3. Dirichlet Indicator Non-`r`-BV Example -/

/-- The Dirichlet indicator function `1_{ℚ}` on `ℝ`, equal to `1` on rationals and `0` on
irrationals. -/
noncomputable def dirichletIndicator (x : ℝ) : ℝ :=
  indicator (range ((↑) : ℚ → ℝ)) (fun _ ↦ 1) x

/-- Defining formula for `dirichletIndicator`. -/
theorem dirichletIndicator_def (x : ℝ) :
    dirichletIndicator x = indicator (range ((↑) : ℚ → ℝ)) (fun _ ↦ 1) x := by rfl

/-- Applying `dirichletIndicator` to a rational number yields `1`. -/
@[simp, grind =]
theorem dirichletIndicator_rat (q : ℚ) : dirichletIndicator q = 1 := by
  rw [dirichletIndicator_def, indicator_of_mem (⟨q, rfl⟩ : (q : ℝ) ∈ range ((↑) : ℚ → ℝ))]

/-- Applying `dirichletIndicator` to an irrational number yields `0`. -/
@[simp, grind =]
theorem dirichletIndicator_of_irrational {x : ℝ} (hx : Irrational x) :
    dirichletIndicator x = 0 := by
  rw [dirichletIndicator_def, indicator_of_notMem hx]

/-- `dirichletIndicator x = 1` if and only if `x` is rational. -/
@[simp, grind =]
theorem dirichletIndicator_eq_one_iff {x : ℝ} :
    dirichletIndicator x = 1 ↔ x ∈ range ((↑) : ℚ → ℝ) := by
  classical
  rw [dirichletIndicator_def, indicator_apply]
  split_ifs with h <;> simp [h]

/-- `dirichletIndicator x = 0` if and only if `x` is irrational. -/
@[simp, grind =]
theorem dirichletIndicator_eq_zero_iff {x : ℝ} :
    dirichletIndicator x = 0 ↔ Irrational x := by
  classical
  rw [dirichletIndicator_def, indicator_apply, Irrational]
  split_ifs with h <;> simp [h]

/-- `dirichletIndicator` is bounded with values in `[0, 1]`. -/
theorem dirichletIndicator_mem_Icc (x : ℝ) : dirichletIndicator x ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [dirichletIndicator_def, indicator_apply]
  split_ifs <;> norm_num

private noncomputable def altStep (b : ℝ) (n : ℕ) (x : { y : ℝ // y < b }) :
    { y : ℝ // x.1 < y ∧ y < b } :=
  if Even n then
    let h := exists_rat_btwn x.2
    ⟨(h.choose : ℝ), h.choose_spec⟩
  else
    let h := exists_irrational_btwn x.2
    ⟨h.choose, h.choose_spec.2⟩

private noncomputable def altSeq (a b : ℝ) (hab : a < b) : ℕ → { y : ℝ // a < y ∧ y < b }
  | 0 =>
    let h := exists_rat_btwn hab
    ⟨(h.choose : ℝ), h.choose_spec⟩
  | n + 1 =>
    let prev := altSeq a b hab n
    let next := altStep b (n + 1) ⟨prev.1, prev.2.2⟩
    ⟨next.1, prev.2.1.trans next.2.1, next.2.2⟩

private lemma altSeq_strictMono (a b : ℝ) (hab : a < b) :
    StrictMono (fun n ↦ (altSeq a b hab n).1) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  change (altSeq a b hab n).1 < (altStep b (n + 1) ⟨(altSeq a b hab n).1, _⟩).1
  exact (altStep b (n + 1) ⟨(altSeq a b hab n).1, _⟩).2.1

private lemma altSeq_parity {a b : ℝ} (hab : a < b) (n : ℕ) :
    (Even n → (altSeq a b hab n).1 ∈ range ((↑) : ℚ → ℝ)) ∧
      (Odd n → Irrational (altSeq a b hab n).1) := by
  cases n with
  | zero =>
    refine ⟨fun _ ↦ ⟨(exists_rat_btwn hab).choose, rfl⟩, fun h ↦ absurd h (by simp)⟩
  | succ k =>
    dsimp only [altSeq, altStep]
    by_cases hk : Even (k + 1)
    · refine ⟨fun _ ↦ ?_, fun hodd ↦ absurd hk (Nat.not_even_iff_odd.mpr hodd)⟩
      simp only [hk, ↓reduceIte]
      exact ⟨(exists_rat_btwn (altSeq a b hab k).2.2).choose, rfl⟩
    · refine ⟨fun heven ↦ absurd heven hk, fun _ ↦ ?_⟩
      simp only [hk, ↓reduceIte]
      exact (exists_irrational_btwn (altSeq a b hab k).2.2).choose_spec.1

/-- The Dirichlet indicator `1_{ℚ}` fails to have finite $r$-variation on any non-singleton
interval `[a, b]` (`a < b`) for every `0 < r`. -/
theorem not_hasFinitePVariationOn_dirichletIndicator {a b : ℝ} (hab : a < b) {r : ℝ}
    (hr : 0 < r) : ¬ HasFinitePVariationOn r dirichletIndicator (Icc a b) := by
  intro hf
  let u : ℕ → ℝ := fun n ↦ (altSeq a b hab n).1
  have hu_mono : StrictMono u := altSeq_strictMono a b hab
  have hu_mem : ∀ i, u i ∈ Icc a b := fun i ↦ Ioo_subset_Icc_self (altSeq a b hab i).2
  have hjump : ∀ i : ℕ, dist (dirichletIndicator (u (i + 1))) (dirichletIndicator (u i)) = 1 := by
    intro i
    rcases Nat.even_or_odd i with hi | hi
    · rw [dirichletIndicator_of_irrational ((altSeq_parity hab (i + 1)).2 hi.add_one),
        dirichletIndicator_eq_one_iff.mpr ((altSeq_parity hab i).1 hi)]
      norm_num
    · rw [dirichletIndicator_eq_one_iff.mpr ((altSeq_parity hab (i + 1)).1 hi.add_one),
        dirichletIndicator_of_irrational ((altSeq_parity hab i).2 hi)]
      norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt (pVariationSeminorm r dirichletIndicator (Icc a b) ^ r)
  have hbound := hf.sum_dist_rpow_le hr (n := N) (hu_mono.monotone.monotoneOn _) fun i _ ↦
    hu_mem i
  have hsum : (∑ i ∈ Finset.range N,
      dist (dirichletIndicator (u (i + 1))) (dirichletIndicator (u i)) ^ r) = N := by
    simp [hjump]
  linarith

/-! ### 4. Proposition 91 and Proposition 9991 -/

/-- Monotonicity of the $r$-variation function `${}^r v_f` on `[a, b]` when `0 < r` and `f` has
finite $r$-variation on `[a, b]` (`Prp{91}` of `arXiv:2306.03113v1`). -/
theorem prp_91 {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) : MonotoneOn (rVarFun r f a) (Icc a b) := by
  intro x _ y hy hxy
  rw [rVarFun_eq_pVariationSeminorm_rpow hr, rVarFun_eq_pVariationSeminorm_rpow hr]
  exact Real.rpow_le_rpow (pVariationSeminorm_nonneg r f (Icc a x))
    (pVariationSeminorm_mono hr (Icc_subset_Icc_right hxy) (hf.mono (Icc_subset_Icc_right hy.2)))
    hr.le

/-- Superadditivity of total $r$-variation on adjacent subintervals `[a, c]` and `[c, b]` for
`0 < r` and `c ∈ [a, b]` (`Prp{9991}`, inequality `(1000)` of `arXiv:2306.03113v1`). -/
theorem prp_9991_superadditive {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b c : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hc : c ∈ Icc a b) :
    (ePVariationOn r f (Icc a c)).toReal + (ePVariationOn r f (Icc c b)).toReal ≤
      (ePVariationOn r f (Icc a b)).toReal := by
  simpa only [pVariationSeminorm_rpow hr] using
    pVariationSeminorm_rpow_Icc_add_Icc_le hr hc.1 hc.2 hf

/-- Interior-point specialization `c ∈ (a, b)` of `prp_9991_superadditive`. -/
theorem prp_9991_superadditive_Ioo {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b c : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hc : c ∈ Ioo a b) :
    (ePVariationOn r f (Icc a c)).toReal + (ePVariationOn r f (Icc c b)).toReal ≤
      (ePVariationOn r f (Icc a b)).toReal :=
  prp_9991_superadditive hr hf (Ioo_subset_Icc_self hc)

/-- Exact additivity of `ePVariationOn` across `c ∈ [a, b]` when `0 < r ≤ 1` (`Prp{9991}`,
equality assertion of `arXiv:2306.03113v1`). -/
theorem prp_9991_eq_of_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (f : ℝ → ℝ) {a b c : ℝ}
    (hc : c ∈ Icc a b) :
    ePVariationOn r f (Icc a c) + ePVariationOn r f (Icc c b) = ePVariationOn r f (Icc a b) := by
  refine le_antisymm (ePVariationOn_Icc_add_Icc_le f hc.1 hc.2) ?_
  rw [ePVariationOn_def]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  by_cases hcn : u n ≤ c
  · exact (ePVariationOn.sum_le_of_monotoneOn_Iic (s := Icc a c) (hu.monotoneOn _) fun i hi ↦
      ⟨(hus i).1, (hu hi).trans hcn⟩).trans le_self_add
  by_cases hc0 : c ≤ u 0
  · exact (ePVariationOn.sum_le_of_monotoneOn_Iic (s := Icc c b) (hu.monotoneOn _) fun i _ ↦
      ⟨hc0.trans (hu (Nat.zero_le i)), (hus i).2⟩).trans le_add_self
  classical
  have hex : ∃ i, c < u i := ⟨n, lt_of_not_ge hcn⟩
  let m : ℕ := Nat.find hex
  have hm_spec : c < u m := Nat.find_spec hex
  have hm_le : m ≤ n := Nat.find_min' hex (lt_of_not_ge hcn)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hm_spec
    exact absurd ((lt_of_not_ge hc0).trans hm_spec) (lt_irrefl (u 0))
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rw [hk_eq] at hm_spec hm_le
  have hk_le : u k ≤ c := le_of_not_gt fun hkc ↦
    Nat.find_min hex (by omega) hkc
  let v₁ : ℕ → ℝ := fun i ↦ if i ≤ k then u i else c
  have hv₁_mono : Monotone v₁ := fun i j hij ↦ by
    dsimp only [v₁]; split_ifs with hi hj hj
    · exact hu hij
    · exact (hu hi).trans hk_le
    · omega
    · exact le_rfl
  have hv₁_mem : ∀ i, v₁ i ∈ Icc a c := fun i ↦ by
    dsimp only [v₁]; split_ifs with hi
    · exact ⟨(hus i).1, (hu hi).trans hk_le⟩
    · exact ⟨hc.1, le_rfl⟩
  let v₂ : ℕ → ℝ := fun i ↦ if i = 0 then c else u (k + i)
  have hv₂_mono : Monotone v₂ := fun i j hij ↦ by
    dsimp only [v₂]; split_ifs with hi hj hj
    · exact le_rfl
    · exact hm_spec.le.trans (hu (by omega))
    · omega
    · exact hu (Nat.add_le_add_left hij k)
  have hv₂_mem : ∀ i, v₂ i ∈ Icc c b := fun i ↦ by
    dsimp only [v₂]; split_ifs with hi
    · exact ⟨le_rfl, hc.2⟩
    · exact ⟨hm_spec.le.trans (hu (by omega)), (hus (k + i)).2⟩
  have hbound₁ :
      (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ^ r) +
          edist (f c) (f (u k)) ^ r ≤
        ePVariationOn r f (Icc a c) := by
    refine (ePVariationOn.sum_le (n := k + 1) hv₁_mono hv₁_mem).trans_eq' ?_
    rw [Finset.sum_range_succ]
    have hpre :
        (∑ i ∈ Finset.range k, edist (f (v₁ (i + 1))) (f (v₁ i)) ^ r) =
          ∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ^ r :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        simp [v₁, hi.le, hi]
    have hk1 : ¬ k + 1 ≤ k := by omega
    simp only [v₁, le_refl, hk1, ↓reduceIte]
    rw [hpre]
  have hbound₂ :
      edist (f (u (k + 1))) (f c) ^ r +
          ∑ i ∈ Finset.Ico (k + 1) n, edist (f (u (i + 1))) (f (u i)) ^ r ≤
        ePVariationOn r f (Icc c b) := by
    refine (ePVariationOn.sum_le (n := n - k) hv₂_mono hv₂_mem).trans_eq' ?_
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    rw [hnk, Finset.sum_range_succ', add_comm]
    simp only [v₂, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Finset.range_eq_Ico]
    congr 1
    have hshift := Finset.sum_Ico_add
      (fun i ↦ edist (f (u (i + 1))) (f (u i)) ^ r) 0 (n - (k + 1)) (k + 1)
    have heq_ico : Finset.Ico (0 + (k + 1)) (n - (k + 1) + (k + 1)) = Finset.Ico (k + 1) n := by
      congr 1 <;> omega
    rw [heq_ico] at hshift
    rw [← hshift]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : k + (x + 1 + 1) = k + 1 + x + 1 := by omega
    have h2 : k + (x + 1) = k + 1 + x := by omega
    rw [h1, h2]
  have hmid :
      edist (f (u (k + 1))) (f (u k)) ^ r ≤
        edist (f c) (f (u k)) ^ r + edist (f (u (k + 1))) (f c) ^ r :=
    (ENNReal.rpow_le_rpow (edist_triangle (f (u (k + 1))) (f c) (f (u k))) hr.le).trans
      ((ENNReal.rpow_add_le_add_rpow _ _ hr.le hr1).trans_eq (add_comm _ _))
  have hsplit :
      (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ r) =
        (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ^ r) +
          edist (f (u (k + 1))) (f (u k)) ^ r +
          ∑ i ∈ Finset.Ico (k + 1) n, edist (f (u (i + 1))) (f (u i)) ^ r := by
    have hrk : Finset.range n = Finset.range (k + 1) ∪ Finset.Ico (k + 1) n := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hm_le]
    rw [hrk, Finset.sum_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_range] at hx₁; rw [Finset.mem_Ico] at hx₂; omega),
      Finset.sum_range_succ]
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ r
      = (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ^ r) +
          edist (f (u (k + 1))) (f (u k)) ^ r +
          ∑ i ∈ Finset.Ico (k + 1) n, edist (f (u (i + 1))) (f (u i)) ^ r := hsplit
    _ ≤ ((∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ^ r) +
            edist (f c) (f (u k)) ^ r) +
          (edist (f (u (k + 1))) (f c) ^ r +
            ∑ i ∈ Finset.Ico (k + 1) n, edist (f (u (i + 1))) (f (u i)) ^ r) := by
          calc (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ^ r) +
                  edist (f (u (k + 1))) (f (u k)) ^ r +
                  ∑ i ∈ Finset.Ico (k + 1) n, edist (f (u (i + 1))) (f (u i)) ^ r
              ≤ (∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ^ r) +
                  (edist (f c) (f (u k)) ^ r + edist (f (u (k + 1))) (f c) ^ r) +
                  ∑ i ∈ Finset.Ico (k + 1) n, edist (f (u (i + 1))) (f (u i)) ^ r := by
                gcongr
            _ = ((∑ i ∈ Finset.range k, edist (f (u (i + 1))) (f (u i)) ^ r) +
                  edist (f c) (f (u k)) ^ r) +
                  (edist (f (u (k + 1))) (f c) ^ r +
                    ∑ i ∈ Finset.Ico (k + 1) n, edist (f (u (i + 1))) (f (u i)) ^ r) := by
                ac_rfl
    _ ≤ ePVariationOn r f (Icc a c) + ePVariationOn r f (Icc c b) := add_le_add hbound₁ hbound₂

/-- Real-valued exact additivity of total $r$-variation across `c ∈ [a, b]` when `0 < r ≤ 1`
and `HasFinitePVariationOn r f (Set.Icc a b)` (`Prp{9991}`). -/
theorem prp_9991_toReal_eq_of_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {f : ℝ → ℝ}
    {a b c : ℝ} (hf : HasFinitePVariationOn r f (Icc a b)) (hc : c ∈ Icc a b) :
    (ePVariationOn r f (Icc a c)).toReal + (ePVariationOn r f (Icc c b)).toReal =
      (ePVariationOn r f (Icc a b)).toReal := by
  have hfac := hasFinitePVariationOn_iff.mp (hf.mono (Icc_subset_Icc_right hc.2))
  have hfcb := hasFinitePVariationOn_iff.mp (hf.mono (Icc_subset_Icc_left hc.1))
  rw [← ENNReal.toReal_add hfac hfcb, prp_9991_eq_of_le_one hr hr1 f hc]

/-- Subinterval $r$-variation is bounded by the increment `rVarFun r f a y - rVarFun r f a x` for
`a ≤ x ≤ y ≤ b` and `0 < r`. -/
theorem toReal_ePVariationOn_Icc_le_rVarFun_sub {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) :
    (ePVariationOn r f (Icc x y)).toReal ≤ rVarFun r f a y - rVarFun r f a x := by
  have hsup := prp_9991_superadditive hr (hf.mono (Icc_subset_Icc_right hy.2)) ⟨hx.1, hxy⟩
  rw [rVarFun_def, rVarFun_def]
  linarith

/-- For `0 < r ≤ 1`, subinterval $r$-variation equals `rVarFun r f a y - rVarFun r f a x`. -/
theorem toReal_ePVariationOn_Icc_eq_rVarFun_sub_of_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {f : ℝ → ℝ} {a b x y : ℝ} (hf : HasFinitePVariationOn r f (Icc a b)) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    (ePVariationOn r f (Icc x y)).toReal = rVarFun r f a y - rVarFun r f a x := by
  have heq := prp_9991_toReal_eq_of_le_one hr hr1 (hf.mono (Icc_subset_Icc_right hy.2)) ⟨hx.1, hxy⟩
  rw [rVarFun_def, rVarFun_def]
  linarith

/-- Increment power bound `|f y - f x| ^ r ≤ rVarFun r f a y - rVarFun r f a x` for `0 < r` and
`a ≤ x ≤ y ≤ b`. -/
theorem abs_sub_rpow_le_rVarFun_sub {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) :
    |f y - f x| ^ r ≤ rVarFun r f a y - rVarFun r f a x := by
  have hle : |f y - f x| ^ r ≤ (ePVariationOn r f (Icc x y)).toReal := by
    have hpow := hf.mono (Icc_subset_Icc hx.1 hy.2) |>.dist_le_pVariationSeminorm hr
      (right_mem_Icc.mpr hxy) (left_mem_Icc.mpr hxy)
    rw [Real.dist_eq] at hpow
    calc |f y - f x| ^ r
        ≤ pVariationSeminorm r f (Icc x y) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) hpow hr.le
      _ = (ePVariationOn r f (Icc x y)).toReal := pVariationSeminorm_rpow hr f (Icc x y)
  exact hle.trans (toReal_ePVariationOn_Icc_le_rVarFun_sub hr hf hx hy hxy)

end Papers.arxiv_2306_03113
