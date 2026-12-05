module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_98.PolyTimeLLL
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
import Mathlib.Data.List.GetD

/-!
# Correctness of polynomial-time LLL and Theorem 5 (`GapSVP_{2^{k/2}}` in `P`)

This module proves that on every linearly independent integer basis `B`, the bit-length guards in
`lllIntTable` (`PolyTimeLLL.lean`) never trigger, so `lllIntTable` computes an exact `3/4`-reduced
basis spanning the same lattice as `B`. It then derives **Theorem 5** (Lenstra–Lenstra–Lovász
1982): `GapSVP_{2^{k/2}}` (and in fact `GapSVP_{2^{(k-1)/2}}`) is decidable in deterministic
polynomial time on integer and rational lattice bases.

## Main definitions

* `Papers.«lipics-itcs-2023-98».vecToLists`, `ratVecToLists`, `vecToIntTable`: canonical
  conversions between fixed-size `Vector` bases and runtime `List` / `IntTable` representations.

## Main results

* `Papers.«lipics-itcs-2023-98».lllIntTable_spec`: on any linearly independent integer basis `B`,
  `lllIntTable (vecToIntTable B)` returns a `3/4`-reduced linearly independent basis of the same
  lattice.
* `Papers.«lipics-itcs-2023-98».theorem5_lll_gapSVP_int`: deterministic polynomial-time
  `GapSVP_{2^{(k-1)/2}}` decision on integer bases.
* `Papers.«lipics-itcs-2023-98».theorem5_lll_gapSVP`: **Theorem 5** — deterministic
  polynomial-time `GapSVP_{2^{k/2}}` decision on rational bases.
-/

public section

namespace Papers.lipics_itcs_2023_98

open Cslib.LinearAlgebra Cslib.Algorithms.LatticeReduction InnerProductSpace

/-! ### Vector-to-list conversions -/

/-- Convert a `Vector (Vector ℤ m) n` into a list of integer rows. -/
@[expose] def vecToLists {m n : ℕ} (B : Vector (Vector ℤ m) n) : List (List ℤ) :=
  (B.map Vector.toList).toList

/-- Convert a `Vector (Vector ℚ m) n` into a list of rational rows. -/
@[expose] def ratVecToLists {m n : ℕ} (G : Vector (Vector ℚ m) n) : List (List ℚ) :=
  (G.map Vector.toList).toList

/-- Convert a `Vector (Vector ℤ m) n` into a well-formed `IntTable`. -/
@[expose] def vecToIntTable {m n : ℕ} (B : Vector (Vector ℤ m) n) : IntTable :=
  ⟨n, m, vecToLists B⟩

theorem vecToLists_length {m n : ℕ} (B : Vector (Vector ℤ m) n) :
    (vecToLists B).length = n := by simp [vecToLists]

theorem vecToLists_getElem {m n : ℕ} (B : Vector (Vector ℤ m) n) {i : ℕ} (hi : i < n) :
    (vecToLists B)[i]'(by rw [vecToLists_length]; exact hi) = B[i].toList := by
  simp [vecToLists]

theorem vecToLists_getD {m n : ℕ} (B : Vector (Vector ℤ m) n) (i : Fin n) :
    (vecToLists B).getD i [] = B[i].toList := by
  have hi : (i : ℕ) < (vecToLists B).length := by simp [vecToLists]
  rw [List.getD_eq_getElem _ _ hi]
  simp [vecToLists]

theorem mem_vecToLists {m n : ℕ} (B : Vector (Vector ℤ m) n) {r : List ℤ} :
    r ∈ vecToLists B ↔ ∃ i : Fin n, B[i].toList = r := by
  constructor
  · intro hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨⟨i, (vecToLists_length B) ▸ hi⟩, (vecToLists_getElem B _).symm⟩
  · rintro ⟨i, rfl⟩
    have hi : (i : ℕ) < (vecToLists B).length := (vecToLists_length B).symm ▸ i.isLt
    exact (vecToLists_getElem B i.isLt) ▸ List.getElem_mem hi

@[simp]
theorem numRows_vecToIntTable {m n : ℕ} (B : Vector (Vector ℤ m) n) :
    (vecToIntTable B).numRows = n := by rfl

@[simp]
theorem numCols_vecToIntTable {m n : ℕ} (B : Vector (Vector ℤ m) n) :
    (vecToIntTable B).numCols = m := by rfl

@[simp]
theorem rows_vecToIntTable {m n : ℕ} (B : Vector (Vector ℤ m) n) :
    (vecToIntTable B).rows = vecToLists B := by rfl

theorem wellFormed_vecToIntTable {m n : ℕ} (B : Vector (Vector ℤ m) n) :
    (vecToIntTable B).WellFormed := by
  refine ⟨by rw [rows_vecToIntTable, numRows_vecToIntTable, vecToLists_length], fun row hrow => ?_⟩
  rw [rows_vecToIntTable, mem_vecToLists] at hrow
  obtain ⟨i, rfl⟩ := hrow
  simp

theorem entry_vecToIntTable {m n : ℕ} (B : Vector (Vector ℤ m) n) {j c : ℕ}
    (hj : j < n) (hc : c < m) :
    (vecToIntTable B).entry j c = B[j][c] := by
  unfold Cslib.RowTable.entry
  have hrow : (vecToLists B).getD j [] = B[j].toList := vecToLists_getD B ⟨j, hj⟩
  rw [rows_vecToIntTable, hrow, List.getD_eq_getElem _ _ (by simp [hc])]
  simp

private lemma ratVecToLists_length {m n : ℕ} (G : Vector (Vector ℚ m) n) :
    (ratVecToLists G).length = n := by simp [ratVecToLists]

private lemma ratVecToLists_getD {m n : ℕ} (G : Vector (Vector ℚ m) n) (i : Fin n) :
    (ratVecToLists G).getD i [] = G[i].toList := by
  have hi : (i : ℕ) < (ratVecToLists G).length := by simp [ratVecToLists]
  rw [List.getD_eq_getElem _ _ hi]
  simp [ratVecToLists]

theorem rowEntry_vecToLists {m n : ℕ} (B : Vector (Vector ℤ m) n) (i : Fin n) (c : Fin m) :
    Cslib.rowEntry (vecToLists B) i c = B[i][c] := by
  unfold Cslib.rowEntry
  rw [vecToLists_getD B i, List.getD_eq_getElem _ _ (by simp)]
  simp

private lemma getD_toList_rat {m : ℕ} (v : Vector ℚ m) (c : Fin m) :
    v.toList.getD c 0 = v[c] := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private lemma castRowList_toList {m : ℕ} (v : Vector ℤ m) :
    castRowList v.toList = (v.map (Int.cast : ℤ → ℚ)).toList := by
  apply List.ext_getElem (by rw [length_castRowList]; simp)
  intro i hi _
  rw [length_castRowList, Vector.length_toList] at hi
  rw [getElem_castRowList v.toList (by simpa using hi)]
  simp

private lemma cast_dotProduct_eq_inner_ratToEuclidean {m : ℕ} (g v : Fin m → ℚ) :
    ((dotProduct g v : ℚ) : ℝ) = inner ℝ (ratToEuclidean g) (ratToEuclidean v) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Rat.cast_sum, Rat.cast_mul, ratToEuclidean_apply, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun c _ => mul_comm _ _

private lemma gsCoeff_eq_projCoeff {m n : ℕ} {G : Vector (Vector ℚ m) n} {B : Vector (Vector ℤ m) n}
    (hG : IsGramSchmidtRows G B) (i j : Fin n) :
    gsCoeff G B i j = projCoeff (fun c : Fin m => G[j][c]) (fun c : Fin m => (B[i][c] : ℚ)) := by
  apply Rat.cast_injective (α := ℝ)
  rw [hG.cast_gsCoeff, cast_projCoeff, hG.ratToEuclidean_eq j]
  have hbi : ratToEuclidean (fun c : Fin m => (B[i][c] : ℚ)) = realRows B i := by
    ext c
    rw [realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply,
      ratToEuclidean_apply, rows_apply]
  rw [hbi, gramSchmidtCoeff, real_inner_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-! ### Exact agreement between guarded list LLL and `vecLllStep` -/

section Agreement

/-- If every prefix sum of `qs` satisfies `ratFits cap`, then `guardedRatSum cap qs = qs.sum`. -/
private lemma guardedRatSum_eq_sum {cap : ℕ} (qs : List ℚ)
    (h : ∀ l ≤ qs.length, ratFits cap (qs.take l).sum = true) :
    guardedRatSum cap qs = qs.sum := by
  rw [guardedRatSum_eq]
  suffices ∀ (k : ℕ) (hk : k ≤ qs.length),
      (qs.take k).foldl (fun acc q => let s := acc + q; if ratFits cap s then s else acc) 0 =
        (qs.take k).sum by
    simpa using this qs.length le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < qs.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, ih (by omega),
      List.foldl_cons, List.foldl_nil, List.sum_append, List.sum_singleton]
    have hfit : ratFits cap ((qs.take k).sum + qs[k]) = true := by
      have := h (k + 1) hk
      rwa [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton] at this
    simp [hfit]

private lemma sum_take_ofFn_eq_finset {α : Type*} [AddCommMonoid α] {k : ℕ} (f : Fin k → α)
    (l : ℕ) (hl : l ≤ k) :
    ((List.ofFn f).take l).sum =
      ∑ c ∈ Finset.univ.filter (fun c : Fin k => (c : ℕ) < l), f c := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hlt : l < k := by omega
    have hlt' : l < (List.ofFn f).length := by simp [hlt]
    rw [List.take_succ_eq_append_getElem hlt', List.sum_append, List.sum_singleton,
      ih (by omega), List.getElem_ofFn]
    have hset : Finset.univ.filter (fun c : Fin k => (c : ℕ) < l + 1) =
        insert ⟨l, hlt⟩ (Finset.univ.filter (fun c : Fin k => (c : ℕ) < l)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma list_sum_ofFn {α : Type*} [AddCommMonoid α] {k : ℕ} (f : Fin k → α) :
    (List.ofFn f).sum = ∑ c : Fin k, f c := by
  have h := sum_take_ofFn_eq_finset f k le_rfl
  rw [List.take_of_length_le (by simp)] at h
  simpa using h

private lemma zip_map_eq_ofFn {m : ℕ} (u v : Vector ℚ m) :
    (u.toList.zip v.toList).map (fun p => p.1 * p.2) =
      List.ofFn fun c : Fin m => u[c] * v[c] := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zip, Vector.length_toList, min_self] at hi
  simp

private lemma dotRatList_gs_row_eq {m n sM : ℕ} {M : ℝ} (hM : 1 ≤ M) (hMs : M ≤ (2 : ℝ) ^ sM)
    {B : Vector (Vector ℤ m) n} {G : Vector (Vector ℚ m) n}
    (hG : IsGramSchmidtRows G B) (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M)
    {v : Vector ℤ m}
    (hv : ‖intToEuclidean (fun c => v[c])‖ ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M))
    (j : Fin n) :
    dotRatList (lllBitCap n m sM) G[j].toList (castRowList v.toList) =
      dotProduct (fun c : Fin m => G[j][c]) (fun c : Fin m => (v[c] : ℚ)) := by
  rw [dotRatList_eq, castRowList_toList, zip_map_eq_ofFn]
  have hmap : (List.ofFn fun c : Fin m => G[j][c] * (v.map (Int.cast : ℤ → ℚ))[c]) =
      List.ofFn fun c : Fin m => G[j][c] * (v[c] : ℚ) := by
    congr 1; ext c; simp
  rw [hmap]
  have hsum :
      guardedRatSum (lllBitCap n m sM) (List.ofFn fun c : Fin m => G[j][c] * (v[c] : ℚ)) =
        (List.ofFn fun c : Fin m => G[j][c] * (v[c] : ℚ)).sum := by
    refine guardedRatSum_eq_sum _ fun l hl => ?_
    simp only [List.length_ofFn] at hl
    rw [sum_take_ofFn_eq_finset _ l hl]
    obtain ⟨dj, hdj, hdjeq, ⟨zj, hzj⟩⟩ := gramSchmidt_mul_gramPrefixDet_int B hli j
    have hdj_le : (dj : ℝ) ≤ M ^ (2 * n) := by
      have h1 : (dj : ℝ) ≤ M ^ (j : ℕ) := hdjeq ▸ gramPrefixDet_le_of_gs_le hgs j.isLt.le
      exact h1.trans (pow_le_pow_right₀ hM (by omega))
    set q : ℚ := ∑ c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l),
      G[j][c] * (v[c] : ℚ)
    set zint : ℤ := ∑ c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l),
      zj c * v[c]
    have hGcoord : ∀ c : Fin m, (dj : ℝ) * (G[j][c] : ℝ) = (zj c : ℝ) := by
      intro c
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x c) hzj
      rw [PiLp.smul_apply, smul_eq_mul, ← hG.ratToEuclidean_eq j, ratToEuclidean_apply,
        intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply] at h1
      simpa using h1
    have hmul : (dj : ℝ) * (q : ℝ) = (zint : ℝ) := by
      simp only [q, zint, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_assoc, hGcoord c]
    have hGj_norm : ‖gramSchmidt ℝ (realRows B) j‖ ≤ M := by
      have h1 : ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 ≤ M ^ 2 := (hgs j).trans (by nlinarith)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h1
    have hC0 : 0 ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) :=
      mul_nonneg (pow_nonneg (by linarith [one_le_lllStepFactor n hM]) n) (Real.sqrt_nonneg _)
    have habs : |(q : ℝ)| ≤ ((m : ℝ) + 1) *
        ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) * M ^ (n + 1) := by
      have htri : |(q : ℝ)| ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l),
          |(G[j][c] : ℝ)| * |(v[c] : ℝ)| := by
        simp only [q, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
        calc |∑ c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l),
                (G[j][c] : ℝ) * (v[c] : ℝ)|
            ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l),
                |(G[j][c] : ℝ) * (v[c] : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := Finset.sum_congr rfl fun c _ => abs_mul _ _
      have hterm : ∀ c : Fin m, |(G[j][c] : ℝ)| * |(v[c] : ℝ)| ≤
          M * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) := by
        intro c
        have hg1 : |(G[j][c] : ℝ)| ≤ M :=
          ((abs_le_norm_ratToEuclidean (fun k => G[j][k]) c).trans_eq
            (congrArg norm (hG.ratToEuclidean_eq j))).trans hGj_norm
        have hv1 : |(v[c] : ℝ)| ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) :=
          (abs_le_norm_intToEuclidean (fun k => v[k]) c).trans hv
        exact mul_le_mul hg1 hv1 (abs_nonneg _) (by linarith)
      have hcard : ((Finset.univ.filter fun c : Fin m => (c : ℕ) < l).card : ℝ) ≤ (m : ℝ) + 1 := by
        have : (Finset.univ.filter fun c : Fin m => (c : ℕ) < l).card ≤ m :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast (this.trans (Nat.le_succ m))
      have hMpow : M ≤ M ^ (n + 1) := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ (n + 1) := pow_le_pow_right₀ hM (by omega)
      calc |(q : ℝ)|
          ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l),
              M * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) :=
            htri.trans (Finset.sum_le_sum fun c _ => hterm c)
        _ = ((Finset.univ.filter fun c : Fin m => (c : ℕ) < l).card : ℝ) *
              (M * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m : ℝ) + 1) *
              (M ^ (n + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M))) := by
            have hinner : M * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) ≤
                M ^ (n + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) :=
              mul_le_mul_of_nonneg_right hMpow hC0
            exact mul_le_mul hcard hinner (mul_nonneg (by linarith) hC0) (by positivity)
        _ = ((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) * M ^ (n + 1) := by
            ring
    obtain ⟨hnum, hden⟩ := rat_sizes_le_lllBitCap hM hMs hdj hdj_le hmul habs
    exact (ratFits_eq_true _ _).2 ⟨hnum, hden⟩
  rw [hsum, list_sum_ofFn]
  rfl

private lemma dotRatList_gs_self_eq {m n sM : ℕ} {M : ℝ} (hM : 1 ≤ M) (hMs : M ≤ (2 : ℝ) ^ sM)
    {B : Vector (Vector ℤ m) n} {G : Vector (Vector ℚ m) n}
    (hG : IsGramSchmidtRows G B) (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M)
    (j : Fin n) :
    dotRatList (lllBitCap n m sM) G[j].toList G[j].toList =
      dotProduct (fun c : Fin m => G[j][c]) (fun c : Fin m => G[j][c]) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Fin.pos j)
  have hC1 : 1 ≤ (lllStepFactor n M) ^ n := one_le_pow₀ (one_le_lllStepFactor n hM)
  have hsq1 : 1 ≤ Real.sqrt ((n : ℝ) * M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [dotRatList_eq, zip_map_eq_ofFn]
  have hsum : guardedRatSum (lllBitCap n m sM) (List.ofFn fun c : Fin m => G[j][c] * G[j][c]) =
      (List.ofFn fun c : Fin m => G[j][c] * G[j][c]).sum := by
    refine guardedRatSum_eq_sum _ fun l hl => ?_
    simp only [List.length_ofFn] at hl
    rw [sum_take_ofFn_eq_finset _ l hl]
    obtain ⟨dj, hdj, hdjeq, ⟨zj, hzj⟩⟩ := gramSchmidt_mul_gramPrefixDet_int B hli j
    have hdj_le : (dj : ℝ) ≤ M ^ n :=
      (hdjeq ▸ gramPrefixDet_le_of_gs_le hgs j.isLt.le).trans (pow_le_pow_right₀ hM j.isLt.le)
    have hdj2_le : ((dj * dj : ℕ) : ℝ) ≤ M ^ (2 * n) := by
      push_cast
      calc (dj : ℝ) * (dj : ℝ) ≤ M ^ n * M ^ n :=
            mul_le_mul hdj_le hdj_le (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
        _ = M ^ (2 * n) := by rw [← pow_add, two_mul]
    set q : ℚ := ∑ c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l), G[j][c] * G[j][c]
    set zint : ℤ := ∑ c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l), zj c * zj c
    have hGcoord : ∀ c : Fin m, (dj : ℝ) * (G[j][c] : ℝ) = (zj c : ℝ) := by
      intro c
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x c) hzj
      rw [PiLp.smul_apply, smul_eq_mul, ← hG.ratToEuclidean_eq j, ratToEuclidean_apply,
        intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply] at h1
      simpa using h1
    have hmul : ((dj * dj : ℕ) : ℝ) * (q : ℝ) = (zint : ℝ) := by
      simp only [q, zint, Nat.cast_mul, Rat.cast_sum, Rat.cast_mul, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      calc (dj : ℝ) * (dj : ℝ) * ((G[j][c] : ℝ) * (G[j][c] : ℝ))
          = ((dj : ℝ) * (G[j][c] : ℝ)) * ((dj : ℝ) * (G[j][c] : ℝ)) := by ring
        _ = (zj c : ℝ) * (zj c : ℝ) := by rw [hGcoord c]
    have habs : |(q : ℝ)| ≤ ((m : ℝ) + 1) *
        ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) * M ^ (n + 1) := by
      have hq_nn : 0 ≤ (q : ℝ) := by
        simp only [q, Rat.cast_sum, Rat.cast_mul]
        exact Finset.sum_nonneg fun c _ => mul_self_nonneg _
      have hq_le : (q : ℝ) ≤ M := by
        calc (q : ℝ)
            = ∑ c ∈ Finset.univ.filter (fun c : Fin m => (c : ℕ) < l),
                (G[j][c] : ℝ) * (G[j][c] : ℝ) := by simp [q]
          _ ≤ ∑ c : Fin m, (G[j][c] : ℝ) * (G[j][c] : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun c => mul_self_nonneg _
          _ = ‖gramSchmidt ℝ (realRows B) j‖ ^ 2 := by
              rw [← hG.ratToEuclidean_eq j, norm_sq_ratToEuclidean, dotProduct]
              simp
          _ ≤ M := hgs j
      have hMpow : M ≤ M ^ (n + 1) := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ (n + 1) := pow_le_pow_right₀ hM (by omega)
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : 1 ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by nlinarith
        nlinarith
      rw [abs_of_nonneg hq_nn]
      calc (q : ℝ) ≤ 1 * M ^ (n + 1) := by linarith
        _ ≤ (((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M))) * M ^ (n + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)
    obtain ⟨hnum, hden⟩ := rat_sizes_le_lllBitCap hM hMs (Nat.mul_pos hdj hdj) hdj2_le hmul habs
    exact (ratFits_eq_true _ _).2 ⟨hnum, hden⟩
  rw [hsum, list_sum_ofFn]
  rfl

private lemma projCoeffList_gs_eq {m n sM : ℕ} {M : ℝ} (hM : 1 ≤ M) (hMs : M ≤ (2 : ℝ) ^ sM)
    {B : Vector (Vector ℤ m) n} {G : Vector (Vector ℚ m) n}
    (hG : IsGramSchmidtRows G B) (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M)
    {v : Vector ℤ m}
    (hv : ‖intToEuclidean (fun c => v[c])‖ ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M))
    (j : Fin n) :
    projCoeffList (lllBitCap n m sM) G[j].toList (castRowList v.toList) =
      projCoeff (fun c : Fin m => G[j][c]) (fun c : Fin m => (v[c] : ℚ)) := by
  rw [projCoeffList_eq, dotRatList_gs_row_eq hM hMs hG hli hgs hv j,
    dotRatList_gs_self_eq hM hMs hG hli hgs j]
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_div, cast_dotProduct_eq_inner_ratToEuclidean,
    cast_dotProduct_eq_inner_ratToEuclidean, real_inner_self_eq_norm_sq, cast_projCoeff]

private lemma tableFits_vecToLists {m n sM : ℕ} {M : ℝ} (hM : 1 ≤ M) (hMs : M ≤ (2 : ℝ) ^ sM)
    {B : Vector (Vector ℤ m) n}
    (hrows : ∀ i : Fin n, ‖realRows B i‖ ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) :
    tableFits n m (lllBitCap n m sM) (vecToLists B) = true := by
  rw [tableFits_eq_true]
  refine ⟨vecToLists_length B, fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hi' : i < n := (vecToLists_length B) ▸ hi
  let ifin : Fin n := ⟨i, hi'⟩
  have hreq : (vecToLists B)[i] = B[ifin].toList := by simp [vecToLists, ifin]
  rw [hreq]
  refine ⟨by simp, fun z hz => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hz
  have hc' : c < m := by simpa using hc
  let cfin : Fin m := ⟨c, hc'⟩
  rw [intFits_eq_true]
  have hzeq : B[ifin].toList[c] = rows B ifin cfin := by
    rw [rows_apply]; rfl
  rw [hzeq]
  have hv := hrows ifin
  rw [realRows_eq_intToEuclidean] at hv
  exact int_size_le_lllBitCap_of_norm_le hM hMs hv cfin

private lemma gramSchmidtList_eq_gramSchmidtRows {m n sM : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (hMs : M ≤ (2 : ℝ) ^ sM) {B : Vector (Vector ℤ m) n}
    (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M)
    (hrows : ∀ i : Fin n, ‖realRows B i‖ ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) :
    gramSchmidtList n m (lllBitCap n m sM) (vecToLists B) =
      ratVecToLists (gramSchmidtRows B) := by
  let cap := lllBitCap n m sM
  let Gfull := gramSchmidtRows B
  have hGfull : IsGramSchmidtRows Gfull B := isGramSchmidtRows_gramSchmidtRows B
  have hfits_cast : ∀ (i : Fin n) (c : Fin m), ratFits cap (B[i][c] : ℚ) = true := by
    intro i c
    have hv := hrows i
    rw [realRows_eq_intToEuclidean] at hv
    have hsz := int_size_le_lllBitCap_of_norm_le hM hMs hv c
    rw [rows_apply] at hsz
    have hcap1 : 1 ≤ cap := one_le_lllBitCap n m sM
    rw [ratFits_eq_true]
    simpa [Rat.num_intCast, Rat.den_intCast, Nat.size_one] using And.intro hsz hcap1
  have hfits_gs : ∀ (i : Fin n) (c : Fin m), ratFits cap Gfull[i][c] = true := by
    intro i c
    obtain ⟨di, hdi, hdieq, ⟨zi, hzi⟩⟩ := gramSchmidt_mul_gramPrefixDet_int B hli i
    have hdi_le : (di : ℝ) ≤ M ^ (2 * n) :=
      (hdieq ▸ gramPrefixDet_le_of_gs_le hgs i.isLt.le).trans (pow_le_pow_right₀ hM (by omega))
    have hmul : (di : ℝ) * (Gfull[i][c] : ℝ) = (zi c : ℝ) := by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x c) hzi
      rw [PiLp.smul_apply, smul_eq_mul, ← hGfull.ratToEuclidean_eq i, ratToEuclidean_apply,
        intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply] at h1
      simpa using h1
    have habs : |(Gfull[i][c] : ℝ)| ≤ ((m : ℝ) + 1) *
        ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) * M ^ (n + 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Fin.pos i)
      have hC1 : 1 ≤ (lllStepFactor n M) ^ n := one_le_pow₀ (one_le_lllStepFactor n hM)
      have hsq1 : 1 ≤ Real.sqrt ((n : ℝ) * M) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hGi_norm : ‖gramSchmidt ℝ (realRows B) i‖ ≤ M := by
        have h1 : ‖gramSchmidt ℝ (realRows B) i‖ ^ 2 ≤ M ^ 2 := (hgs i).trans (by nlinarith)
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h1
      have hg1 : |(Gfull[i][c] : ℝ)| ≤ M :=
        ((abs_le_norm_ratToEuclidean (fun k => Gfull[i][k]) c).trans_eq
          (congrArg norm (hGfull.ratToEuclidean_eq i))).trans hGi_norm
      have hMpow : M ≤ M ^ (n + 1) := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ (n + 1) := pow_le_pow_right₀ hM (by omega)
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : 1 ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by nlinarith
        nlinarith
      calc |(Gfull[i][c] : ℝ)| ≤ 1 * M ^ (n + 1) := by linarith
        _ ≤ (((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M))) * M ^ (n + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)
    obtain ⟨hnum, hden⟩ := rat_sizes_le_lllBitCap hM hMs hdi hdi_le hmul habs
    exact (ratFits_eq_true _ _).2 ⟨hnum, hden⟩
  have hinitFits : ratTableFits n m cap ((vecToLists B).map castRowList) = true := by
    rw [ratTableFits_eq_true, List.length_map]
    refine ⟨vecToLists_length B, fun r hr => ?_⟩
    obtain ⟨ri, hri, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hri
    have hi' : i < n := (vecToLists_length B) ▸ hi
    let ifin : Fin n := ⟨i, hi'⟩
    have hreq : (vecToLists B)[i] = B[ifin].toList := by simp [vecToLists, ifin]
    rw [hreq]
    refine ⟨by rw [length_castRowList]; simp, fun q hq => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_castRowList.1 hq
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hz
    have hc' : c < m := by simpa using hc
    exact hfits_cast ifin ⟨c, hc'⟩
  have hstep_ind : ∀ k ≤ n,
      let Gcur := (List.range k).foldl (gsRowStep n m cap (vecToLists B))
        ((vecToLists B).map castRowList)
      Gcur.length = n ∧
        ∀ i : Fin n, Gcur.getD i [] =
          if (i : ℕ) < k then Gfull[i].toList else castRowList B[i].toList := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp [vecToLists_length], fun i => ?_⟩
      simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte]
      have hi : (i : ℕ) < ((vecToLists B).map castRowList).length := by simp [vecToLists_length]
      rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
      have hbi : (vecToLists B)[(i : ℕ)]'(by simp [vecToLists_length]) = B[i].toList := by
        simp [vecToLists]
      rw [hbi]
    | succ k ih =>
      obtain ⟨hlen, hget⟩ := ih (by omega)
      set Gcur := (List.range k).foldl (gsRowStep n m cap (vecToLists B))
        ((vecToLists B).map castRowList)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hk_lt : k < n := hk
      set t : Fin n := ⟨k, hk_lt⟩
      have hnewRow :
          gsNewRow m cap (castRowList ((vecToLists B).getD k [])) Gcur k = Gfull[t].toList := by
        have hbt : castRowList ((vecToLists B).getD k []) = castRowList B[t].toList := by
          rw [show k = (t : ℕ) from rfl, vecToLists_getD B t]
        rw [hbt]
        apply List.ext_getElem (by rw [length_gsNewRow]; simp)
        intro c hc _
        rw [length_gsNewRow] at hc
        set cf : Fin m := ⟨c, hc⟩
        rw [getElem_gsNewRow m cap (castRowList B[t].toList) Gcur k hc]
        have hbtc : (castRowList B[t].toList).getD c 0 = (B[t][cf] : ℚ) := by
          rw [castRowList_toList, show c = (cf : ℕ) from rfl, getD_toList_rat]
          simp
        rw [hbtc]
        have hterm_eq : ∀ j (hj : j < k),
            projCoeffList cap (Gcur.getD j []) (castRowList B[t].toList) *
              (Gcur.getD j []).getD c 0 =
            gsCoeff Gfull B t ⟨j, by omega⟩ * Gfull[(⟨j, by omega⟩ : Fin n)][cf] := by
          intro j hj
          let jfin : Fin n := ⟨j, by omega⟩
          have hGj : Gcur.getD j [] = Gfull[jfin].toList := by
            have := hget jfin
            simpa [jfin, hj] using this
          rw [hGj, show c = (cf : ℕ) from rfl, getD_toList_rat]
          have hvt : ‖intToEuclidean (fun l => B[t][l])‖ ≤
              (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by
            have hrt := hrows t
            rw [realRows_eq_intToEuclidean] at hrt
            have heq : rows B t = fun l => B[t][l] := funext (rows_apply B t)
            rwa [heq] at hrt
          rw [projCoeffList_gs_eq hM hMs hGfull hli hgs hvt jfin,
            ← gsCoeff_eq_projCoeff hGfull t jfin]
        have hlist_eq :
            ((List.range k).map fun j =>
              projCoeffList cap (Gcur.getD j []) (castRowList B[t].toList) *
                (Gcur.getD j []).getD c 0) =
            List.ofFn fun j : Fin k =>
              gsCoeff Gfull B t (Fin.castLE hk_lt.le j) * Gfull[Fin.castLE hk_lt.le j][cf] := by
          apply List.ext_getElem (by simp)
          intro j hj _
          simp only [List.length_map, List.length_range] at hj
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
          exact hterm_eq j hj
        rw [hlist_eq]
        have hgsum :
            guardedRatSum cap (List.ofFn fun j : Fin k =>
              gsCoeff Gfull B t (Fin.castLE hk_lt.le j) * Gfull[Fin.castLE hk_lt.le j][cf]) =
            (List.ofFn fun j : Fin k =>
              gsCoeff Gfull B t (Fin.castLE hk_lt.le j) *
                Gfull[Fin.castLE hk_lt.le j][cf]).sum := by
          refine guardedRatSum_eq_sum _ fun r hr => ?_
          simp only [List.length_ofFn] at hr
          rw [sum_take_ofFn_eq_finset _ r hr]
          set q : ℚ := ∑ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < r),
            gsCoeff Gfull B t (Fin.castLE hk_lt.le j) * Gfull[Fin.castLE hk_lt.le j][cf]
          have hq_real : (q : ℝ) = (partialGSProj B t r) cf := by
            have hP := partialGSProj_eq_sum_fin B t (hr.trans hk_lt.le)
            rw [hP]
            have hsum_eq :
                (∑ j ∈ Finset.univ.filter (fun j : Fin k => (j : ℕ) < r),
                  (gsCoeff Gfull B t (Fin.castLE hk_lt.le j) : ℝ) *
                    (Gfull[Fin.castLE hk_lt.le j][cf] : ℝ)) =
                ∑ j : Fin r,
                  gramSchmidtCoeff ℝ (realRows B) t (Fin.castLE (hr.trans hk_lt.le) j) *
                    (gramSchmidt ℝ (realRows B) (Fin.castLE (hr.trans hk_lt.le) j)) cf := by
              symm
              refine Finset.sum_bij (fun j _ => Fin.castLE hr j) (fun j _ => by simp)
                (fun _ _ _ _ h => Fin.castLE_injective hr h)
                (fun j hj => ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                fun j _ => ?_
              have h1 : gsCoeff Gfull B t (Fin.castLE hk_lt.le (Fin.castLE hr j)) =
                  gsCoeff Gfull B t (Fin.castLE (hr.trans hk_lt.le) j) := rfl
              have h2 : Gfull[Fin.castLE hk_lt.le (Fin.castLE hr j)][cf] =
                  Gfull[Fin.castLE (hr.trans hk_lt.le) j][cf] := rfl
              rw [h1, h2, hGfull.cast_gsCoeff,
                ← hGfull.ratToEuclidean_eq (Fin.castLE (hr.trans hk_lt.le) j),
                ratToEuclidean_apply]
            have hP_cf :
                (∑ j : Fin r, gramSchmidtCoeff ℝ (realRows B) t (Fin.castLE (hr.trans hk_lt.le) j) •
                  gramSchmidt ℝ (realRows B) (Fin.castLE (hr.trans hk_lt.le) j)).ofLp cf =
                ∑ j : Fin r, gramSchmidtCoeff ℝ (realRows B) t (Fin.castLE (hr.trans hk_lt.le) j) *
                  (gramSchmidt ℝ (realRows B) (Fin.castLE (hr.trans hk_lt.le) j)).ofLp cf := by
              rw [WithLp.ofLp_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [PiLp.smul_apply, smul_eq_mul]
            rw [hP_cf]
            simpa [q] using hsum_eq
          obtain ⟨dr, hdr, hdreq, ⟨zr, hzr⟩, -⟩ :=
            prefixProj_mul_gramPrefixDet_int B hli t (hr.trans hk_lt.le)
          have hdr_le : (dr : ℝ) ≤ M ^ (2 * n) :=
            (hdreq ▸ gramPrefixDet_le_of_gs_le hgs (hr.trans hk_lt.le)).trans
              (pow_le_pow_right₀ hM (by omega))
          have hmul : (dr : ℝ) * (q : ℝ) = (zr cf : ℝ) := by
            have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x cf) hzr
            rw [PiLp.smul_apply, smul_eq_mul, ← hq_real, intToEuclidean_eq_ratToEuclidean,
              ratToEuclidean_apply] at h1
            simpa using h1
          have habs : |(q : ℝ)| ≤ ((m : ℝ) + 1) *
              ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) * M ^ (n + 1) := by
            have hPnorm := (norm_partialGSProj_le B hli t (hr.trans hk_lt.le)).1.trans (hrows t)
            have hcoord : |(q : ℝ)| ≤ ‖partialGSProj B t r‖ := by
              rw [hq_real]
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (partialGSProj B t r) cf
            have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            have hM1 : 1 ≤ M ^ (n + 1) := one_le_pow₀ hM
            have hC0 : 0 ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) :=
              mul_nonneg (pow_nonneg (by linarith [one_le_lllStepFactor n hM]) n)
                (Real.sqrt_nonneg _)
            calc |(q : ℝ)| ≤ 1 * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) * 1 := by
                  linarith [hcoord.trans hPnorm]
              _ ≤ ((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) *
                    M ^ (n + 1) := by
                  have h1 : 1 * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) ≤
                      ((m : ℝ) + 1) * ((lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) :=
                    mul_le_mul_of_nonneg_right hm1 hC0
                  exact mul_le_mul h1 hM1 zero_le_one (by positivity)
          obtain ⟨hnum, hden⟩ := rat_sizes_le_lllBitCap hM hMs hdr hdr_le hmul habs
          exact (ratFits_eq_true cap q).2 ⟨hnum, hden⟩
        rw [hgsum, list_sum_ofFn]
        apply Rat.cast_injective (α := ℝ)
        have hgs_eq := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x cf)
          (gramSchmidt_add_sum_coeff (𝕜 := ℝ) (realRows B) t)
        rw [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply] at hgs_eq
        have hbt_real : (realRows B t) cf = (B[t][cf] : ℝ) := by
          rw [realRows_apply, ratToEuclidean_apply]; simp
        have hGt_real : (gramSchmidt ℝ (realRows B) t) cf = (Gfull[t][cf] : ℝ) := by
          rw [← hGfull.ratToEuclidean_eq t, ratToEuclidean_apply]
        have hsum_real :
            (∑ j : Fin k,
              (gsCoeff Gfull B t (Fin.castLE hk_lt.le j) : ℝ) *
                (Gfull[Fin.castLE hk_lt.le j][cf] : ℝ)) =
            ∑ j ∈ Finset.Iio t,
              (gramSchmidtCoeff ℝ (realRows B) t j • gramSchmidt ℝ (realRows B) j) cf := by
          refine Finset.sum_bij (fun j _ => Fin.castLE hk_lt.le j)
            (fun j _ => Finset.mem_Iio.2 (Fin.lt_def.2 j.isLt))
            (fun _ _ _ _ h => Fin.castLE_injective _ h)
            (fun j hj => ⟨⟨j, Fin.lt_def.1 (Finset.mem_Iio.1 hj)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun j _ => ?_
          rw [PiLp.smul_apply, smul_eq_mul, hGfull.cast_gsCoeff,
            ← hGfull.ratToEuclidean_eq, ratToEuclidean_apply]
        have hgt_get : (Gfull[t].toList[c] : ℚ) = Gfull[t][cf] := rfl
        rw [hgt_get]
        simp only [Rat.cast_sub, Rat.cast_intCast, Rat.cast_sum, Rat.cast_mul]
        rw [hsum_real, ← hbt_real, ← hGt_real]
        linarith
      have hstep_def : gsRowStep n m cap (vecToLists B) Gcur k =
          let row := gsNewRow m cap (castRowList ((vecToLists B).getD k [])) Gcur k
          let G' := (List.range n).map fun i => if i == k then row else Gcur.getD i []
          if ratTableFits n m cap G' then G' else Gcur := rfl
      rw [hstep_def]
      dsimp only
      rw [hnewRow]
      have hG'_fits : ratTableFits n m cap
          ((List.range n).map fun i => if i == k then Gfull[t].toList else Gcur.getD i []) =
          true := by
        rw [ratTableFits_eq_true, List.length_map, List.length_range]
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
        have hi_lt : i < n := List.mem_range.1 hi
        by_cases hik : i = k
        · subst hik
          simp only [beq_self_eq_true, ↓reduceIte, Vector.length_toList, true_and]
          intro q hq
          obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hq
          have hc' : c < m := by simpa using hc
          exact hfits_gs t ⟨c, hc'⟩
        · have hne : (i == k) = false := beq_false_of_ne hik
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          let ifin : Fin n := ⟨i, hi_lt⟩
          rw [show i = (ifin : ℕ) from rfl, hget ifin]
          split_ifs with hlt
          · refine ⟨by simp, fun q hq => ?_⟩
            obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hq
            have hc' : c < m := by simpa using hc
            exact hfits_gs ifin ⟨c, hc'⟩
          · refine ⟨by rw [length_castRowList]; simp, fun q hq => ?_⟩
            obtain ⟨z, hz, rfl⟩ := mem_castRowList.1 hq
            obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hz
            have hc' : c < m := by simpa using hc
            exact hfits_cast ifin ⟨c, hc'⟩
      simp only [hG'_fits, ↓reduceIte]
      refine ⟨by simp, fun i => ?_⟩
      have hi : (i : ℕ) < ((List.range n).map fun idx =>
          if idx == k then Gfull[t].toList else Gcur.getD idx []).length := by simp
      rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range]
      by_cases hik : (i : ℕ) = k
      · have hit : i = t := Fin.ext hik
        subst hit
        simp [t]
      · have hne : ((i : ℕ) == k) = false := beq_false_of_ne hik
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [hget i]
        have hiff : (i : ℕ) < k ↔ (i : ℕ) < k + 1 := by omega
        simp [hiff]
  rw [gramSchmidtList_of_fits hinitFits]
  obtain ⟨hlen, hget⟩ := hstep_ind n le_rfl
  apply List.ext_getElem (by rw [hlen, ratVecToLists_length])
  intro i hi _
  have hi' : i < n := hlen ▸ hi
  have h1 := hget ⟨i, hi'⟩
  simp only [hi', ↓reduceIte] at h1
  rw [← List.getD_eq_getElem _ [] hi, h1]
  simp [ratVecToLists, Gfull]

private lemma subRowList_eq_vec {m n : ℕ} (B : Vector (Vector ℤ m) n) (i j : Fin n) (r : ℤ) :
    subRowList n m (vecToLists B) i j r = vecToLists (subRow B i j r) := by
  apply List.ext_getElem (by rw [length_subRowList, vecToLists_length])
  intro idx hidx _
  have hidx_lt : idx < n := by rwa [length_subRowList] at hidx
  set idxf : Fin n := ⟨idx, hidx_lt⟩
  rw [getElem_subRowList n m (vecToLists B) i j r hidx_lt]
  have hrhs : (vecToLists (subRow B i j r))[idx]'(by simp [vecToLists, hidx_lt]) =
      (subRow B i j r)[idxf].toList := by simp [vecToLists, idxf]
  rw [hrhs]
  by_cases h : idx = (i : ℕ)
  · have hid : idxf = i := Fin.ext h
    have heqb : (idx == (i : ℕ)) = true := beq_iff_eq.2 h
    simp only [heqb, ↓reduceIte, hid]
    apply List.ext_getElem (by simp)
    intro c hc _
    have hc_lt : c < m := by simpa using hc
    let cfin : Fin m := ⟨c, hc_lt⟩
    simp only [List.getElem_map, List.getElem_range]
    have hl : Cslib.rowEntry (vecToLists B) i c - r * Cslib.rowEntry (vecToLists B) j c =
        B[i][cfin] - r * B[j][cfin] := by
      rw [show c = (cfin : ℕ) from rfl, rowEntry_vecToLists, rowEntry_vecToLists]
    have hrow : rows (subRow B i j r) i cfin = B[i][cfin] - r * B[j][cfin] := by
      rw [rows_subRow, Function.update_self]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rows_apply]
    rw [hl, ← hrow, rows_apply]
    rfl
  · have hne : (idx == (i : ℕ)) = false := beq_false_of_ne h
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [show idx = (idxf : ℕ) from rfl, vecToLists_getD B idxf]
    have hne' : idxf ≠ i := fun heq => h (congrArg Fin.val heq)
    have hrow : rows (subRow B i j r) idxf = rows B idxf := by
      rw [rows_subRow, Function.update_of_ne hne']
    apply List.ext_getElem (by simp)
    intro c hc _
    have hc_lt : c < m := by simpa using hc
    let cfin : Fin m := ⟨c, hc_lt⟩
    have hEq := congrFun hrow cfin
    rw [rows_apply, rows_apply] at hEq
    exact hEq.symm

private lemma swapRowsList_eq_vec {m n : ℕ} (B : Vector (Vector ℤ m) n) (i j : Fin n) :
    swapRowsList n (vecToLists B) i j = vecToLists (swapRows B i j) := by
  apply List.ext_getElem (by rw [length_swapRowsList, vecToLists_length])
  intro idx hidx _
  have hidx_lt : idx < n := by rwa [length_swapRowsList] at hidx
  set idxf : Fin n := ⟨idx, hidx_lt⟩
  rw [getElem_swapRowsList n (vecToLists B) i j hidx_lt]
  have hrhs : (vecToLists (swapRows B i j))[idx]'(by simp [vecToLists, hidx_lt]) =
      (swapRows B i j)[idxf].toList := by simp [vecToLists, idxf]
  rw [hrhs]
  have hswap_rows : ∀ l : Fin n, rows (swapRows B i j) l = rows B (Equiv.swap i j l) := by
    intro l
    have h1 := congrFun (realRows_swapRows B i j) l
    rw [Function.comp_apply, realRows_eq_intToEuclidean, realRows_eq_intToEuclidean] at h1
    exact intToEuclidean_injective h1
  by_cases hi : idx = (i : ℕ)
  · have hid : idxf = i := Fin.ext hi
    have heqb : (idx == (i : ℕ)) = true := beq_iff_eq.2 hi
    simp only [heqb, ↓reduceIte, vecToLists_getD, hid]
    apply List.ext_getElem (by simp)
    intro c hc _
    have hc_lt : c < m := by simpa using hc
    have hEq := congrFun (hswap_rows i) ⟨c, hc_lt⟩
    rw [Equiv.swap_apply_left, rows_apply, rows_apply] at hEq
    exact hEq.symm
  · have hnei : (idx == (i : ℕ)) = false := beq_false_of_ne hi
    simp only [hnei, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : idx = (j : ℕ)
    · have hjd : idxf = j := Fin.ext hj
      have heqb : (idx == (j : ℕ)) = true := beq_iff_eq.2 hj
      simp only [heqb, ↓reduceIte, vecToLists_getD, hjd]
      apply List.ext_getElem (by simp)
      intro c hc _
      have hc_lt : c < m := by simpa using hc
      have hEq := congrFun (hswap_rows j) ⟨c, hc_lt⟩
      rw [Equiv.swap_apply_right, rows_apply, rows_apply] at hEq
      exact hEq.symm
    · have hnej : (idx == (j : ℕ)) = false := beq_false_of_ne hj
      simp only [hnej, Bool.false_eq_true, ↓reduceIte]
      rw [show idx = (idxf : ℕ) from rfl, vecToLists_getD]
      apply List.ext_getElem (by simp)
      intro c hc _
      have hc_lt : c < m := by simpa using hc
      have h1 : idxf ≠ i := fun heq => hi (congrArg Fin.val heq)
      have h2 : idxf ≠ j := fun heq => hj (congrArg Fin.val heq)
      have hEq := congrFun (hswap_rows idxf) ⟨c, hc_lt⟩
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, rows_apply, rows_apply] at hEq
      exact hEq.symm

private lemma reduceStepList_eq_vec {m n sM : ℕ} {M : ℝ} (hM : 1 ≤ M) (hMs : M ≤ (2 : ℝ) ^ sM)
    {G : Vector (Vector ℚ m) n} {B : Vector (Vector ℤ m) n}
    (hG : IsGramSchmidtRows G B) (hli : LinearIndependent ℝ (realRows B))
    (hgs : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M)
    (hrows : ∀ l : Fin n, ‖realRows B l‖ ≤ (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M))
    {i j : Fin n}
    (hres : ∀ l : Fin n, ‖realRows (vecReduceStep G B i j) l‖ ≤
      (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M)) :
    reduceStepList n m (lllBitCap n m sM) (ratVecToLists G) (vecToLists B) i j =
      vecToLists (vecReduceStep G B i j) := by
  have hvi : ‖intToEuclidean (fun c => B[i][c])‖ ≤
      (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by
    have hri := hrows i
    rw [realRows_eq_intToEuclidean] at hri
    have heq : rows B i = fun c => B[i][c] := funext (rows_apply B i)
    rwa [heq] at hri
  have hsub : subRowList n m (vecToLists B) i j
      (roundRat (projCoeffList (lllBitCap n m sM) ((ratVecToLists G).getD j [])
        (castRowList ((vecToLists B).getD i [])))) =
      vecToLists (vecReduceStep G B i j) := by
    rw [ratVecToLists_getD G j, vecToLists_getD B i,
      projCoeffList_gs_eq hM hMs hG hli hgs hvi j, ← gsCoeff_eq_projCoeff hG i j,
      roundRat_eq_round]
    exact subRowList_eq_vec B i j _
  have hfit : tableFits n m (lllBitCap n m sM)
      (subRowList n m (vecToLists B) i j
        (roundRat (projCoeffList (lllBitCap n m sM) ((ratVecToLists G).getD j [])
          (castRowList ((vecToLists B).getD i []))))) = true :=
    hsub ▸ tableFits_vecToLists hM hMs hres
  rw [reduceStepList_of_fits hfit, hsub]

private lemma reduceRowList_eq_vec {m n sM : ℕ} {M : ℝ} (hM : 1 ≤ M) (hMs : M ≤ (2 : ℝ) ^ sM)
    (G : Vector (Vector ℚ m) n) (i : Fin n) :
    ∀ (t a : ℕ) (B : Vector (Vector ℤ m) n),
      t ≤ (i : ℕ) → a + t ≤ n →
      IsGramSchmidtRows G B → LinearIndependent ℝ (realRows B) →
      (∀ l : Fin n, ‖gramSchmidt ℝ (realRows B) l‖ ^ 2 ≤ M) →
      (∀ l : Fin n, l ≠ i → ‖realRows B l‖ ^ 2 ≤ (n : ℝ) * M) →
      ‖realRows B i‖ ≤ (lllStepFactor n M) ^ a * Real.sqrt ((n : ℝ) * M) →
      reduceRowList n m (lllBitCap n m sM) (ratVecToLists G) i t (vecToLists B) =
        vecToLists (vecReduceRow G i t B) := by
  intro t
  induction t with
  | zero =>
    intro _ B _ _ _ _ _ _ _
    rw [reduceRowList_zero, vecReduceRow_zero]
  | succ t ih =>
    intro a B ht hat hG hli hgs hother hi
    have htn : t < n := lt_of_le_of_lt (Nat.le_of_succ_le ht) i.isLt
    have hti : (⟨t, htn⟩ : Fin n) < i := Fin.mk_lt_mk.2 ht
    have hC1 : 1 ≤ (lllStepFactor n M) ^ a := one_le_pow₀ (one_le_lllStepFactor n hM)
    have hR : Real.sqrt ((n : ℝ) * M) ≤ (lllStepFactor n M) ^ a * Real.sqrt ((n : ℝ) * M) := by
      calc Real.sqrt ((n : ℝ) * M) = 1 * Real.sqrt ((n : ℝ) * M) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
    have hrows_B : ∀ l : Fin n, ‖realRows B l‖ ≤
        (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by
      intro l
      rcases eq_or_ne l i with rfl | hne
      · exact hi.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (one_le_lllStepFactor n hM) (by omega)) (Real.sqrt_nonneg _))
      · have h1 : ‖realRows B l‖ ≤ Real.sqrt ((n : ℝ) * M) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hother l hne)
        have hCn : 1 ≤ (lllStepFactor n M) ^ n := one_le_pow₀ (one_le_lllStepFactor n hM)
        calc ‖realRows B l‖ ≤ 1 * Real.sqrt ((n : ℝ) * M) := by simpa using h1
          _ ≤ _ := mul_le_mul_of_nonneg_right hCn (Real.sqrt_nonneg _)
    set B₁ := vecReduceStep G B i ⟨t, htn⟩
    have hi₁ : ‖realRows B₁ i‖ ≤ (lllStepFactor n M) ^ (a + 1) * Real.sqrt ((n : ℝ) * M) := by
      have h1 := norm_vecReduceStep_le hM hG hli hgs (hother ⟨t, htn⟩ hti.ne) hi hR
      calc ‖realRows B₁ i‖
          ≤ lllStepFactor n M * ((lllStepFactor n M) ^ a * Real.sqrt ((n : ℝ) * M)) := h1
        _ = (lllStepFactor n M) ^ (a + 1) * Real.sqrt ((n : ℝ) * M) := by rw [pow_succ]; ring
    have hother₁ : ∀ l : Fin n, l ≠ i → ‖realRows B₁ l‖ ^ 2 ≤ (n : ℝ) * M := by
      intro l hl
      rw [realRows_vecReduceStep_of_ne G B hl]
      exact hother l hl
    have hrows_B₁ : ∀ l : Fin n, ‖realRows B₁ l‖ ≤
        (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by
      intro l
      rcases eq_or_ne l i with rfl | hne
      · exact hi₁.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (one_le_lllStepFactor n hM) (by omega)) (Real.sqrt_nonneg _))
      · have h1 : ‖realRows B₁ l‖ ≤ Real.sqrt ((n : ℝ) * M) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hother₁ l hne)
        have hCn : 1 ≤ (lllStepFactor n M) ^ n := one_le_pow₀ (one_le_lllStepFactor n hM)
        calc ‖realRows B₁ l‖ ≤ 1 * Real.sqrt ((n : ℝ) * M) := by simpa using h1
          _ ≤ _ := mul_le_mul_of_nonneg_right hCn (Real.sqrt_nonneg _)
    have hstep := isSizeStep_vecReduceStep G B hti
    have hgs₁ : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B₁) l‖ ^ 2 ≤ M := by
      intro l; rw [hstep.gramSchmidt_eq]; exact hgs l
    have hstep_eq : reduceStepList n m (lllBitCap n m sM) (ratVecToLists G) (vecToLists B)
        (i : ℕ) t = vecToLists B₁ :=
      reduceStepList_eq_vec hM hMs hG hli hgs hrows_B hrows_B₁ (j := ⟨t, htn⟩)
    rw [reduceRowList_succ, vecReduceRow_succ _ _ htn, hstep_eq]
    exact ih (a + 1) B₁ (Nat.le_of_succ_le ht) (by omega)
      (hG.of_isSizeStep hstep) (hstep.linearIndependent hli) hgs₁ hother₁ hi₁

private lemma lllStepList_eq_vecLllStep {m n sM : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (hMs : M ≤ (2 : ℝ) ^ sM) {B : Vector (Vector ℤ m) n} {k : ℕ}
    (hli : LinearIndependent ℝ (realRows B)) (hinv : LLLNormInv M B k) :
    lllStepList n m (lllBitCap n m sM) (vecToLists B, k) =
      (vecToLists (vecLllStep (B, k)).1, (vecLllStep (B, k)).2) := by
  by_cases hk : k < n
  · by_cases h0 : k = 0
    · subst h0
      rw [lllStepList_zero hk, vecLllStep_zero hk]
    · have hrows_B : ∀ i : Fin n, ‖realRows B i‖ ≤
          (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := hinv.norm_row_le hM
      have hGeq : gramSchmidtList n m (lllBitCap n m sM) (vecToLists B) =
          ratVecToLists (gramSchmidtRows B) :=
        gramSchmidtList_eq_gramSchmidtRows hM hMs hli hinv.gs_le hrows_B
      have hk1 : (⟨k - 1, by omega⟩ : Fin n) < ⟨k, hk⟩ := Fin.mk_lt_mk.2 (by omega)
      have hG := isGramSchmidtRows_gramSchmidtRows B
      set G := gramSchmidtRows B
      set B₁ := vecReduceStep G B ⟨k, hk⟩ ⟨k - 1, by omega⟩
      have hC1 : 1 ≤ (lllStepFactor n M) ^ (n - k) := one_le_pow₀ (one_le_lllStepFactor n hM)
      have hR : Real.sqrt ((n : ℝ) * M) ≤
          (lllStepFactor n M) ^ (n - k) * Real.sqrt ((n : ℝ) * M) := by
        calc Real.sqrt ((n : ℝ) * M) = 1 * Real.sqrt ((n : ℝ) * M) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
      have hi₁ : ‖realRows B₁ ⟨k, hk⟩‖ ≤
          (lllStepFactor n M) ^ (n - k + 1) * Real.sqrt ((n : ℝ) * M) := by
        have h1 := norm_vecReduceStep_le hM hG hli hinv.gs_le
          (hinv.other_le ⟨k - 1, by omega⟩ (by simp; omega)) (hinv.cur_le hk) hR
        calc ‖realRows B₁ ⟨k, hk⟩‖
            ≤ lllStepFactor n M *
                ((lllStepFactor n M) ^ (n - k) * Real.sqrt ((n : ℝ) * M)) := h1
          _ = (lllStepFactor n M) ^ (n - k + 1) * Real.sqrt ((n : ℝ) * M) := by
              rw [pow_succ]; ring
      have hother₁ : ∀ l : Fin n, l ≠ ⟨k, hk⟩ → ‖realRows B₁ l‖ ^ 2 ≤ (n : ℝ) * M := by
        intro l hl
        rw [realRows_vecReduceStep_of_ne G B hl]
        exact hinv.other_le l (fun h => hl (Fin.ext h))
      have hrows_B₁ : ∀ l : Fin n, ‖realRows B₁ l‖ ≤
          (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by
        intro l
        rcases eq_or_ne l ⟨k, hk⟩ with rfl | hne
        · exact hi₁.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (one_le_lllStepFactor n hM) (by omega)) (Real.sqrt_nonneg _))
        · have h1 : ‖realRows B₁ l‖ ≤ Real.sqrt ((n : ℝ) * M) := by
            rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hother₁ l hne)
          have hCn : 1 ≤ (lllStepFactor n M) ^ n := one_le_pow₀ (one_le_lllStepFactor n hM)
          calc ‖realRows B₁ l‖ ≤ 1 * Real.sqrt ((n : ℝ) * M) := by simpa using h1
            _ ≤ _ := mul_le_mul_of_nonneg_right hCn (Real.sqrt_nonneg _)
      have hB₁_eq : reduceStepList n m (lllBitCap n m sM) (ratVecToLists G) (vecToLists B)
          k (k - 1) = vecToLists B₁ :=
        reduceStepList_eq_vec hM hMs hG hli hinv.gs_le hrows_B hrows_B₁
      have hstep := isSizeStep_vecReduceStep G B hk1
      have hG₁ : IsGramSchmidtRows G B₁ := hG.of_isSizeStep hstep
      have hli₁ := hstep.linearIndependent hli
      have hgs₁ : ∀ l : Fin n, ‖gramSchmidt ℝ (realRows B₁) l‖ ^ 2 ≤ M := by
        intro l; rw [hstep.gramSchmidt_eq]; exact hinv.gs_le l
      have hex_iff : exchangeCondList (lllBitCap n m sM) (ratVecToLists G) (vecToLists B₁)
          (k - 1) k = true ↔ exchangeCondQ (3 / 4) G B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩ := by
        let km1 : Fin n := ⟨k - 1, by omega⟩
        let kf : Fin n := ⟨k, hk⟩
        have hGkm1 : (ratVecToLists G).getD (k - 1) [] = G[km1].toList :=
          ratVecToLists_getD G km1
        have hGkf : (ratVecToLists G).getD k [] = G[kf].toList := ratVecToLists_getD G kf
        have hBkf : (vecToLists B₁).getD k [] = B₁[kf].toList := vecToLists_getD B₁ kf
        have hvk : ‖intToEuclidean (fun c => B₁[kf][c])‖ ≤
            (lllStepFactor n M) ^ n * Real.sqrt ((n : ℝ) * M) := by
          have hrk := hrows_B₁ kf
          rw [realRows_eq_intToEuclidean] at hrk
          have heq : rows B₁ kf = fun c => B₁[kf][c] := funext (rows_apply B₁ kf)
          rwa [heq] at hrk
        have hd1 := dotRatList_gs_self_eq hM hMs hG₁ hli₁ hgs₁ km1
        have hd2 := dotRatList_gs_self_eq hM hMs hG₁ hli₁ hgs₁ kf
        have hmu := projCoeffList_gs_eq hM hMs hG₁ hli₁ hgs₁ hvk km1
        have hmu_eq : projCoeff (fun c : Fin m => G[km1][c]) (fun c : Fin m => (B₁[kf][c] : ℚ)) =
            gsCoeff G B₁ kf km1 := (gsCoeff_eq_projCoeff hG₁ kf km1).symm
        rw [exchangeCondList_eq_true, exchangeCondQ]
        rw [hGkm1, hGkf, hBkf, hd1, hd2, hmu, hmu_eq, sq]
      by_cases hex : exchangeCondQ (3 / 4) G B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩
      · have hexT : exchangeCondList (lllBitCap n m sM)
            (gramSchmidtList n m (lllBitCap n m sM) (vecToLists B))
            (reduceStepList n m (lllBitCap n m sM)
              (gramSchmidtList n m (lllBitCap n m sM) (vecToLists B)) (vecToLists B) k (k - 1))
            (k - 1) k = true := by
          rw [hGeq, hB₁_eq]; exact hex_iff.2 hex
        rw [lllStepList_pos_of_exchange hk h0 hexT, hGeq, hB₁_eq,
          vecLllStep_pos_of_exchange hk h0 hex]
        have hred := reduceRowList_eq_vec hM hMs G ⟨k, hk⟩ (k - 1) (n - k + 1) B₁
          (by simp) (by omega) hG₁ hli₁ hgs₁ hother₁ hi₁
        exact Prod.ext hred rfl
      · have hexF : exchangeCondList (lllBitCap n m sM)
            (gramSchmidtList n m (lllBitCap n m sM) (vecToLists B))
            (reduceStepList n m (lllBitCap n m sM)
              (gramSchmidtList n m (lllBitCap n m sM) (vecToLists B)) (vecToLists B) k (k - 1))
            (k - 1) k = false := by
          rw [hGeq, hB₁_eq]; exact Bool.eq_false_iff.2 fun h => hex (hex_iff.1 h)
        rw [lllStepList_pos_of_not_exchange hk h0 hexF, hGeq, hB₁_eq,
          vecLllStep_pos_of_not_exchange hk h0 hex]
        exact Prod.ext (swapRowsList_eq_vec B₁ ⟨k - 1, by omega⟩ ⟨k, hk⟩) rfl
  · rw [lllStepList_of_not_lt hk, vecLllStep_of_not_lt hk]

private lemma tableSqNormSum_vecToLists_cast {m n : ℕ} (B : Vector (Vector ℤ m) n) :
    (tableSqNormSum (vecToLists B) : ℤ) = ∑ i : Fin n, ∑ c : Fin m, B[i][c] * B[i][c] := by
  rw [tableSqNormSum_eq]
  unfold vecToLists
  have hrow : ∀ i : Fin n,
      (B[i].toList.map fun z => z * z).sum = ∑ c : Fin m, B[i][c] * B[i][c] := by
    intro i
    have hl : B[i].toList.map (fun z => z * z) = List.ofFn fun c : Fin m => B[i][c] * B[i][c] := by
      apply List.ext_getElem (by simp)
      intro c hc _
      simp only [List.length_map, Vector.length_toList] at hc
      simp
    rw [hl, list_sum_ofFn]
  have houter :
      ((B.map Vector.toList).toList.map fun (r : List ℤ) => (r.map fun z => z * z).sum) =
      List.ofFn fun i : Fin n => ∑ c : Fin m, B[i][c] * B[i][c] := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, Vector.length_toList] at hi
    simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map, List.getElem_ofFn]
    exact hrow ⟨i, hi⟩
  rw [houter, list_sum_ofFn]
  have hnn : 0 ≤ ∑ i : Fin n, ∑ c : Fin m, B[i][c] * B[i][c] :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Int.toNat_of_nonneg hnn

private lemma norm_sq_realRows_le_tableSqNormSum {m n : ℕ} (B : Vector (Vector ℤ m) n) (i : Fin n) :
    ‖realRows B i‖ ^ 2 ≤ (tableSqNormSum (vecToLists B) : ℝ) := by
  have hsum : (tableSqNormSum (vecToLists B) : ℝ) =
      ∑ i' : Fin n, ∑ c : Fin m, (B[i'][c] : ℝ) * (B[i'][c] : ℝ) := by
    have h1 : ((tableSqNormSum (vecToLists B) : ℤ) : ℝ) =
        ((∑ i' : Fin n, ∑ c : Fin m, B[i'][c] * B[i'][c] : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) (tableSqNormSum_vecToLists_cast B)
    simpa using h1
  rw [hsum, norm_sq_realRows]
  have hle : ∑ c : Fin m, (B[i][c] : ℝ) * (B[i][c] : ℝ) ≤
      ∑ i' : Fin n, ∑ c : Fin m, (B[i'][c] : ℝ) * (B[i'][c] : ℝ) :=
    Finset.single_le_sum
      (f := fun i' : Fin n => ∑ c : Fin m, (B[i'][c] : ℝ) * (B[i'][c] : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  simpa [dotProduct, rows_apply] using hle

private lemma potential_realRows_lt_size_budget {m n : ℕ} (B₀ : Vector (Vector ℤ m) n) :
    let sM := (tableSqNormSum (vecToLists B₀) + 1).size
    potential (realRows B₀) < (((3 / 4 : ℚ) : ℝ)⁻¹) ^ (3 * (sM + 1) * (n * n) + 1) := by
  intro sM
  have hgt : (1 : ℝ) < ((3 / 4 : ℚ) : ℝ)⁻¹ := by norm_num
  have h2_le : (2 : ℝ) ≤ (((3 / 4 : ℚ) : ℝ)⁻¹) ^ 3 := by norm_num
  have hM : (tableSqNormSum (vecToLists B₀) : ℝ) ≤ (2 : ℝ) ^ (sM + 1) := by
    have hlt : tableSqNormSum (vecToLists B₀) < 2 ^ sM :=
      (Nat.lt_succ_self _).trans (Nat.lt_size_self _)
    have hle : tableSqNormSum (vecToLists B₀) ≤ 2 ^ (sM + 1) :=
      hlt.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast hle
  have htri : n * (n - 1) / 2 ≤ n * n :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  calc potential (realRows B₀)
      ≤ (tableSqNormSum (vecToLists B₀) : ℝ) ^ (n * (n - 1) / 2) :=
          potential_le (norm_sq_realRows_le_tableSqNormSum B₀)
    _ ≤ ((2 : ℝ) ^ (sM + 1)) ^ (n * (n - 1) / 2) := by gcongr
    _ ≤ (((((3 / 4 : ℚ) : ℝ)⁻¹) ^ 3) ^ (sM + 1)) ^ (n * (n - 1) / 2) := by gcongr
    _ = (((3 / 4 : ℚ) : ℝ)⁻¹) ^ (3 * (sM + 1) * (n * (n - 1) / 2)) := by
        rw [← pow_mul, ← pow_mul, mul_assoc]
    _ ≤ (((3 / 4 : ℚ) : ℝ)⁻¹) ^ (3 * (sM + 1) * (n * n)) :=
        pow_le_pow_right₀ hgt.le (Nat.mul_le_mul_left _ htri)
    _ < (((3 / 4 : ℚ) : ℝ)⁻¹) ^ (3 * (sM + 1) * (n * n) + 1) :=
        pow_lt_pow_right₀ hgt (Nat.lt_succ_self _)

/-- **Core specification of `lllIntTable`**: on any linearly independent integer basis `B`,
`lllIntTable (vecToIntTable B)` produces a well-formed `3/4`-reduced integer basis spanning the
exact same lattice as `B`. -/
theorem lllIntTable_spec {m n : ℕ} (B₀ : Vector (Vector ℤ m) n)
    (hli : LinearIndependent ℝ (realRows B₀)) :
    ∃ B' : Vector (Vector ℤ m) n,
      lllIntTable (vecToIntTable B₀) = vecToIntTable B' ∧
      IsReduced (3 / 4) (realRows B') ∧
      LinearIndependent ℝ (realRows B') ∧
      Submodule.span ℤ (Set.range (rows B')) = Submodule.span ℤ (Set.range (rows B₀)) := by
  let sM := (tableSqNormSum (vecToLists B₀) + 1).size
  let cap := lllBitCap n m sM
  let s0 := 3 * (sM + 1) * (n * n) + 1
  let fuel := n + 2 * s0
  let M : ℝ := (tableSqNormSum (vecToLists B₀) : ℝ) + 1
  have hM : 1 ≤ M := by simp [M]
  have hMs : M ≤ (2 : ℝ) ^ sM := by
    have hlt : tableSqNormSum (vecToLists B₀) + 1 < 2 ^ sM := Nat.lt_size_self _
    have : ((tableSqNormSum (vecToLists B₀) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ sM := by exact_mod_cast hlt.le
    simpa [M] using this
  have hB₀ : ∀ i : Fin n, ‖realRows B₀ i‖ ^ 2 ≤ M := fun i =>
    (norm_sq_realRows_le_tableSqNormSum B₀ i).trans (by simp [M])
  have hinit : LLLFullInv M B₀ B₀ 0 s0 :=
    ⟨hli, PrefixReduced.zero _ _, potential_realRows_lt_size_budget B₀, rfl,
      lllNormInv_init hM B₀ hB₀⟩
  have hiter_eq : ∀ t : ℕ,
      (lllStepList n m cap)^[t] (vecToLists B₀, 0) =
        (vecToLists (vecLllStep^[t] (B₀, 0)).1, (vecLllStep^[t] (B₀, 0)).2) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      obtain ⟨_, hinvt, _⟩ := vecLllStep_iterate_inv hM t B₀ 0 s0 hinit
      exact lllStepList_eq_vecLllStep hM hMs hinvt.li hinvt.normInv
  have hwf : (vecToIntTable B₀).WellFormed := wellFormed_vecToIntTable B₀
  obtain ⟨_, hfin, hdone⟩ := vecLllStep_iterate_inv hM fuel B₀ 0 s0 hinit
  have hk_ge : n ≤ (vecLllStep^[fuel] (B₀, 0)).2 := hdone (by dsimp only [fuel]; omega)
  have hq : (3 / 4 : ℝ) = ((3 / 4 : ℚ) : ℝ) := by norm_num
  refine ⟨(vecLllStep^[fuel] (B₀, 0)).1, ?_, hq ▸ hfin.prefixRed.isReduced hk_ge, hfin.li,
    hfin.span_eq⟩
  rw [lllIntTable_of_wf hwf.1 hwf.2]
  dsimp only [sM, cap, s0, fuel] at hiter_eq ⊢
  simp only [numRows_vecToIntTable, numCols_vecToIntTable, rows_vecToIntTable]
  rw [hiter_eq fuel]
  rfl

end Agreement

/-! ### Theorem 5: `GapSVP_{2^{k/2}}` in deterministic polynomial time -/

section Theorem5

private lemma dotIntList_toList {m : ℕ} (v : Vector ℤ m) :
    dotIntList v.toList v.toList = dotProduct (fun c : Fin m => v[c]) (fun c : Fin m => v[c]) := by
  rw [dotIntList_eq]
  have h : (v.toList.zip v.toList).map (fun p => p.1 * p.2) =
      List.ofFn fun c : Fin m => v[c] * v[c] := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_zip, Vector.length_toList, min_self] at hi
    simp
  rw [h, list_sum_ofFn]
  rfl

/-- **Theorem 5 (integer basis form)**: `lllGapSVPIntDecider` is a deterministic polynomial-time
decider for `GapSVP_{2^{(k-1)/2}}` (and hence `GapSVP_{2^{k/2}}`) on any linearly independent
`k × d` integer basis (`k ≥ 1`). -/
theorem theorem5_lll_gapSVP_int {k d : ℕ} (hk : 1 ≤ k) (B : Vector (Vector ℤ d) k)
    (hli : LinearIndependent ℝ (realRows B)) (r : ℚ) (hr : 0 ≤ r) :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range (realRows B))
    (ZLattice.minimum L ≤ (r : ℝ) → lllGapSVPIntDecider (vecToIntTable B, r) = true) ∧
    ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (r : ℝ) < ZLattice.minimum L →
      lllGapSVPIntDecider (vecToIntTable B, r) = false) := by
  intro L
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨B', hB'eq, hred, hli', hspan⟩ := lllIntTable_spec B hli
  have hspanL : Submodule.span ℤ (Set.range (realRows B')) = L := by
    dsimp only [L]
    rw [span_realRows, span_realRows, hspan]
  have hdec : lllGapSVPIntDecider (vecToIntTable B, r) =
      decide ((dotIntList B'[0].toList B'[0].toList : ℚ) ≤
        ((2 ^ k' : ℕ) : ℚ) * r ^ 2) := by
    have hget0 : (vecToLists B').getD 0 [] = B'[0].toList := vecToLists_getD B' 0
    rw [lllGapSVPIntDecider_of_pos (by simp) hr, numRows_vecToIntTable, Nat.add_sub_cancel,
      hB'eq, rows_vecToIntTable, hget0]
  have hnorm_b0 : ‖realRows B' 0‖ ^ 2 = ((dotIntList B'[0].toList B'[0].toList : ℤ) : ℝ) := by
    rw [dotIntList_toList, norm_sq_realRows]
    simp [dotProduct, rows_apply]
  have hb0_mem : realRows B' 0 ∈ L := hspanL ▸ Submodule.subset_span ⟨0, rfl⟩
  have hb0_ne : realRows B' 0 ≠ 0 := hli'.ne_zero 0
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hb0_mem
    exact hb0_ne hb0_mem
  have _ : DiscreteTopology L := by
    let Zstd : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
    have hle : L ≤ Zstd := by
      dsimp only [L]
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, realRows_eq_intToEuclidean]
      have hdecomp : intToEuclidean (rows B i) =
          ∑ c : Fin d, (rows B i c) • (EuclideanSpace.basisFun (Fin d) ℝ).toBasis c := by
        ext c
        rw [intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply, WithLp.ofLp_sum,
          Finset.sum_apply]
        simp [EuclideanSpace.basisFun_apply]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun c _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    have hinj : Function.Injective (Submodule.inclusion hle) := Submodule.inclusion_injective hle
    exact DiscreteTopology.of_continuous_injective
      (continuous_subtype_val.subtype_mk _) hinj
  constructor
  · intro hmin
    rw [hdec, decide_eq_true_eq]
    obtain ⟨x, hxL, hx0, hxn⟩ := ZLattice.exists_norm_eq_minimum hL_ne
    have hlll := hred.norm_sq_le (by norm_num) (by norm_num) (hspanL.symm ▸ hxL) hx0
    have h4 : (4 : ℝ) / (4 * (3 / 4 : ℝ) - 1) = 2 := by norm_num
    rw [h4, hnorm_b0, hxn] at hlll
    have hrx : ZLattice.minimum L ^ 2 ≤ (r : ℝ) ^ 2 :=
      pow_le_pow_left₀ (ZLattice.minimum_nonneg L) hmin 2
    have hineq : ((dotIntList B'[0].toList B'[0].toList : ℤ) : ℝ) ≤
        (2 : ℝ) ^ k' * (r : ℝ) ^ 2 :=
      hlll.trans (mul_le_mul_of_nonneg_left hrx (by positivity))
    exact_mod_cast hineq
  · intro hmin
    rw [hdec, decide_eq_false_iff_not, not_le]
    have hmin_le : ZLattice.minimum L ≤ ‖realRows B' 0‖ := ZLattice.minimum_le_norm hb0_mem hb0_ne
    have hpow_eq : ((2 : ℝ) ^ (((((k' + 1 : ℕ) : ℝ) - 1) / 2))) ^ 2 = (2 : ℝ) ^ k' := by
      have hexp : (((k' + 1 : ℕ) : ℝ) - 1) / 2 = (k' : ℝ) / 2 := by push_cast; ring
      rw [hexp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp [Real.rpow_natCast]
    have hlt_sq : ((2 : ℝ) ^ ((((k' + 1 : ℕ) : ℝ) - 1) / 2) * (r : ℝ)) ^ 2 <
        ‖realRows B' 0‖ ^ 2 :=
      pow_lt_pow_left₀ (hmin.trans_le hmin_le) (by positivity) two_ne_zero
    rw [mul_pow, hpow_eq, hnorm_b0] at hlt_sq
    exact_mod_cast hlt_sq

theorem globalDenomProd_pos (M : RatTable) : 0 < globalDenomProd M := by
  rw [globalDenomProd_eq]
  suffices ∀ (l : List (List ℚ)) (acc : ℕ), 0 < acc →
      0 < l.foldl (fun a r => a * rowDenomProd r) acc from this M.rows 1 Nat.one_pos
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons r l ih =>
    intro acc h
    refine ih _ (Nat.mul_pos h ?_)
    unfold rowDenomProd
    suffices ∀ (qs : List ℚ) (a : ℕ), 0 < a → 0 < qs.foldl (fun x q => x * q.den) a from
      this r 1 Nat.one_pos
    intro qs
    induction qs with
    | nil => intro a ha; exact ha
    | cons q qs ihq => intro a ha; exact ihq _ (Nat.mul_pos ha q.den_pos)

private lemma den_dvd_rowDenomProd {r : List ℚ} {q : ℚ} (hq : q ∈ r) : q.den ∣ rowDenomProd r := by
  unfold rowDenomProd
  suffices ∀ (l : List ℚ) (acc : ℕ),
      (q ∈ l → q.den ∣ l.foldl (fun a x => a * x.den) acc) ∧
      (q.den ∣ acc → q.den ∣ l.foldl (fun a x => a * x.den) acc) from (this r 1).1 hq
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun h => absurd h List.not_mem_nil, id⟩
  | cons x l ih =>
    intro acc
    refine ⟨fun hm => ?_, fun hd => (ih _).2 (dvd_mul_of_dvd_left hd _)⟩
    rcases List.mem_cons.1 hm with rfl | hml
    · exact (ih _).2 (dvd_mul_left _ _)
    · exact (ih _).1 hml

theorem entry_den_dvd_globalDenomProd (M : RatTable) (i j : ℕ) :
    (M.entry i j).den ∣ globalDenomProd M := by
  unfold Cslib.RowTable.entry
  by_cases hi : i < M.rows.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hj : j < M.rows[i].length
    · rw [List.getD_eq_getElem _ _ hj]
      have hmem_row : M.rows[i] ∈ M.rows := List.getElem_mem hi
      have hmem_q : M.rows[i][j] ∈ M.rows[i] := List.getElem_mem hj
      have hd1 : M.rows[i][j].den ∣ rowDenomProd M.rows[i] := den_dvd_rowDenomProd hmem_q
      rw [globalDenomProd_eq]
      suffices ∀ (l : List (List ℚ)) (acc : ℕ),
          (M.rows[i] ∈ l → M.rows[i][j].den ∣ l.foldl (fun a r => a * rowDenomProd r) acc) ∧
          (M.rows[i][j].den ∣ acc →
            M.rows[i][j].den ∣ l.foldl (fun a r => a * rowDenomProd r) acc)
        from (this M.rows 1).1 hmem_row
      intro l
      induction l with
      | nil => intro acc; exact ⟨fun h => absurd h List.not_mem_nil, id⟩
      | cons r l ih =>
        intro acc
        refine ⟨fun hm => ?_, fun hd => (ih _).2 (dvd_mul_of_dvd_left hd _)⟩
        rcases List.mem_cons.1 hm with rfl | hml
        · exact (ih _).2 (dvd_mul_of_dvd_right hd1 _)
        · exact (ih _).1 hml
    · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
      simp
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    simp

/-- **Theorem 5** (Lenstra–Lenstra–Lovász 1982): `GapSVP_{2^{k/2}}` on rational `k × d` bases
(`k ≥ 1`) is decidable in deterministic polynomial time by `lllGapSVPDecider`. -/
theorem theorem5_lll_gapSVP (M : RatTable) (hk : 1 ≤ M.numRows)
    (hli : LinearIndependent ℝ fun i : Fin M.numRows =>
      ratToEuclidean fun j : Fin M.numCols => M.toMatrix i j)
    (r : ℚ) (hr : 0 ≤ r) :
    let b : Fin M.numRows → EuclideanSpace ℝ (Fin M.numCols) :=
      fun i => ratToEuclidean fun j => M.toMatrix i j
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin M.numCols)) := Submodule.span ℤ (Set.range b)
    (ZLattice.minimum L ≤ (r : ℝ) → lllGapSVPDecider (M, r) = true) ∧
    ((2 : ℝ) ^ ((M.numRows : ℝ) / 2) * (r : ℝ) < ZLattice.minimum L →
      lllGapSVPDecider (M, r) = false) := by
  intro b L
  let D : ℕ := globalDenomProd M
  have hDpos : 0 < D := globalDenomProd_pos M
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  let B : Vector (Vector ℤ M.numCols) M.numRows :=
    Vector.ofFn fun i => Vector.ofFn fun j =>
      let q := M.entry i j
      q.num * Int.ofNat (D / q.den)
  have hscale_eq : scaleRatTable M = vecToIntTable B := by
    refine Cslib.RowTable.eq_of_wellFormed_of_entry_eq (scaleRatTable_wellFormed M)
      (wellFormed_vecToIntTable B) (by rw [scaleRatTable_numRows, numRows_vecToIntTable])
      (by rw [scaleRatTable_numCols, numCols_vecToIntTable]) ?_
    intro i hi j hj
    rw [scaleRatTable_numRows] at hi
    rw [scaleRatTable_numCols] at hj
    rw [scaleRatTable_entry M hi hj, entry_vecToIntTable B hi hj]
    simp [B, D]
  have hrows_scale : ∀ i : Fin M.numRows, realRows B i = (D : ℝ) • b i := by
    intro i
    ext c
    rw [realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply,
      PiLp.smul_apply, smul_eq_mul, show b i c = (M.toMatrix i c : ℝ) by
        simp [b, ratToEuclidean_apply]]
    have hq : M.toMatrix i c = M.entry i c := rfl
    rw [hq]
    set q := M.entry i c
    have hdvd : q.den ∣ D := entry_den_dvd_globalDenomProd M i c
    have hdiv_mul : (D / q.den : ℕ) * q.den = D := Nat.div_mul_cancel hdvd
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den q).symm
    have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hdiv_real : ((D / q.den : ℕ) : ℝ) = (D : ℝ) / (q.den : ℝ) := by
      rw [eq_div_iff hden0]
      exact_mod_cast hdiv_mul
    have hBic : B[i][c] = q.num * Int.ofNat (D / q.den) := by simp [B, q]
    rw [rows_apply, hBic, Rat.cast_intCast, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast,
      hdiv_real, hq_eq]
    ring
  have hliB : LinearIndependent ℝ (realRows B) := by
    have hfun : realRows B = (D : ℝ) • b := funext hrows_scale
    rw [hfun]
    exact hli.units_smul (fun _ => Units.mk0 (D : ℝ) hDposR.ne')
  have hL_scale : Submodule.span ℤ (Set.range (realRows B)) =
      L.map ((LinearMap.lsmul ℝ _ (D : ℝ)).restrictScalars ℤ) := by
    dsimp only [L]
    rw [Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_image, LinearMap.coe_restrictScalars, LinearMap.lsmul_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨b i, ⟨i, rfl⟩, (hrows_scale i).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, hrows_scale i⟩
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hb0 : b ⟨0, hk⟩ ∈ L := Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact hli.ne_zero ⟨0, hk⟩ hb0
  have hLB_ne : Submodule.span ℤ (Set.range (realRows B)) ≠ ⊥ := by
    intro hbot
    have hb0 : realRows B ⟨0, hk⟩ ∈ Submodule.span ℤ (Set.range (realRows B)) :=
      Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact hliB.ne_zero ⟨0, hk⟩ hb0
  have hmin_scale : ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B))) =
      (D : ℝ) * ZLattice.minimum L := by
    apply le_antisymm
    · have h1 : ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B))) / (D : ℝ) ≤
          ZLattice.minimum L := by
        rw [ZLattice.le_minimum_iff hL_ne]
        intro x hxL hx0
        rw [div_le_iff₀ hDposR]
        have hmem : (D : ℝ) • x ∈ Submodule.span ℤ (Set.range (realRows B)) := by
          rw [hL_scale]
          exact Submodule.mem_map_of_mem hxL
        have hne : (D : ℝ) • x ≠ 0 := smul_ne_zero hDposR.ne' hx0
        have hle := ZLattice.minimum_le_norm hmem hne
        rw [norm_smul, Real.norm_of_nonneg hDposR.le] at hle
        linarith
      exact (div_le_iff₀ hDposR).1 h1 |>.trans_eq (mul_comm _ _)
    · rw [ZLattice.le_minimum_iff hLB_ne]
      intro y hy hy0
      rw [hL_scale] at hy
      obtain ⟨x, hxL, rfl⟩ := Submodule.mem_map.1 hy
      have hx0 : x ≠ 0 := fun h0 => hy0 (by simp [h0])
      have hnorm : ‖((LinearMap.lsmul ℝ _ (D : ℝ)).restrictScalars ℤ) x‖ = (D : ℝ) * ‖x‖ := by
        simp [norm_smul]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (ZLattice.minimum_le_norm hxL hx0) hDposR.le
  have hdec_eq : lllGapSVPDecider (M, r) = lllGapSVPIntDecider (vecToIntTable B, (D : ℚ) * r) := by
    rw [lllGapSVPDecider_of_pos (by omega) hr, hscale_eq]
  have hthm := theorem5_lll_gapSVP_int hk B hliB ((D : ℚ) * r) (by positivity)
  dsimp only at hthm
  rw [hmin_scale] at hthm
  constructor
  · intro hle
    rw [hdec_eq]
    refine hthm.1 ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hle hDposR.le
  · intro hgt
    rw [hdec_eq]
    refine hthm.2 ?_
    have hpow_le : (2 : ℝ) ^ (((M.numRows : ℝ) - 1) / 2) ≤ (2 : ℝ) ^ ((M.numRows : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h1 : (2 : ℝ) ^ (((M.numRows : ℝ) - 1) / 2) * (r : ℝ) < ZLattice.minimum L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_le (by exact_mod_cast hr)) hgt
    push_cast
    calc (2 : ℝ) ^ (((M.numRows : ℝ) - 1) / 2) * ((D : ℝ) * (r : ℝ))
        = (D : ℝ) * ((2 : ℝ) ^ (((M.numRows : ℝ) - 1) / 2) * (r : ℝ)) := by ring
      _ < (D : ℝ) * ZLattice.minimum L := mul_lt_mul_of_pos_left h1 hDposR

end Theorem5

end Papers.lipics_itcs_2023_98
