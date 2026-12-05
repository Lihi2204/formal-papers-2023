module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière, "On
   linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.NuTamari.Path
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted Altitudes, Excursions, $\delta$-Rotations, and the Alt $\nu$-Tamari Poset

Given a fixed lattice path $\nu = (\nu_0, \dots, \nu_n)$ and an increment vector
$\delta = (\delta_1, \dots, \delta_n) \in \mathbb{N}^n$ satisfying $\delta_i \le \nu_i$ for every
$1 \le i \le n$ (indexed in Lean as `w : Fin n → ℕ` with `∀ i, w i ≤ ν i.succ`), this module
formalizes the path-combinatorial construction of the alt $\nu$-Tamari poset
$\mathrm{Tam}_\nu(\delta)$ from `arXiv:2305.02250v1`
(`alt-nu-tamari.tex`, Section 4.1, lines 657–720).

## Main declarations

- `Papers.arxiv_2305_02250.IsIncrementVec`, `Papers.arxiv_2305_02250.isIncrementVec_def`,
  `Papers.arxiv_2305_02250.isIncrementVec_iff`, `Papers.arxiv_2305_02250.IsIncrementVec.max`,
  `Papers.arxiv_2305_02250.IsIncrementVec.zero`, `Papers.arxiv_2305_02250.IsIncrementVec.mono`,
  `Papers.arxiv_2305_02250.IsIncrementVec.sum_le_eastCount`: increment vectors and extreme cases
  $\delta^{\max}, \delta^{\min}$.
- `Papers.arxiv_2305_02250.weightAltitude`, `Papers.arxiv_2305_02250.weightElevation`,
  `Papers.arxiv_2305_02250.weightAltitude_vertex_toLatticePath`,
  `Papers.arxiv_2305_02250.weightAltitude_max`, `Papers.arxiv_2305_02250.weightElevation_east`,
  `Papers.arxiv_2305_02250.weightElevation_north`,
  `Papers.arxiv_2305_02250.weightElevation_max_north`,
  `Papers.arxiv_2305_02250.weightElevation_max_eq_nuAltitude_sub`: $\delta$-altitude,
  $\delta$-elevation, vertex-level agreement along `μ.toLatticePath`, and comparison with
  $\nu$-altitude and $\nu$-elevation at $\delta = \delta^{\max}$.
- `Papers.arxiv_2305_02250.weightEndAlt`, `Papers.arxiv_2305_02250.excursionEndRow`,
  `Papers.arxiv_2305_02250.excursionEndRow_eq_iff`,
  `Papers.arxiv_2305_02250.excursionReturnEastOffset`, `Papers.arxiv_2305_02250.transferStep`,
  `Papers.arxiv_2305_02250.transferStep_inj_indices`, `Papers.arxiv_2305_02250.weightRotate`,
  `Papers.arxiv_2305_02250.weightRotate_inj_row`,
  `Papers.arxiv_2305_02250.nuDyck_lt_weightRotate`,
  `Papers.arxiv_2305_02250.toLatticePath_steps_weightRotate`: row-end $\delta$-altitudes, minimal
  $\delta$-excursion return coordinates, East-step transfer, $\delta$-rotation, and step-list
  $\delta$-excursion swap $A E B C \mapsto A B E C$.
- `Papers.arxiv_2305_02250.WeightRotationStep`, `Papers.arxiv_2305_02250.WeightTamariLE`,
  `Papers.arxiv_2305_02250.WeightTamari`,
  `Papers.arxiv_2305_02250.WeightTamari.instPartialOrder`,
  `Papers.arxiv_2305_02250.WeightTamari.instBoundedOrder`: single $\delta$-rotation steps, their
  reflexive transitive closure, and the finite bounded alt $\nu$-Tamari poset.

## Source correspondence

Corresponds to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`,
, Section 4.1, lines 657–720):
- Increment vectors $\delta \le (\nu_1, \dots, \nu_n)$ (lines 658–659) and extreme choices
  $\delta^{\max}, \delta^{\min}$ (lines 703–708): `Papers.arxiv_2305_02250.IsIncrementVec`,
  `Papers.arxiv_2305_02250.IsIncrementVec.max`, `Papers.arxiv_2305_02250.IsIncrementVec.zero`,
  `Papers.arxiv_2305_02250.IsIncrementVec.mono`.
- $\delta$-altitude $\mathrm{alt}_\delta$, $\delta$-elevation $\mathrm{elev}_\delta$, and
  comparison with $\nu$-altitude and $\nu$-elevation at $\delta^{\max}$ (lines 662–665, 710–713,
  717–719): `Papers.arxiv_2305_02250.weightAltitude`,
  `Papers.arxiv_2305_02250.weightElevation`,
  `Papers.arxiv_2305_02250.weightAltitude_vertex_toLatticePath`,
  `Papers.arxiv_2305_02250.weightAltitude_max`, `Papers.arxiv_2305_02250.weightElevation_east`,
  `Papers.arxiv_2305_02250.weightElevation_max_north`,
  `Papers.arxiv_2305_02250.weightElevation_max_eq_nuAltitude_sub`.
- $\delta$-rotations $\mu \lessdot_\delta \mu'$, strict area progress, and minimal $0$-elevation
  $\delta$-excursion swap (lines 667–670, 694, 714–715): `Papers.arxiv_2305_02250.weightEndAlt`,
  `Papers.arxiv_2305_02250.excursionEndRow`, `Papers.arxiv_2305_02250.excursionEndRow_eq_iff`,
  `Papers.arxiv_2305_02250.excursionReturnEastOffset`, `Papers.arxiv_2305_02250.weightRotate`,
  `Papers.arxiv_2305_02250.nuDyck_lt_weightRotate`,
  `Papers.arxiv_2305_02250.toLatticePath_steps_weightRotate`.
- Alt $\nu$-Tamari poset $\mathrm{Tam}_\nu(\delta)$ (lines 696–699):
  `Papers.arxiv_2305_02250.WeightRotationStep`, `Papers.arxiv_2305_02250.WeightTamariLE`,
  `Papers.arxiv_2305_02250.WeightTamari`,
  `Papers.arxiv_2305_02250.WeightTamari.instPartialOrder`,
  `Papers.arxiv_2305_02250.WeightTamari.instBoundedOrder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Finset

/-! ### Private Helpers -/

section Helpers

private lemma prefixSum_succ_fin {n : ℕ} (v : Fin (n + 1) → ℕ) (k : Fin n) :
    TauCeti.prefixSum (k.1 + 2) v = TauCeti.prefixSum (k.1 + 1) v + v k.succ := by
  rw [TauCeti.prefixSum_succ (show k.1 + 1 < n + 1 by omega)]; rfl

private lemma val_le_prefixSum {n : ℕ} (v : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    v i ≤ TauCeti.prefixSum (i.1 + 1) v := by
  rw [TauCeti.prefixSum_succ i.isLt]; exact Nat.le_add_left _ _

private lemma prefixSum_succ_eq_zero_add_filter {n : ℕ} (v : Fin (n + 1) → ℕ) (y : ℕ) :
    TauCeti.prefixSum (y + 1) v = v 0 + ∑ k : Fin n with k.1 < y, v k.succ := by
  rw [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
    ite_eq_left (Nat.zero_lt_succ y), Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.val_succ, Nat.succ_lt_succ_iff]

private lemma list_getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (hij : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(hij ▸ hi) := by subst hij; rfl

private lemma prefixSum_sub_eq_filter_Ico {n : ℕ} (v : Fin (n + 1) → ℕ) {r s : Fin (n + 1)}
    (hrs : r ≤ s) :
    TauCeti.prefixSum (s.1 + 1) v =
      TauCeti.prefixSum (r.1 + 1) v + ∑ k : Fin n with r.1 ≤ k.1 ∧ k.1 < s.1, v k.succ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hrs)
  induction d generalizing s with
  | zero =>
    have hsr : s = r := Fin.ext (by omega)
    have hempty : (Finset.univ.filter fun k : Fin n ↦ r.1 ≤ k.1 ∧ k.1 < s.1) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hk; have : s.1 = r.1 := congrArg Fin.val hsr; omega
    rw [hempty, Finset.sum_empty, add_zero, hsr]
  | succ d ih =>
    have hlt : r.1 + d < n := by have := s.isLt; omega
    let s₀ : Fin (n + 1) := ⟨r.1 + d, by omega⟩
    let k₀ : Fin n := ⟨r.1 + d, hlt⟩
    have hih := ih (s := s₀) (Fin.le_def.mpr (by simp [s₀])) rfl
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ r.1 ≤ k.1 ∧ k.1 < s.1) =
        insert k₀ (Finset.univ.filter fun k : Fin n ↦ r.1 ≤ k.1 ∧ k.1 < s₀.1) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, s₀, k₀]; omega
    rw [hfilt, Finset.sum_insert (by simp [s₀, k₀])]
    have hps : TauCeti.prefixSum (s.1 + 1) v = TauCeti.prefixSum (s₀.1 + 1) v + v k₀.succ := by
      rw [show s.1 + 1 = k₀.1 + 2 by simp [k₀]; omega, show s₀.1 + 1 = k₀.1 + 1 by simp [s₀, k₀],
        prefixSum_succ_fin]
    rw [hps, hih]; omega

private lemma stepsOfRowList_append (l₁ l₂ : List ℕ) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) :
    stepsOfRowList (l₁ ++ l₂) = stepsOfRowList l₁ ++ true :: stepsOfRowList l₂ := by
  match l₁, l₂ with
  | [], _ => exact (hl₁ rfl).elim
  | _, [] => exact (hl₂ rfl).elim
  | [a], b :: t => rw [List.singleton_append, stepsOfRowList_cons_cons, stepsOfRowList_singleton]
  | a :: b :: t, c :: u =>
    have hih := stepsOfRowList_append (b :: t) (c :: u) (List.cons_ne_nil _ _) hl₂
    calc stepsOfRowList ((a :: b :: t) ++ c :: u)
      _ = List.replicate a false ++ true :: stepsOfRowList ((b :: t) ++ c :: u) :=
          stepsOfRowList_cons_cons a b (t ++ c :: u)
      _ = List.replicate a false ++ true ::
            (stepsOfRowList (b :: t) ++ true :: stepsOfRowList (c :: u)) := by rw [hih]
      _ = (List.replicate a false ++ true :: stepsOfRowList (b :: t)) ++
            true :: stepsOfRowList (c :: u) := by simp only [List.append_assoc, List.cons_append]
      _ = stepsOfRowList (a :: b :: t) ++ true :: stepsOfRowList (c :: u) := by
          rw [stepsOfRowList_cons_cons]

private lemma stepsOfRowList_cons_add (a b : ℕ) (t : List ℕ) :
    stepsOfRowList ((a + b) :: t) = List.replicate a false ++ stepsOfRowList (b :: t) := by
  cases t with
  | nil => rw [stepsOfRowList_singleton, stepsOfRowList_singleton, List.replicate_add]
  | cons c u =>
    rw [stepsOfRowList_cons_cons, stepsOfRowList_cons_cons, List.replicate_add, List.append_assoc]

private lemma stepsOfRowList_append_singleton_add (l : List ℕ) (a b : ℕ) :
    stepsOfRowList (l ++ [a + b]) = stepsOfRowList (l ++ [a]) ++ List.replicate b false := by
  cases l with
  | nil =>
    rw [List.nil_append, List.nil_append, stepsOfRowList_singleton, stepsOfRowList_singleton,
      List.replicate_add]
  | cons x xs =>
    have hne1 : xs ++ [a + b] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hne2 : xs ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    calc stepsOfRowList ((x :: xs) ++ [a + b])
      _ = stepsOfRowList [x] ++ true :: stepsOfRowList (xs ++ [a + b]) :=
          stepsOfRowList_append [x] (xs ++ [a + b]) (List.cons_ne_nil _ _) hne1
      _ = stepsOfRowList [x] ++ true :: (stepsOfRowList (xs ++ [a]) ++ List.replicate b false) := by
          rw [stepsOfRowList_append_singleton_add xs a b]
      _ = (stepsOfRowList [x] ++ true :: stepsOfRowList (xs ++ [a])) ++ List.replicate b false := by
          simp only [List.append_assoc, List.cons_append]
      _ = stepsOfRowList ((x :: xs) ++ [a]) ++ List.replicate b false := by
          rw [← stepsOfRowList_append [x] (xs ++ [a]) (List.cons_ne_nil _ _) hne2]; rfl

private lemma stepsOfRowList_split_mid (l₁ : List ℕ) (d e : ℕ) (l₂ : List ℕ) :
    stepsOfRowList (l₁ ++ [d]) ++ stepsOfRowList (e :: l₂) =
      stepsOfRowList (l₁ ++ (d + e) :: l₂) := by
  cases l₂ with
  | nil => rw [stepsOfRowList_singleton, ← stepsOfRowList_append_singleton_add]
  | cons x xs =>
    have hne : l₁ ++ [d + e] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [stepsOfRowList_cons_cons, ← List.append_assoc, ← stepsOfRowList_append_singleton_add,
      ← stepsOfRowList_append (l₁ ++ [d + e]) (x :: xs) hne (List.cons_ne_nil _ _),
      List.append_assoc, List.singleton_append]

private lemma sum_ofFn_prefix {n m : ℕ} (hm : m ≤ n + 1) (f : Fin (n + 1) → ℕ) :
    (List.ofFn (fun i : Fin m ↦ f ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)).sum =
      TauCeti.prefixSum m f := by
  rw [List.sum_ofFn, TauCeti.prefixSum_eq_sum_castLE hm]; rfl

private lemma vertex_fst_le_prefixSum {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {j : Fin (n + 1)} {x : ℤ} (hx : (x, (j.1 : ℤ)) ∈ μ.toLatticePath.vertices) :
    x ≤ ((TauCeti.prefixSum (j.1 + 1) μ.rowSteps : ℕ) : ℤ) := by
  have hle := vertex_fst_le_card_filter μ.toLatticePath hx
  have hcard : (Finset.univ.filter fun t : Fin (NuPath.eastCount ν) ↦
      μ.toLatticePath.eastHeight t ≤ (j.1 : ℤ)).card =
      TauCeti.prefixSum (j.1 + 1) μ.rowSteps := by
    rw [← card_filter_eastHeight_le]
    congr 2; funext i; rw [card_filter_eastHeight_eq, μ.count_eastHeights_toLatticePath i]
  omega

end Helpers

/-! ### Increment Vectors -/

section IncrementVec

/-- An increment vector `w : Fin n → ℕ` with respect to `ν : Fin (n + 1) → ℕ` satisfies
`w i ≤ ν i.succ` for all `i : Fin n`. -/
def IsIncrementVec {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, w i ≤ ν i.succ

/-- Definitional expansion of `IsIncrementVec`. -/
theorem isIncrementVec_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    IsIncrementVec ν w = ∀ i : Fin n, w i ≤ ν i.succ := rfl

/-- Characterization of `IsIncrementVec ν w`. -/
@[simp, grind =] theorem isIncrementVec_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} :
    IsIncrementVec ν w ↔ ∀ i : Fin n, w i ≤ ν i.succ := Iff.rfl

/-- Decidability of `IsIncrementVec ν w`. -/
instance instDecidableIsIncrementVec {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    Decidable (IsIncrementVec ν w) := Fintype.decidableForallFintype

namespace IsIncrementVec

/-- The maximal increment vector $\delta^{\max}$ (`fun i ↦ ν i.succ`) recovering the $\nu$-Tamari
poset. -/
theorem max {n : ℕ} (ν : Fin (n + 1) → ℕ) : IsIncrementVec ν (fun i ↦ ν i.succ) :=
  fun _ ↦ le_rfl

/-- The minimal increment vector $\delta^{\min}$ (`0 : Fin n → ℕ`) recovering the $\nu$-Dyck
lattice. -/
theorem zero {n : ℕ} (ν : Fin (n + 1) → ℕ) : IsIncrementVec ν 0 :=
  fun _ ↦ Nat.zero_le _

/-- Downward monotonicity of increment vectors under coordinatewise inequality `w₁ ≤ w₂`. -/
theorem mono {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    (h : w₁ ≤ w₂) (hw₂ : IsIncrementVec ν w₂) : IsIncrementVec ν w₁ :=
  fun i ↦ (h i).trans (hw₂ i)

/-- Total sum of any increment vector `w` is at most `NuPath.eastCount ν`. -/
theorem sum_le_eastCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) : ∑ k : Fin n, w k ≤ NuPath.eastCount ν := by
  calc
    ∑ k : Fin n, w k ≤ ∑ k : Fin n, ν k.succ := Finset.sum_le_sum fun k _ ↦ hw k
    _ ≤ ν 0 + ∑ k : Fin n, ν k.succ := Nat.le_add_left _ _
    _ = NuPath.eastCount ν := by rw [← Fin.sum_univ_succ, NuPath.eastCount_def]

end IsIncrementVec

end IncrementVec

/-! ### Weighted Altitudes and Step Elevations -/

section Altitudes

/-- Weighted $\delta$-altitude of a lattice point `(x, y)` for `w : Fin n → ℕ`, equal to `0` at
`(0, 0)`, increasing by `w k` at the `(k + 1)`-th North step, and decreasing by `1` at each East
step. -/
def weightAltitude {n : ℕ} (w : Fin n → ℕ) (x : ℤ) (y : ℕ) : ℤ :=
  (∑ k : Fin n with k.1 < y, (w k : ℤ)) - x

/-- Definitional expansion of `weightAltitude`. -/
theorem weightAltitude_def {n : ℕ} (w : Fin n → ℕ) (x : ℤ) (y : ℕ) :
    weightAltitude w x y = (∑ k : Fin n with k.1 < y, (w k : ℤ)) - x := rfl

/-- The initial lattice point `(0, 0)` has weighted altitude `0`. -/
@[simp, grind =] theorem weightAltitude_zero {n : ℕ} (w : Fin n → ℕ) :
    weightAltitude w 0 0 = 0 := by simp [weightAltitude_def]

/-- Advancing `x` by one East step decreases `weightAltitude` by `1`. -/
theorem weightAltitude_add_one_fst {n : ℕ} (w : Fin n → ℕ) (x : ℤ) (y : ℕ) :
    weightAltitude w (x + 1) y = weightAltitude w x y - 1 := by
  rw [weightAltitude_def, weightAltitude_def]; omega

/-- Advancing `y` by one row adds `w ⟨y, hy⟩` (when `y < n`) to `weightAltitude`. -/
theorem weightAltitude_succ {n : ℕ} (w : Fin n → ℕ) (x : ℤ) (y : ℕ) :
    weightAltitude w x (y + 1) =
      weightAltitude w x y + if h : y < n then (w ⟨y, h⟩ : ℤ) else 0 := by
  rw [weightAltitude_def, weightAltitude_def]
  by_cases hy : y < n
  · rw [dite_eq_left hy]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ k.1 < y + 1) =
        insert ⟨y, hy⟩ (Finset.univ.filter fun k : Fin n ↦ k.1 < y) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]; omega
  · rw [dite_eq_right hy]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ k.1 < y + 1) =
        Finset.univ.filter fun k : Fin n ↦ k.1 < y := by
      ext k; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hfilt, add_zero]

/-- For $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), the $\delta$-altitude of `(x, y)` equals
the $\nu$-altitude `((TauCeti.prefixSum (y + 1) ν : ℕ) : ℤ) - x` shifted by `-(ν 0 : ℤ)`. -/
theorem weightAltitude_max {n : ℕ} (ν : Fin (n + 1) → ℕ) (x : ℤ) (y : ℕ) :
    weightAltitude (fun i ↦ ν i.succ) x y =
      ((TauCeti.prefixSum (y + 1) ν : ℕ) : ℤ) - x - (ν 0 : ℤ) := by
  rw [weightAltitude_def, prefixSum_succ_eq_zero_add_filter]; push_cast; omega

/-- Weighted $\delta$-elevation of a step sequence `s : List Bool` starting at North-step height
`r`: each East step (`false`) contributes `-1`, and a North step (`true`) at height `r`
contributes `w ⟨r, hr⟩` when `r < n`. -/
def weightElevation {n : ℕ} (w : Fin n → ℕ) : ℕ → List Bool → ℤ
  | _, [] => 0
  | r, false :: s => -1 + weightElevation w r s
  | r, true :: s =>
    (if h : r < n then (w ⟨r, h⟩ : ℤ) else 0) + weightElevation w (r + 1) s

/-- Definitional expansion of `weightElevation`. -/
theorem weightElevation_def {n : ℕ} (w : Fin n → ℕ) (r : ℕ) (s : List Bool) :
    weightElevation w r s = match s with
      | [] => 0
      | false :: t => -1 + weightElevation w r t
      | true :: t =>
        (if h : r < n then (w ⟨r, h⟩ : ℤ) else 0) + weightElevation w (r + 1) t := by
  cases s with | nil => rfl | cons b t => cases b <;> rfl

/-- The empty subpath has weighted elevation `0`. -/
@[simp, grind =] theorem weightElevation_nil {n : ℕ} (w : Fin n → ℕ) (r : ℕ) :
    weightElevation w r [] = 0 := rfl

/-- Prepending an East step (`false`) adds `-1` to `weightElevation`. -/
@[simp, grind =] theorem weightElevation_cons_false {n : ℕ} (w : Fin n → ℕ) (r : ℕ)
    (s : List Bool) : weightElevation w r (false :: s) = -1 + weightElevation w r s := rfl

/-- Prepending a North step (`true`) at height `r` adds `w ⟨r, h⟩` (when `r < n`) and increments
the starting height to `r + 1`. -/
@[simp, grind =] theorem weightElevation_cons_true {n : ℕ} (w : Fin n → ℕ) (r : ℕ)
    (s : List Bool) :
    weightElevation w r (true :: s) =
      (if h : r < n then (w ⟨r, h⟩ : ℤ) else 0) + weightElevation w (r + 1) s := rfl

/-- Additivity of `weightElevation` under concatenation of subpaths. -/
@[simp, grind =] theorem weightElevation_append {n : ℕ} (w : Fin n → ℕ) (r : ℕ)
    (s₁ s₂ : List Bool) :
    weightElevation w r (s₁ ++ s₂) =
      weightElevation w r s₁ + weightElevation w (r + s₁.count true) s₂ := by
  induction s₁ generalizing r with
  | nil => simp
  | cons b s₁ ih =>
    cases b
    · simp only [List.cons_append, weightElevation_cons_false,
        List.count_cons_of_ne (by decide : false ≠ true), ih]; omega
    · simp only [List.cons_append, weightElevation_cons_true, List.count_cons_self, ih,
        show r + (s₁.count true + 1) = (r + 1) + s₁.count true by omega]; omega

/-- A single East step has $\delta$-elevation `-1`. -/
theorem weightElevation_east {n : ℕ} (w : Fin n → ℕ) (r : ℕ) :
    weightElevation w r [false] = -1 := by simp

/-- The `k`-th North step (`k : Fin n`, starting at height `k.1`) has $\delta$-elevation
`(w k : ℤ)`. -/
theorem weightElevation_north {n : ℕ} (w : Fin n → ℕ) (k : Fin n) :
    weightElevation w k.1 [true] = (w k : ℤ) := by simp [k.isLt]

/-- At $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), the $\delta$-elevation of the `k`-th North
step equals `(ν k.succ : ℤ)`, matching its $\nu$-elevation. -/
theorem weightElevation_max_north {n : ℕ} (ν : Fin (n + 1) → ℕ) (k : Fin n) :
    weightElevation (fun i ↦ ν i.succ) k.1 [true] = (ν k.succ : ℤ) :=
  weightElevation_north (fun i ↦ ν i.succ) k

/-- Following step sequence `s` from `(x, r)` shifts `weightAltitude w` by
`weightElevation w r s`. -/
theorem weightAltitude_add_endPoint {n : ℕ} (w : Fin n → ℕ) (x : ℤ) (r : ℕ) (s : List Bool) :
    weightAltitude w (x + (s.count false : ℤ)) (r + s.count true) =
      weightAltitude w x r + weightElevation w r s := by
  induction s generalizing x r with
  | nil => simp
  | cons b s ih =>
    cases b
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        weightElevation_cons_false]
      rw [show x + ((s.count false + 1 : ℕ) : ℤ) = (x + 1) + (s.count false : ℤ) by
          push_cast; omega, ih (x + 1) r, weightAltitude_add_one_fst]; omega
    · simp only [List.count_cons_of_ne (by decide : true ≠ false), List.count_cons_self,
        weightElevation_cons_true]
      rw [show r + (s.count true + 1) = (r + 1) + s.count true by omega, ih x (r + 1),
        weightAltitude_succ]; omega

/-- At $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), the $\delta$-elevation of any subpath `s`
from `(x, r)` equals its $\nu$-elevation, i.e. the difference of $\nu$-altitudes between its
ending point and starting point (the `-(ν 0 : ℤ)` shift cancels). -/
theorem weightElevation_max_eq_nuAltitude_sub {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (x : ℤ) (r : ℕ) (s : List Bool) :
    weightElevation (fun i ↦ ν i.succ) r s =
      (((TauCeti.prefixSum (r + s.count true + 1) ν : ℕ) : ℤ) - (x + (s.count false : ℤ))) -
        (((TauCeti.prefixSum (r + 1) ν : ℕ) : ℤ) - x) := by
  have hend := weightAltitude_add_endPoint (fun i ↦ ν i.succ) x r s
  rw [weightAltitude_max, weightAltitude_max] at hend; omega

/-- Along the vertices of `μ.toLatticePath`, `weightAltitude w` equals the `weightElevation w 0`
of the corresponding prefix of `μ.toLatticePath.steps`. -/
theorem weightAltitude_vertex_toLatticePath {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (μ : NuPath ν) (k : ℕ) :
    weightAltitude w (μ.toLatticePath.vertex k).1 (μ.toLatticePath.vertex k).2.toNat =
      weightElevation w 0 (μ.toLatticePath.steps.take k) := by
  have h1 : (μ.toLatticePath.vertex k).1 =
      0 + ((μ.toLatticePath.steps.take k).count false : ℤ) := by
    rw [μ.toLatticePath.vertex_def, CylindricPartition.endPoint_def]
  have h2 : (μ.toLatticePath.vertex k).2.toNat =
      0 + (μ.toLatticePath.steps.take k).count true := by
    rw [μ.toLatticePath.vertex_def, CylindricPartition.endPoint_def]; dsimp only; omega
  rw [h1, h2, weightAltitude_add_endPoint, weightAltitude_zero, zero_add]

/-- Elevation of any subpath between vertices `k₁ ≤ k₂` of `μ.toLatticePath` equals the
difference of `weightAltitude w` at its endpoints. -/
theorem weightAltitude_vertex_sub_toLatticePath {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (μ : NuPath ν) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    weightAltitude w (μ.toLatticePath.vertex k₂).1 (μ.toLatticePath.vertex k₂).2.toNat -
      weightAltitude w (μ.toLatticePath.vertex k₁).1 (μ.toLatticePath.vertex k₁).2.toNat =
      weightElevation w (μ.toLatticePath.vertex k₁).2.toNat
        ((μ.toLatticePath.steps.take k₂).drop k₁) := by
  rw [weightAltitude_vertex_toLatticePath, weightAltitude_vertex_toLatticePath]
  have htake : μ.toLatticePath.steps.take k₂ =
      μ.toLatticePath.steps.take k₁ ++ (μ.toLatticePath.steps.take k₂).drop k₁ := by
    conv_lhs => rw [← List.take_append_drop k₁ (μ.toLatticePath.steps.take k₂)]
    rw [List.take_take, Nat.min_eq_left h12]
  have hr : (μ.toLatticePath.vertex k₁).2.toNat = (μ.toLatticePath.steps.take k₁).count true := by
    rw [μ.toLatticePath.vertex_def, CylindricPartition.endPoint_def]; dsimp only; omega
  conv_lhs => rw [htake, weightElevation_append]
  rw [zero_add, hr]; omega

end Altitudes

/-! ### Excursion Return and Weighted Rotation -/

section ExcursionRotation

/-- Weighted $\delta$-altitude of `μ` at the right endpoint of row `s : Fin (n + 1)` (immediately
before the `(s + 1)`-th North step, or at the path endpoint when `s = Fin.last n`). -/
def weightEndAlt {n : ℕ} (w : Fin n → ℕ) {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (s : Fin (n + 1)) : ℤ :=
  weightAltitude w ((TauCeti.prefixSum (s.1 + 1) μ.rowSteps : ℕ) : ℤ) s.1

/-- Definitional expansion of `weightEndAlt`. -/
theorem weightEndAlt_def {n : ℕ} (w : Fin n → ℕ) {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (s : Fin (n + 1)) :
    weightEndAlt w μ s =
      weightAltitude w ((TauCeti.prefixSum (s.1 + 1) μ.rowSteps : ℕ) : ℤ) s.1 := rfl

/-- Difference of `weightEndAlt` between rows `r ≤ s` decomposes into step-by-step differences
`w k - μ.rowSteps k.succ`. -/
theorem weightEndAlt_sub_eq {n : ℕ} (w : Fin n → ℕ) {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    {r s : Fin (n + 1)} (hrs : r ≤ s) :
    weightEndAlt w μ s - weightEndAlt w μ r =
      ∑ k : Fin n with r.1 ≤ k.1 ∧ k.1 < s.1, ((w k : ℤ) - (μ.rowSteps k.succ : ℤ)) := by
  rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def]
  have hps := prefixSum_sub_eq_filter_Ico μ.rowSteps hrs
  have hsplit : (Finset.univ.filter fun k : Fin n ↦ k.1 < s.1) =
      (Finset.univ.filter fun k : Fin n ↦ k.1 < r.1) ∪
        (Finset.univ.filter fun k : Fin n ↦ r.1 ≤ k.1 ∧ k.1 < s.1) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_union]; have := Fin.le_def.mp hrs; omega
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ k.1 < r.1)
      (Finset.univ.filter fun k : Fin n ↦ r.1 ≤ k.1 ∧ k.1 < s.1) :=
    Finset.disjoint_left.mpr fun k ha hb ↦ by
      simp only [mem_filter, mem_univ, true_and] at ha hb; omega
  have hpsZ : ((TauCeti.prefixSum (s.1 + 1) μ.rowSteps : ℕ) : ℤ) =
      ((TauCeti.prefixSum (r.1 + 1) μ.rowSteps : ℕ) : ℤ) +
        ∑ k : Fin n with r.1 ≤ k.1 ∧ k.1 < s.1, (μ.rowSteps k.succ : ℤ) := by
    rw [hps, Nat.cast_add, Nat.cast_sum]
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_sub_distrib]
  omega

/-- If `w` is an increment vector for `ν`, then `weightEndAlt w μ (Fin.last n)` never exceeds
`weightEndAlt w μ r.castSucc` for any `r : Fin n`. -/
theorem weightEndAlt_last_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    weightEndAlt w μ (Fin.last n) ≤ weightEndAlt w μ r.castSucc := by
  have hr_le : r.castSucc ≤ Fin.last n := Fin.le_last _
  have hsub := weightEndAlt_sub_eq w μ hr_le
  have hdiff_mu : TauCeti.prefixSum (n + 1) μ.rowSteps =
      TauCeti.prefixSum (r.1 + 1) μ.rowSteps +
        ∑ k : Fin n with r.1 ≤ k.1 ∧ k.1 < n, μ.rowSteps k.succ := by
    simpa [Fin.val_last, Fin.val_castSucc] using prefixSum_sub_eq_filter_Ico μ.rowSteps hr_le
  have hdiff_nu : TauCeti.prefixSum (n + 1) ν =
      TauCeti.prefixSum (r.1 + 1) ν +
        ∑ k : Fin n with r.1 ≤ k.1 ∧ k.1 < n, ν k.succ := by
    simpa [Fin.val_last, Fin.val_castSucc] using prefixSum_sub_eq_filter_Ico ν hr_le
  have hw_le : ∑ k : Fin n with r.1 ≤ k.1 ∧ k.1 < n, w k ≤
      ∑ k : Fin n with r.1 ≤ k.1 ∧ k.1 < n, ν k.succ :=
    Finset.sum_le_sum fun k _ ↦ hw k
  have hps_mu : TauCeti.prefixSum (n + 1) μ.rowSteps = TauCeti.prefixSum (n + 1) ν := by
    rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl, μ.sum_eq]
  have hle_mu := μ.prefixSum_le r.castSucc
  rw [Fin.val_castSucc] at hle_mu
  rw [Fin.val_last, Fin.val_castSucc, Finset.sum_sub_distrib, ← Nat.cast_sum,
    ← Nat.cast_sum] at hsub
  omega

/-- The first row `s > r` at which `weightEndAlt w μ s` returns at or below
`weightEndAlt w μ r.castSucc`. -/
def excursionEndRow {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ) (hw : IsIncrementVec ν w)
    (μ : NuPath ν) (r : Fin n) : Fin (n + 1) :=
  (Finset.univ.filter fun s : Fin (n + 1) ↦
    r.1 < s.1 ∧ weightEndAlt w μ s ≤ weightEndAlt w μ r.castSucc).min'
    ⟨Fin.last n, by
      simp only [mem_filter, mem_univ, true_and, Fin.val_last]
      exact ⟨r.isLt, weightEndAlt_last_le w hw μ r⟩⟩

private lemma excursionEndRow_mem_filter {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    excursionEndRow w hw μ r ∈ Finset.univ.filter fun s : Fin (n + 1) ↦
      r.1 < s.1 ∧ weightEndAlt w μ s ≤ weightEndAlt w μ r.castSucc :=
  Finset.min'_mem _ _

/-- `excursionEndRow` lies strictly above `r`. -/
theorem lt_excursionEndRow {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    r.1 < (excursionEndRow w hw μ r).1 :=
  (mem_filter.mp (excursionEndRow_mem_filter w hw μ r)).2.1

/-- At `excursionEndRow`, `weightEndAlt` drops to or below its value at `r.castSucc`. -/
theorem weightEndAlt_excursionEndRow_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    weightEndAlt w μ (excursionEndRow w hw μ r) ≤ weightEndAlt w μ r.castSucc :=
  (mem_filter.mp (excursionEndRow_mem_filter w hw μ r)).2.2

/-- Any candidate row `s > r` with `weightEndAlt w μ s ≤ weightEndAlt w μ r.castSucc` is at
least `excursionEndRow w hw μ r`. -/
theorem excursionEndRow_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) {s : Fin (n + 1)}
    (hrs : r.1 < s.1) (hs : weightEndAlt w μ s ≤ weightEndAlt w μ r.castSucc) :
    excursionEndRow w hw μ r ≤ s :=
  Finset.min'_le _ s (mem_filter.mpr ⟨mem_univ _, hrs, hs⟩)

/-- Every intermediate row `s` with `r.1 < s.1` and `s < excursionEndRow` has strictly higher
`weightEndAlt` than `r.castSucc`. -/
theorem lt_weightEndAlt_of_lt_excursionEndRow {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) {s : Fin (n + 1)}
    (hrs : r.1 < s.1) (hs : s < excursionEndRow w hw μ r) :
    weightEndAlt w μ r.castSucc < weightEndAlt w μ s := by
  by_contra hle
  push Not at hle
  exact absurd (excursionEndRow_le w hw μ r hrs hle) (not_le_of_gt hs)

/-- Characterization of the minimal return row `excursionEndRow w hw μ r = s`. -/
theorem excursionEndRow_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) {s : Fin (n + 1)} :
    excursionEndRow w hw μ r = s ↔
      r.1 < s.1 ∧ weightEndAlt w μ s ≤ weightEndAlt w μ r.castSucc ∧
        ∀ t : Fin (n + 1), r.1 < t.1 → t < s →
          weightEndAlt w μ r.castSucc < weightEndAlt w μ t := by
  constructor
  · rintro rfl
    exact ⟨lt_excursionEndRow w hw μ r, weightEndAlt_excursionEndRow_le w hw μ r,
      fun t hrt hts ↦ lt_weightEndAlt_of_lt_excursionEndRow w hw μ r hrt hts⟩
  · rintro ⟨hrs, hs, hmin⟩
    apply le_antisymm (excursionEndRow_le w hw μ r hrs hs)
    by_contra hlt
    push Not at hlt
    exact absurd (weightEndAlt_excursionEndRow_le w hw μ r)
      (not_le_of_gt (hmin _ (lt_excursionEndRow w hw μ r) hlt))

/-- Number of East steps taken inside row `excursionEndRow w hw μ r` before `weightAltitude w`
returns to `weightEndAlt w μ r.castSucc` (the underlying integer difference is always
nonnegative). -/
def excursionReturnEastOffset {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) : ℕ :=
  (weightAltitude w ((TauCeti.prefixSum (excursionEndRow w hw μ r).1 μ.rowSteps : ℕ) : ℤ)
      (excursionEndRow w hw μ r).1 - weightEndAlt w μ r.castSucc).toNat

private lemma excursionReturnEastOffset_bounds_int {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    let s := excursionEndRow w hw μ r
    let a := weightAltitude w ((TauCeti.prefixSum s.1 μ.rowSteps : ℕ) : ℤ) s.1 -
      weightEndAlt w μ r.castSucc
    0 ≤ a ∧ a ≤ (μ.rowSteps s : ℤ) := by
  intro s a
  have hrs := lt_excursionEndRow w hw μ r
  let p : Fin n := ⟨s.1 - 1, by have := s.isLt; omega⟩
  have hp_eq : p.1 + 1 = s.1 := by dsimp [p]; omega
  have ha_eq : weightAltitude w ((TauCeti.prefixSum s.1 μ.rowSteps : ℕ) : ℤ) s.1 =
      weightEndAlt w μ p.castSucc + (w p : ℤ) := by
    rw [← hp_eq, weightAltitude_succ, dite_eq_left p.isLt, weightEndAlt_def, Fin.val_castSucc]
  have hge : weightEndAlt w μ r.castSucc ≤ weightEndAlt w μ p.castSucc := by
    by_cases hpr : r.1 = p.1
    · rw [show p.castSucc = r.castSucc from Fin.ext (by simp [hpr])]
    · exact le_of_lt (lt_weightEndAlt_of_lt_excursionEndRow w hw μ r
        (by rw [Fin.val_castSucc]; omega) (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)))
  have hend : weightEndAlt w μ s =
      weightAltitude w ((TauCeti.prefixSum s.1 μ.rowSteps : ℕ) : ℤ) s.1 -
        (μ.rowSteps s : ℤ) := by
    rw [weightEndAlt_def, weightAltitude_def, weightAltitude_def,
      TauCeti.prefixSum_succ s.isLt μ.rowSteps]
    simp only [Fin.eta]
    push_cast; omega
  have hle_end := weightEndAlt_excursionEndRow_le w hw μ r
  change weightEndAlt w μ s ≤ weightEndAlt w μ r.castSucc at hle_end
  change 0 ≤ weightAltitude w ((TauCeti.prefixSum s.1 μ.rowSteps : ℕ) : ℤ) s.1 -
      weightEndAlt w μ r.castSucc ∧
    weightAltitude w ((TauCeti.prefixSum s.1 μ.rowSteps : ℕ) : ℤ) s.1 -
      weightEndAlt w μ r.castSucc ≤ (μ.rowSteps s : ℤ)
  omega

/-- `excursionReturnEastOffset` does not exceed the number of East steps `μ.rowSteps s` in row
`s = excursionEndRow w hw μ r`. -/
theorem excursionReturnEastOffset_le {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    excursionReturnEastOffset w hw μ r ≤ μ.rowSteps (excursionEndRow w hw μ r) := by
  have hb := excursionReturnEastOffset_bounds_int w hw μ r
  rw [excursionReturnEastOffset]
  omega

/-- At offset `excursionReturnEastOffset w hw μ r` inside row `excursionEndRow w hw μ r`,
`weightAltitude w` equals `weightEndAlt w μ r.castSucc`. -/
theorem weightAltitude_excursionReturn_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    weightAltitude w
        ((TauCeti.prefixSum (excursionEndRow w hw μ r).1 μ.rowSteps : ℕ) +
          (excursionReturnEastOffset w hw μ r : ℤ))
        (excursionEndRow w hw μ r).1 =
      weightEndAlt w μ r.castSucc := by
  have hb := excursionReturnEastOffset_bounds_int w hw μ r
  dsimp only [excursionReturnEastOffset] at hb ⊢
  simp only [weightAltitude_def] at hb ⊢
  omega

private lemma prefixSum_transferStepFn {n : ℕ} (v : Fin (n + 1) → ℕ) (r : Fin n)
    (s : Fin (n + 1)) (hrs : r.1 < s.1) (hk : 1 ≤ v r.castSucc) (t : ℕ) :
    TauCeti.prefixSum t (fun i ↦ if i = r.castSucc then v r.castSucc - 1
        else if i = s then v s + 1 else v i) =
      if r.1 + 1 ≤ t ∧ t ≤ s.1 then TauCeti.prefixSum t v - 1 else TauCeti.prefixSum t v := by
  have hr_ne_s : r.castSucc ≠ s := Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; omega)
  have hpos : 1 ≤ TauCeti.prefixSum (r.1 + 1) v := hk.trans (val_le_prefixSum v r.castSucc)
  have hfn : ∀ i : Fin (n + 1),
      ((if i = r.castSucc then v r.castSucc - 1 else if i = s then v s + 1 else v i : ℕ) : ℤ) =
        (v i : ℤ) + (if i = s then (1 : ℤ) else 0) -
          (if i = r.castSucc then (1 : ℤ) else 0) := by
    intro i
    by_cases h1 : i = r.castSucc
    · subst h1; simp only [↓reduceIte, hr_ne_s]; omega
    · by_cases h2 : i = s
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, h2, ite_false]; omega
  set filt : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < t
  have hz : ((TauCeti.prefixSum t (fun i ↦ if i = r.castSucc then v r.castSucc - 1
        else if i = s then v s + 1 else v i) : ℕ) : ℤ) =
      ((TauCeti.prefixSum t v : ℕ) : ℤ) + (if s ∈ filt then (1 : ℤ) else 0) -
        (if r.castSucc ∈ filt then (1 : ℤ) else 0) := by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, Nat.cast_sum, Nat.cast_sum]
    simp only [hfn, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rfl
  have hs_mem : s ∈ filt ↔ s.1 < t := by simp [filt]
  have hr_mem : r.castSucc ∈ filt ↔ r.1 < t := by simp [filt]
  by_cases hmid : r.1 + 1 ≤ t ∧ t ≤ s.1
  · have hnot : s ∉ filt := fun h ↦ by have := hs_mem.mp h; omega
    have hin : r.castSucc ∈ filt := hr_mem.mpr (by omega)
    rw [ite_eq_right hnot, ite_eq_left hin] at hz
    have hps_le : TauCeti.prefixSum (r.1 + 1) v ≤ TauCeti.prefixSum t v :=
      TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hmid.1
    rw [ite_eq_left hmid]; omega
  · rw [ite_eq_right hmid]
    by_cases hlt : t ≤ r.1
    · rw [ite_eq_right (fun h ↦ by have := hs_mem.mp h; omega),
        ite_eq_right (fun h ↦ by have := hr_mem.mp h; omega)] at hz; omega
    · rw [ite_eq_left (hs_mem.mpr (by omega)), ite_eq_left (hr_mem.mpr (by omega))] at hz; omega

/-- Transfer a single East step from row `r.castSucc` (with `hk : 1 ≤ μ.rowSteps r.castSucc`)
to a strictly higher row `s` (`hrs : r.1 < s.1`), producing a new `NuPath ν`. -/
def transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n) (s : Fin (n + 1))
    (hrs : r.1 < s.1) (hk : 1 ≤ μ.rowSteps r.castSucc) : NuPath ν where
  rowSteps i :=
    if i = r.castSucc then μ.rowSteps r.castSucc - 1
    else if i = s then μ.rowSteps s + 1
    else μ.rowSteps i
  prefixSum_le j := by
    rw [prefixSum_transferStepFn μ.rowSteps r s hrs hk (j.1 + 1)]
    split_ifs <;> [exact (Nat.sub_le _ _).trans (μ.prefixSum_le j); exact μ.prefixSum_le j]
  sum_eq := by
    have h1 := prefixSum_transferStepFn μ.rowSteps r s hrs hk (n + 1)
    have hs_lt : s.1 < n + 1 := s.isLt
    rw [ite_eq_right (by omega), TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl]
      at h1
    rw [h1, μ.sum_eq]

/-- Row step counts of `transferStep μ r s hrs hk`. -/
@[simp, grind =] theorem rowSteps_transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) (s : Fin (n + 1)) (hrs : r.1 < s.1) (hk : 1 ≤ μ.rowSteps r.castSucc)
    (i : Fin (n + 1)) :
    (transferStep μ r s hrs hk).rowSteps i =
      if i = r.castSucc then μ.rowSteps r.castSucc - 1
      else if i = s then μ.rowSteps s + 1
      else μ.rowSteps i := rfl

/-- Prefix sums of `transferStep μ r s hrs hk` drop by `1` for `r.1 + 1 ≤ t ≤ s.1` and agree
with `μ` elsewhere. -/
theorem prefixSum_transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (s : Fin (n + 1)) (hrs : r.1 < s.1) (hk : 1 ≤ μ.rowSteps r.castSucc) (t : ℕ) :
    TauCeti.prefixSum t (transferStep μ r s hrs hk).rowSteps =
      if r.1 + 1 ≤ t ∧ t ≤ s.1 then TauCeti.prefixSum t μ.rowSteps - 1
      else TauCeti.prefixSum t μ.rowSteps :=
  prefixSum_transferStepFn μ.rowSteps r s hrs hk t

/-- Every East-step transfer strictly increases the position in the $\nu$-Dyck lattice
`NuDyck ν`. -/
theorem nuDyck_lt_transferStep {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (r : Fin n)
    (s : Fin (n + 1)) (hrs : r.1 < s.1) (hk : 1 ≤ μ.rowSteps r.castSucc) :
    (⟨μ⟩ : NuDyck ν) < ⟨transferStep μ r s hrs hk⟩ := by
  refine lt_of_le_of_ne (NuDyck.le_iff.mpr fun j ↦ ?_) (fun heq ↦ ?_)
  · rw [prefixSum_transferStep]; split_ifs <;> [exact Nat.sub_le _ _; exact le_rfl]
  · have hps := congrArg (fun x : NuDyck ν ↦ TauCeti.prefixSum (r.1 + 1) x.path.rowSteps) heq
    dsimp only at hps; rw [prefixSum_transferStep, ite_eq_left ⟨le_rfl, hrs⟩] at hps
    have hpos : 1 ≤ TauCeti.prefixSum (r.1 + 1) μ.rowSteps :=
      hk.trans (val_le_prefixSum μ.rowSteps r.castSucc)
    omega

/-- Weighted $\delta$-rotation of `μ` at the valley `r` (`hk : 1 ≤ μ.rowSteps r.castSucc`),
transferring one East step from row `r.castSucc` to `excursionEndRow w hw μ r`. -/
def weightRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ) (hw : IsIncrementVec ν w)
    (μ : NuPath ν) (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc) : NuPath ν :=
  transferStep μ r (excursionEndRow w hw μ r) (lt_excursionEndRow w hw μ r) hk

/-- Definitional expansion of `weightRotate`. -/
theorem weightRotate_def {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc) :
    weightRotate w hw μ r hk =
      transferStep μ r (excursionEndRow w hw μ r) (lt_excursionEndRow w hw μ r) hk := rfl

/-- Row step counts of `weightRotate w hw μ r hk`. -/
@[simp, grind =] theorem rowSteps_weightRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc)
    (i : Fin (n + 1)) :
    (weightRotate w hw μ r hk).rowSteps i =
      if i = r.castSucc then μ.rowSteps r.castSucc - 1
      else if i = excursionEndRow w hw μ r then μ.rowSteps (excursionEndRow w hw μ r) + 1
      else μ.rowSteps i := rfl

/-- Prefix sums of `weightRotate w hw μ r hk`. -/
theorem prefixSum_weightRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc)
    (t : ℕ) :
    TauCeti.prefixSum t (weightRotate w hw μ r hk).rowSteps =
      if r.1 + 1 ≤ t ∧ t ≤ (excursionEndRow w hw μ r).1 then
        TauCeti.prefixSum t μ.rowSteps - 1
      else TauCeti.prefixSum t μ.rowSteps :=
  prefixSum_transferStep μ r (excursionEndRow w hw μ r) (lt_excursionEndRow w hw μ r) hk t

/-- Every $\delta$-rotation strictly increases the position in `NuDyck ν`. -/
theorem nuDyck_lt_weightRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc) :
    (⟨μ⟩ : NuDyck ν) < ⟨weightRotate w hw μ r hk⟩ :=
  nuDyck_lt_transferStep μ r (excursionEndRow w hw μ r) (lt_excursionEndRow w hw μ r) hk

private lemma stepsOfRowList_transfer_split {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (r : Fin n) (s : Fin (n + 1)) (hrs : r.1 < s.1) (hk : 1 ≤ μ.rowSteps r.castSucc)
    {d : ℕ} (hd_le : d ≤ μ.rowSteps s) :
    ∃ (A B C : List Bool),
      μ.toLatticePath.steps = A ++ [false] ++ B ++ C ∧
      (transferStep μ r s hrs hk).toLatticePath.steps = A ++ B ++ [false] ++ C ∧
      (A ++ [false]).count false = TauCeti.prefixSum (r.1 + 1) μ.rowSteps ∧
      (A ++ [false]).count true = r.1 ∧
      (A ++ [false] ++ B).count false = TauCeti.prefixSum s.1 μ.rowSteps + d ∧
      (A ++ [false] ++ B).count true = s.1 ∧
      B.head? = some true := by
  let lA0 : List ℕ := List.ofFn (fun i : Fin r.1 ↦ μ.rowSteps ⟨i.1, by omega⟩)
  let lA : List ℕ := lA0 ++ [μ.rowSteps r.castSucc - 1]
  let lB0 : List ℕ :=
    List.ofFn (fun i : Fin (s.1 - r.1 - 1) ↦ μ.rowSteps ⟨i.1 + r.1 + 1, by omega⟩)
  let lB : List ℕ := lB0 ++ [d]
  let lC1 : List ℕ := List.ofFn (fun i : Fin (n - s.1) ↦ μ.rowSteps ⟨s.1 + 1 + i.1, by omega⟩)
  let lC : List ℕ := (μ.rowSteps s - d) :: lC1
  let A : List Bool := stepsOfRowList lA
  let B : List Bool := true :: stepsOfRowList lB
  let C : List Bool := stepsOfRowList lC
  have hlA_eq_pref : lA0 ++ [μ.rowSteps r.castSucc] =
      List.ofFn (fun i : Fin (r.1 + 1) ↦ μ.rowSteps ⟨i.1, by omega⟩) := by
    refine List.ext_getElem (by simp [lA0]) fun i hi _ ↦ ?_
    have hi_lt : i < r.1 + 1 := by
      simp only [lA0, List.length_append, List.length_ofFn, List.length_singleton] at hi; exact hi
    dsimp only [lA0]; rw [List.getElem_ofFn]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with hir | hir
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hir), List.getElem_ofFn]
    · subst hir
      rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact le_rfl),
        List.getElem_singleton]; congr 1
  have hlBC_eq : lB0 ++ μ.rowSteps s :: lC1 =
      List.ofFn (fun i : Fin (n - r.1) ↦ μ.rowSteps ⟨r.1 + 1 + i.1, by omega⟩) := by
    refine List.ext_getElem (by simp [lB0, lC1]; omega) fun i hi _ ↦ ?_
    simp only [lB0, lC1, List.getElem_append, List.length_ofFn, List.getElem_cons]
    split_ifs <;> simp only [List.getElem_ofFn] <;> congr 1 <;> exact Fin.ext (by dsimp; omega)
  have hofFn_mu : List.ofFn μ.rowSteps = (lA0 ++ [μ.rowSteps r.castSucc]) ++
      (lB0 ++ μ.rowSteps s :: lC1) := by
    rw [hlA_eq_pref, hlBC_eq]
    refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn]; omega)
      fun i hi _ ↦ ?_
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn]
    split_ifs <;> [rfl; (congr 1; exact Fin.ext (by dsimp; omega))]
  have hofFn_rot : List.ofFn (transferStep μ r s hrs hk).rowSteps =
      lA ++ (lB0 ++ (μ.rowSteps s + 1) :: lC1) := by
    have hlA_len : lA.length = r.1 + 1 := by simp [lA, lA0]
    have hlB0_len : lB0.length = s.1 - r.1 - 1 := by simp [lB0]
    have hlen : (lA ++ (lB0 ++ (μ.rowSteps s + 1) :: lC1)).length = n + 1 := by
      simp [hlA_len, hlB0_len, lC1]; omega
    refine List.ext_getElem (by simpa using hlen.symm) fun i hi _ ↦ ?_
    rw [List.getElem_ofFn, rowSteps_transferStep]
    rcases lt_trichotomy i r.1 with hir | hir | hir
    · rw [List.getElem_append_left (by rw [hlA_len]; omega)]; dsimp only [lA]
      rw [List.getElem_append_left (by simp only [lA0, List.length_ofFn]; exact hir),
        List.getElem_ofFn,
        ite_eq_right (Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; exact hir.ne)),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]
    · rw [List.getElem_append_left (by rw [hlA_len]; omega)]; dsimp only [lA]
      rw [List.getElem_append_right (by simp only [lA0, List.length_ofFn]; exact hir.symm.le),
        List.getElem_singleton, ite_eq_left (Fin.ext (by rw [Fin.val_castSucc]; exact hir))]
    · rw [List.getElem_append_right (by rw [hlA_len]; omega)]
      rcases lt_trichotomy i s.1 with his | his | his
      · rw [list_getElem_congr_idx (show i - lA.length = i - (r.1 + 1) by rw [hlA_len]),
          List.getElem_append_left (by rw [hlB0_len]; omega)]; dsimp only [lB0]
        rw [List.getElem_ofFn,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; rw [Fin.val_castSucc]; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; omega))]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [list_getElem_congr_idx (show i - lA.length = i - (r.1 + 1) by rw [hlA_len]),
          List.getElem_append_right (by rw [hlB0_len]; omega),
          list_getElem_congr_idx (show i - (r.1 + 1) - lB0.length = 0 by rw [hlB0_len]; omega),
          List.getElem_cons_zero,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; rw [Fin.val_castSucc]; omega)),
          ite_eq_left (Fin.ext his)]
      · rw [list_getElem_congr_idx (show i - lA.length = i - (r.1 + 1) by rw [hlA_len]),
          List.getElem_append_right (by rw [hlB0_len]; omega),
          list_getElem_congr_idx
            (show i - (r.1 + 1) - lB0.length = (i - s.1 - 1) + 1 by rw [hlB0_len]; omega),
          List.getElem_cons_succ]; dsimp only [lC1]
        rw [List.getElem_ofFn,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; rw [Fin.val_castSucc]; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp only; omega))]
        congr 1; exact Fin.ext (by dsimp; omega)
  have hA_false : A ++ [false] = stepsOfRowList (lA0 ++ [μ.rowSteps r.castSucc]) := by
    rw [show [false] = List.replicate 1 false from rfl]; dsimp only [A, lA]
    rw [← stepsOfRowList_append_singleton_add lA0 (μ.rowSteps r.castSucc - 1) 1,
      show μ.rowSteps r.castSucc - 1 + 1 = μ.rowSteps r.castSucc by omega]
  have hBC_mu : stepsOfRowList lB ++ C = stepsOfRowList (lB0 ++ μ.rowSteps s :: lC1) := by
    dsimp only [C, lB, lC]
    rw [stepsOfRowList_split_mid, show d + (μ.rowSteps s - d) = μ.rowSteps s by omega]
  have hBC_rot : stepsOfRowList lB ++ ([false] ++ C) =
      stepsOfRowList (lB0 ++ (μ.rowSteps s + 1) :: lC1) := by
    have h1 : [false] ++ C = stepsOfRowList ((1 + (μ.rowSteps s - d)) :: lC1) := by
      change List.replicate 1 false ++ stepsOfRowList ((μ.rowSteps s - d) :: lC1) = _
      rw [← stepsOfRowList_cons_add 1 (μ.rowSteps s - d) lC1]
    rw [h1]; dsimp only [lB]
    rw [stepsOfRowList_split_mid, show d + (1 + (μ.rowSteps s - d)) = μ.rowSteps s + 1 by omega]
  have hsteps_mu : μ.toLatticePath.steps = A ++ [false] ++ B ++ C := by
    rw [NuPath.toLatticePath_steps, hofFn_mu, stepsOfRowList_append _ _
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), ← hA_false, ← hBC_mu]
    simp only [B, List.append_assoc, List.cons_append]
  have hsteps_rot : (transferStep μ r s hrs hk).toLatticePath.steps = A ++ B ++ [false] ++ C := by
    rw [NuPath.toLatticePath_steps, hofFn_rot, stepsOfRowList_append _ _
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), ← hBC_rot]
    dsimp only [A, B, lA]; simp only [List.append_assoc, List.cons_append]
  have hA_cf : (A ++ [false]).count false = TauCeti.prefixSum (r.1 + 1) μ.rowSteps := by
    rw [hA_false, count_false_stepsOfRowList, hlA_eq_pref, sum_ofFn_prefix (by omega)]
  have hA_ct : (A ++ [false]).count true = r.1 := by
    rw [hA_false, count_true_stepsOfRowList _
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      hlA_eq_pref, List.length_ofFn, Nat.add_sub_cancel]
  have hB_cf : (A ++ [false] ++ B).count false = TauCeti.prefixSum s.1 μ.rowSteps + d := by
    rw [List.count_append, hA_cf]
    have hBf : B.count false = lB.sum := by
      dsimp only [B]; rw [List.count_cons_of_ne (by decide), count_false_stepsOfRowList]
    have hlB0_sum : lB0.sum =
        TauCeti.prefixSum s.1 μ.rowSteps - TauCeti.prefixSum (r.1 + 1) μ.rowSteps := by
      have hps_eq : TauCeti.prefixSum s.1 μ.rowSteps =
          TauCeti.prefixSum (r.1 + 1) μ.rowSteps + lB0.sum := by
        rw [← sum_ofFn_prefix (by omega : s.1 ≤ n + 1)]
        have hsplit : List.ofFn (fun i : Fin s.1 ↦ μ.rowSteps ⟨i.1, by omega⟩) =
            List.ofFn (fun i : Fin (r.1 + 1) ↦ μ.rowSteps ⟨i.1, by omega⟩) ++ lB0 := by
          refine List.ext_getElem (by simp [lB0]; omega) fun i hi _ ↦ ?_
          simp only [lB0, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
          split_ifs <;> [rfl; (congr 1; exact Fin.ext (by dsimp; omega))]
        rw [hsplit, List.sum_append, sum_ofFn_prefix (by omega)]
      omega
    have hps_mono : TauCeti.prefixSum (r.1 + 1) μ.rowSteps ≤ TauCeti.prefixSum s.1 μ.rowSteps :=
      TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hrs
    rw [hBf]; dsimp only [lB]; rw [List.sum_append, List.sum_singleton, hlB0_sum]; omega
  have hB_ct : (A ++ [false] ++ B).count true = s.1 := by
    rw [List.count_append, hA_ct]
    have hBt : B.count true = s.1 - r.1 := by
      dsimp only [B]
      rw [List.count_cons_self, count_true_stepsOfRowList lB
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
      simp only [lB, lB0, List.length_append, List.length_ofFn, List.length_singleton]; omega
    omega
  exact ⟨A, B, C, hsteps_mu, hsteps_rot, hA_cf, hA_ct, hB_cf, hB_ct, rfl⟩

/-- Step-level $\delta$-excursion swap decomposition of `μ.toLatticePath.steps` and
`(weightRotate w hw μ r hk).toLatticePath.steps`: `μ` factors as `A ++ [false] ++ B ++ C` and
`weightRotate` as `A ++ B ++ [false] ++ C`, where `B` is the shortest nonempty subpath starting
with the North step at height `r.1` whose $\delta$-elevation `weightElevation w r.1 B` vanishes. -/
theorem toLatticePath_steps_weightRotate {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc) :
    let s := excursionEndRow w hw μ r
    let d := excursionReturnEastOffset w hw μ r
    ∃ (A B C : List Bool),
      μ.toLatticePath.steps = A ++ [false] ++ B ++ C ∧
      (weightRotate w hw μ r hk).toLatticePath.steps = A ++ B ++ [false] ++ C ∧
      (A ++ [false]).count false = TauCeti.prefixSum (r.1 + 1) μ.rowSteps ∧
      (A ++ [false]).count true = r.1 ∧
      (A ++ [false] ++ B).count false = TauCeti.prefixSum s.1 μ.rowSteps + d ∧
      (A ++ [false] ++ B).count true = s.1 ∧
      B.head? = some true ∧
      weightElevation w r.1 B = 0 ∧
      (∀ m : ℕ, 0 < m → m < B.length → 0 < weightElevation w r.1 (B.take m)) := by
  intro s d
  obtain ⟨A, B, C, hsteps_mu, hsteps_rot, hA_cf, hA_ct, hB_cf, hB_ct, hB_head⟩ :=
    stepsOfRowList_transfer_split μ r s (lt_excursionEndRow w hw μ r) hk
      (excursionReturnEastOffset_le w hw μ r)
  let kp := (A ++ [false]).length
  let kq := (A ++ [false] ++ B).length
  have htake_kp : μ.toLatticePath.steps.take kp = A ++ [false] := by
    rw [hsteps_mu, List.append_assoc (A ++ [false]) B C]; exact List.take_left
  have htake_kq : μ.toLatticePath.steps.take kq = A ++ [false] ++ B := by
    rw [hsteps_mu]; exact List.take_left
  have hkp_vert : μ.toLatticePath.vertex kp =
      (((TauCeti.prefixSum (r.1 + 1) μ.rowSteps : ℕ) : ℤ), (r.1 : ℤ)) := by
    rw [μ.toLatticePath.vertex_def, htake_kp, CylindricPartition.endPoint_def, hA_cf, hA_ct]
    ext <;> dsimp only <;> omega
  have hkq_vert : μ.toLatticePath.vertex kq =
      (((TauCeti.prefixSum s.1 μ.rowSteps + d : ℕ) : ℤ), (s.1 : ℤ)) := by
    rw [μ.toLatticePath.vertex_def, htake_kq, CylindricPartition.endPoint_def, hB_cf, hB_ct]
    ext <;> dsimp only <;> omega
  have helev_B : weightElevation w r.1 B = 0 := by
    have hsub := weightAltitude_vertex_sub_toLatticePath w μ (show kp ≤ kq by simp [kp, kq])
    rw [show (μ.toLatticePath.steps.take kq).drop kp = B from htake_kq ▸ List.drop_left,
      hkp_vert, hkq_vert] at hsub
    dsimp only at hsub
    rw [show ((r.1 : ℤ)).toNat = r.1 by omega, show ((s.1 : ℤ)).toNat = s.1 by omega] at hsub
    have hret := weightAltitude_excursionReturn_eq w hw μ r
    change weightAltitude w ((TauCeti.prefixSum s.1 μ.rowSteps : ℕ) + (d : ℤ)) s.1 =
      weightEndAlt w μ r.castSucc at hret
    rw [weightEndAlt_def, Fin.val_castSucc] at hret; push_cast at hsub hret; omega
  refine ⟨A, B, C, hsteps_mu, hsteps_rot, hA_cf, hA_ct, hB_cf, hB_ct, hB_head, helev_B, ?_⟩
  intro m hm0 hmB
  have hlen : kp + m < kq ∧ kq ≤ μ.toLatticePath.steps.length := by
    rw [hsteps_mu]; simp only [kp, kq, List.length_append, List.length_singleton]; omega
  have htake_m : (μ.toLatticePath.steps.take (kp + m)).drop kp = B.take m := by
    have h1 : μ.toLatticePath.steps.take (kp + m) = (A ++ [false]) ++ B.take m := by
      rw [hsteps_mu, List.append_assoc (A ++ [false]) B C, List.take_append,
        List.take_of_length_le (Nat.le_add_right _ _)]
      congr 1; rw [show kp + m - (A ++ [false]).length = m by dsimp [kp]; omega,
        List.take_append_of_le_length hmB.le]
    rw [h1]; exact List.drop_left
  have hsub := weightAltitude_vertex_sub_toLatticePath w μ (show kp ≤ kp + m by omega)
  rw [htake_m, hkp_vert] at hsub; dsimp only at hsub
  rw [show ((r.1 : ℤ)).toNat = r.1 by omega] at hsub
  have hk_mem : μ.toLatticePath.vertex (kp + m) ∈ μ.toLatticePath.vertices :=
    μ.toLatticePath.mem_vertices.mpr ⟨kp + m, by omega, rfl⟩
  have hk_snd_ge : (r.1 : ℤ) + 1 ≤ (μ.toLatticePath.vertex (kp + m)).2 := by
    have hsucc := μ.toLatticePath.vertex_succ (k := kp) (by omega)
    obtain ⟨bs, hB_eq⟩ : ∃ bs, B = true :: bs := by
      cases B with
      | nil => simp at hB_head
      | cons b bs =>
        simp only [List.head?_cons, Option.some.injEq] at hB_head; exact ⟨bs, by rw [hB_head]⟩
    have hstep_kp : μ.toLatticePath.steps[kp]'(by omega) = true := by
      have h1 : μ.toLatticePath.steps = (A ++ [false]) ++ true :: (bs ++ C) := by
        rw [hsteps_mu, hB_eq, List.append_assoc (A ++ [false]), List.cons_append]
      simp only [h1, kp, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    rw [hstep_kp, CylindricPartition.stepDelta_true, hkp_vert] at hsucc
    have hmono := μ.toLatticePath.vertex_mono_snd (show kp + 1 ≤ kp + m by omega)
    rwa [hsucc] at hmono
  have hk_snd_le : (μ.toLatticePath.vertex (kp + m)).2 ≤ (s.1 : ℤ) := by
    have hmono := μ.toLatticePath.vertex_mono_snd (show kp + m ≤ kq by omega)
    rwa [hkq_vert] at hmono
  set v := μ.toLatticePath.vertex (kp + m)
  set y := v.2.toNat
  have hy_eq : (y : ℤ) = v.2 := by dsimp only [y]; omega
  by_cases hys : y < s.1
  · let yFin : Fin (n + 1) := ⟨y, by have := s.isLt; omega⟩
    have hy_mem : (v.1, (yFin.1 : ℤ)) ∈ μ.toLatticePath.vertices := by
      convert hk_mem using 1; ext <;> [rfl; exact hy_eq.symm]
    have hx_le := vertex_fst_le_prefixSum μ hy_mem
    have hlt_alt : weightEndAlt w μ r.castSucc < weightEndAlt w μ yFin :=
      lt_weightEndAlt_of_lt_excursionEndRow w hw μ r (by dsimp [yFin]; omega)
        (Fin.lt_def.mpr (by dsimp [yFin]; exact hys))
    simp only [weightEndAlt_def, weightAltitude_def, show yFin.1 = y from rfl, Fin.val_castSucc]
      at hx_le hlt_alt hsub; omega
  · have hy_s : y = s.1 := by omega
    have hsum1 := μ.toLatticePath.vertex_fst_add_snd
      (by omega : kp + m ≤ μ.toLatticePath.steps.length)
    change v.1 + v.2 = 0 + 0 + ((kp + m : ℕ) : ℤ) at hsum1
    have hsum2 := μ.toLatticePath.vertex_fst_add_snd hlen.2
    rw [hkq_vert] at hsum2
    have hret := weightAltitude_excursionReturn_eq w hw μ r
    change weightAltitude w ((TauCeti.prefixSum s.1 μ.rowSteps : ℕ) + (d : ℤ)) s.1 =
      weightEndAlt w μ r.castSucc at hret
    rw [hy_s] at hsub
    simp only [weightEndAlt_def, Fin.val_castSucc, weightAltitude_def] at hsub hret; omega

end ExcursionRotation

/-! ### The Alt $\nu$-Tamari Poset `WeightTamari` -/

section WeightTamariSec

/-- A single $\delta$-rotation step $\mu \lessdot_\delta \mu'$ with respect to increment vector
`w`. -/
def WeightRotationStep {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (hw : IsIncrementVec ν w)
    (μ μ' : NuPath ν) : Prop :=
  ∃ (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc), μ' = weightRotate w hw μ r hk

/-- Definitional expansion of `WeightRotationStep`. -/
theorem weightRotationStep_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ μ' : NuPath ν) :
    WeightRotationStep ν w hw μ μ' =
      ∃ (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc), μ' = weightRotate w hw μ r hk := rfl

/-- Characterization of `WeightRotationStep`. -/
theorem weightRotationStep_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {μ μ' : NuPath ν} :
    WeightRotationStep ν w hw μ μ' ↔
      ∃ (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc), μ' = weightRotate w hw μ r hk := Iff.rfl

/-- Every `WeightRotationStep` strictly increases the path in `NuDyck ν`. -/
theorem WeightRotationStep.nuDyck_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {μ μ' : NuPath ν} (h : WeightRotationStep ν w hw μ μ') :
    (⟨μ⟩ : NuDyck ν) < ⟨μ'⟩ := by
  rcases h with ⟨r, hk, rfl⟩; exact nuDyck_lt_weightRotate w hw μ r hk

/-- Unique valley and return row lemma: `transferStep μ r s` uniquely determines both `r` and
`s` from the paths `μ` and `transferStep μ r s`. -/
theorem transferStep_inj_indices {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ : NuPath ν}
    {r₁ r₂ : Fin n} {s₁ s₂ : Fin (n + 1)} {hrs₁ : r₁.1 < s₁.1} {hrs₂ : r₂.1 < s₂.1}
    {hk₁ : 1 ≤ μ.rowSteps r₁.castSucc} {hk₂ : 1 ≤ μ.rowSteps r₂.castSucc}
    (heq : transferStep μ r₁ s₁ hrs₁ hk₁ = transferStep μ r₂ s₂ hrs₂ hk₂) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have h1 := congrArg (fun p : NuPath ν ↦ p.rowSteps r₁.castSucc) heq
  rw [rowSteps_transferStep, ite_eq_left rfl, rowSteps_transferStep] at h1
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    have hne_cast : r₁.castSucc ≠ r₂.castSucc := fun h ↦ hne (Fin.ext (by
      have := congrArg Fin.val h; simpa using this))
    rw [ite_eq_right hne_cast] at h1
    split_ifs at h1 with h <;> [rw [← h] at h1; skip] <;> omega
  subst hr_eq
  have h2 := congrArg (fun p : NuPath ν ↦ p.rowSteps s₁) heq
  have hs1_ne : s₁ ≠ r₁.castSucc := Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; omega)
  rw [rowSteps_transferStep, ite_eq_right hs1_ne, ite_eq_left rfl,
    rowSteps_transferStep, ite_eq_right hs1_ne] at h2
  exact ⟨rfl, by by_contra hne; rw [ite_eq_right hne] at h2; omega⟩

/-- Unique valley lemma for `weightRotate`: rotating `μ` at distinct valleys `r₁ ≠ r₂` yields
distinct paths. -/
theorem weightRotate_inj_row {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) {μ : NuPath ν} {r₁ r₂ : Fin n}
    {hk₁ : 1 ≤ μ.rowSteps r₁.castSucc} {hk₂ : 1 ≤ μ.rowSteps r₂.castSucc}
    (heq : weightRotate w hw μ r₁ hk₁ = weightRotate w hw μ r₂ hk₂) : r₁ = r₂ :=
  (transferStep_inj_indices heq).1

/-- The alt $\nu$-Tamari order relation on `NuPath ν`, defined as the reflexive transitive closure
of `WeightRotationStep ν w hw`. -/
def WeightTamariLE {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (hw : IsIncrementVec ν w) :
    NuPath ν → NuPath ν → Prop :=
  Relation.ReflTransGen (WeightRotationStep ν w hw)

/-- Definitional expansion of `WeightTamariLE`. -/
theorem weightTamariLE_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ μ' : NuPath ν) :
    WeightTamariLE ν w hw μ μ' = Relation.ReflTransGen (WeightRotationStep ν w hw) μ μ' := rfl

namespace WeightTamariLE

/-- Reflexivity of `WeightTamariLE`. -/
@[refl] theorem refl {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (μ : NuPath ν) : WeightTamariLE ν w hw μ μ :=
  Relation.ReflTransGen.refl

/-- Transitivity of `WeightTamariLE`. -/
@[trans] theorem trans {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {μ₁ μ₂ μ₃ : NuPath ν}
    (h₁₂ : WeightTamariLE ν w hw μ₁ μ₂) (h₂₃ : WeightTamariLE ν w hw μ₂ μ₃) :
    WeightTamariLE ν w hw μ₁ μ₃ := Relation.ReflTransGen.trans h₁₂ h₂₃

/-- A single weighted rotation step implies `WeightTamariLE`. -/
theorem single {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {μ μ' : NuPath ν} (h : WeightRotationStep ν w hw μ μ') :
    WeightTamariLE ν w hw μ μ' := Relation.ReflTransGen.single h

/-- `WeightTamariLE` refines the $\nu$-Dyck order on `NuDyck ν`. -/
theorem nuDyck_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {μ μ' : NuPath ν} (h : WeightTamariLE ν w hw μ μ') : (⟨μ⟩ : NuDyck ν) ≤ ⟨μ'⟩ := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (le_of_lt hstep.nuDyck_lt)

/-- Antisymmetry of `WeightTamariLE` inherited from `NuDyck ν`. -/
theorem antisymm {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {μ₁ μ₂ : NuPath ν} (h₁₂ : WeightTamariLE ν w hw μ₁ μ₂) (h₂₁ : WeightTamariLE ν w hw μ₂ μ₁) :
    μ₁ = μ₂ :=
  congrArg NuDyck.path (le_antisymm h₁₂.nuDyck_le h₂₁.nuDyck_le)

end WeightTamariLE

/-- The alt $\nu$-Tamari poset $\mathrm{Tam}_\nu(\delta)$ (`WeightTamari ν w hw`), equipping
`NuPath ν` with the reflexive transitive closure `WeightTamariLE ν w hw` of $\delta$-rotations. -/
@[ext]
structure WeightTamari {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) where
  /-- Underlying $\nu$-path. -/
  path : NuPath ν

namespace WeightTamari

/-- Decidable equality on `WeightTamari ν w hw`. -/
instance instDecidableEq {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : DecidableEq (WeightTamari ν w hw) := fun x y ↦
  if h : x.path = y.path then isTrue (WeightTamari.ext h)
  else isFalse fun hxy ↦ h (congrArg WeightTamari.path hxy)

/-- Computable `Fintype` instance on `WeightTamari ν w hw`. -/
instance instFintype {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : Fintype (WeightTamari ν w hw) :=
  Fintype.ofEquiv (NuPath ν) ⟨WeightTamari.mk, WeightTamari.path, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `WeightTamari ν w hw` is canonically inhabited by `NuPath.bottom ν`. -/
instance instInhabited {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : Inhabited (WeightTamari ν w hw) := ⟨⟨NuPath.bottom ν⟩⟩

/-- Order relation on `WeightTamari ν w hw` given by `WeightTamariLE`. -/
instance instLE {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : LE (WeightTamari ν w hw) where
  le x y := WeightTamariLE ν w hw x.path y.path

/-- Characterization of `≤` on `WeightTamari ν w hw`. -/
theorem le_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {x y : WeightTamari ν w hw} :
    x ≤ y ↔ WeightTamariLE ν w hw x.path y.path := Iff.rfl

/-- Partial order structure on `WeightTamari ν w hw`. -/
instance instPartialOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : PartialOrder (WeightTamari ν w hw) where
  le := (· ≤ ·)
  le_refl x := WeightTamariLE.refl x.path
  le_trans _ _ _ h₁₂ h₂₃ := WeightTamariLE.trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := WeightTamari.ext (WeightTamariLE.antisymm h₁₂ h₂₁)

end WeightTamari

private def prefixBot {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (k : ℕ) (hk : k ≤ n) :
    NuPath ν :=
  NuPath.ofPrefixSum ν
    (fun t ↦ if t ≤ k then TauCeti.prefixSum t μ.rowSteps else TauCeti.prefixSum t ν)
    (by simp)
    (fun j _ ↦ by
      split_ifs with h1 h2
      · exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ j)
      · exact (μ.prefixSum_le_nat j).trans
          (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ j))
      · omega
      · exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ j))
    (fun j ↦ by split_ifs <;> [exact μ.prefixSum_le j; exact le_rfl])
    (by rw [ite_eq_right (by omega), TauCeti.prefixSum_of_le le_rfl])

private lemma prefixBot_zero {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    prefixBot μ 0 (Nat.zero_le _) = NuPath.bottom ν :=
  NuPath.ext_of_prefixSum fun j ↦ by
    dsimp only [prefixBot]
    rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ j.isLt, ite_eq_right (by omega),
      NuPath.prefixSum_bottom]

private lemma prefixBot_last {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) :
    prefixBot μ n le_rfl = μ :=
  NuPath.ext_of_prefixSum fun j ↦ by
    dsimp only [prefixBot]; rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ j.isLt]
    split_ifs with h
    · rfl
    · have hj_last : j.1 + 1 = n + 1 := by have := j.isLt; omega
      simp only [Nat.succ_eq_add_one] at *
      rw [hj_last, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl, μ.sum_eq]

private lemma prefixBot_step {n : ℕ} {ν : Fin (n + 1) → ℕ} (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    ∀ (d : ℕ) (cur : NuPath ν),
      TauCeti.prefixSum (r.1 + 1) cur.rowSteps -
          TauCeti.prefixSum (r.1 + 1) (prefixBot μ (r.1 + 1) r.isLt).rowSteps = d →
      TauCeti.prefixSum (r.1 + 1) (prefixBot μ (r.1 + 1) r.isLt).rowSteps ≤
          TauCeti.prefixSum (r.1 + 1) cur.rowSteps →
      (∀ t : ℕ, t ≤ n + 1 → t ≠ r.1 + 1 →
        TauCeti.prefixSum t cur.rowSteps =
          TauCeti.prefixSum t (prefixBot μ (r.1 + 1) r.isLt).rowSteps) →
      WeightTamariLE ν w hw cur (prefixBot μ (r.1 + 1) r.isLt) := by
  intro d; induction d with
  | zero =>
    intro cur hd hle hother
    have heq : cur = prefixBot μ (r.1 + 1) r.isLt :=
      NuPath.ext_of_prefixSum fun j ↦
        if hj : j.1 + 1 = r.1 + 1 then by rw [hj]; omega else hother (j.1 + 1) j.isLt hj
    rw [heq]
  | succ d ih =>
    intro cur hd hle hother
    let tgt := prefixBot μ (r.1 + 1) r.isLt
    have hps_tgt_r : TauCeti.prefixSum r.1 cur.rowSteps = TauCeti.prefixSum r.1 tgt.rowSteps :=
      hother r.1 (by have := r.isLt; omega) (by omega)
    have htgt_r : TauCeti.prefixSum r.1 tgt.rowSteps = TauCeti.prefixSum r.1 μ.rowSteps := by
      dsimp only [tgt, prefixBot]
      rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by have := r.isLt; omega),
        ite_eq_left (by omega)]
    have htgt_r1 : TauCeti.prefixSum (r.1 + 1) tgt.rowSteps =
        TauCeti.prefixSum (r.1 + 1) μ.rowSteps := by
      dsimp only [tgt, prefixBot]
      rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by have := r.isLt; omega), ite_eq_left le_rfl]
    have hle' :
        TauCeti.prefixSum (r.1 + 1) μ.rowSteps ≤ TauCeti.prefixSum (r.1 + 1) cur.rowSteps :=
      htgt_r1 ▸ hle
    have hd' : TauCeti.prefixSum (r.1 + 1) cur.rowSteps -
        TauCeti.prefixSum (r.1 + 1) μ.rowSteps = d + 1 := htgt_r1 ▸ hd
    have hk : 1 ≤ cur.rowSteps r.castSucc := by
      have hsucc := TauCeti.prefixSum_succ (show r.1 < n + 1 by omega) cur.rowSteps
      change TauCeti.prefixSum (r.1 + 1) cur.rowSteps =
        TauCeti.prefixSum r.1 cur.rowSteps + cur.rowSteps r.castSucc at hsucc
      have hmono : TauCeti.prefixSum r.1 μ.rowSteps ≤ TauCeti.prefixSum (r.1 + 1) μ.rowSteps :=
        TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.le_succ _)
      omega
    have hps_cur_r2 : TauCeti.prefixSum (r.1 + 2) cur.rowSteps =
        TauCeti.prefixSum (r.1 + 2) ν := by
      have h1 := hother (r.1 + 2) (by have := r.isLt; omega) (by omega)
      dsimp only [tgt, prefixBot] at h1
      rwa [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by have := r.isLt; omega),
        ite_eq_right (by omega)] at h1
    have hsucc_ge : w r ≤ cur.rowSteps r.succ := by
      have hcur_fin := prefixSum_succ_fin cur.rowSteps r
      have hnu_fin := prefixSum_succ_fin ν r
      have hle_nu := cur.prefixSum_le r.castSucc; rw [Fin.val_castSucc] at hle_nu
      have hwr := hw r; omega
    have hend_le : weightEndAlt w cur r.succ ≤ weightEndAlt w cur r.castSucc := by
      have hsub := weightEndAlt_sub_eq w cur (show r.castSucc ≤ r.succ by simp [Fin.le_def])
      have hfilt : (Finset.univ.filter fun k : Fin n ↦ r.1 ≤ k.1 ∧ k.1 < r.1 + 1) = {r} := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      rw [Fin.val_castSucc, Fin.val_succ, hfilt, Finset.sum_singleton] at hsub; omega
    have hexc : excursionEndRow w hw cur r = r.succ :=
      (excursionEndRow_eq_iff w hw cur r).mpr
        ⟨by simp, hend_le, fun t hrt hts ↦ by rw [Fin.lt_def, Fin.val_succ] at hts; omega⟩
    let cur' := weightRotate w hw cur r hk
    have hcur'_sub : TauCeti.prefixSum (r.1 + 1) cur'.rowSteps =
        TauCeti.prefixSum (r.1 + 1) cur.rowSteps - 1 := by
      dsimp only [cur']; rw [prefixSum_weightRotate, hexc, ite_eq_left ⟨le_rfl, by simp⟩]
    exact WeightTamariLE.trans (WeightTamariLE.single ⟨r, hk, rfl⟩)
      (ih cur' (by rw [htgt_r1]; omega) (by rw [htgt_r1]; omega) fun t ht hne ↦ by
        dsimp only [cur']
        rw [prefixSum_weightRotate, hexc, ite_eq_right (by rw [Fin.val_succ]; omega)]
        exact hother t ht hne)

/-- Every `μ : NuPath ν` lies above `NuPath.bottom ν` in `WeightTamariLE ν w hw`. -/
theorem WeightTamariLE.bottom_le {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) :
    WeightTamariLE ν w hw (NuPath.bottom ν) μ := by
  have hchain : ∀ k (hk : k ≤ n), WeightTamariLE ν w hw (NuPath.bottom ν) (prefixBot μ k hk) := by
    intro k; induction k with
    | zero => intro hk; rw [prefixBot_zero]
    | succ k ih =>
      intro hk; let r : Fin n := ⟨k, hk⟩
      refine (ih (Nat.le_of_lt hk)).trans (prefixBot_step w hw μ r _ _ rfl ?_ ?_)
      · dsimp only [prefixBot, r]
        rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by omega),
          NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ (by omega),
          ite_eq_left le_rfl, ite_eq_right (by omega)]
        exact μ.prefixSum_le_nat (k + 1)
      · intro t ht hne; dsimp only [prefixBot, r] at hne ⊢
        rw [NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ ht,
          NuPath.prefixSum_ofPrefixSum _ _ _ _ _ _ ht]
        split_ifs with h1 h2 <;> [rfl; omega; exact (hne (by omega)).elim; rfl]
  simpa [prefixBot_last] using hchain n le_rfl

private def areaSum {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) : ℕ :=
  ∑ j : Fin (n + 1), TauCeti.prefixSum (j.1 + 1) μ.rowSteps

private lemma exists_row_pos_of_ne_top {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ : NuPath ν}
    (hne : μ ≠ NuPath.top ν) : ∃ r : Fin n, 1 ≤ μ.rowSteps r.castSucc := by
  by_contra hnone; push Not at hnone; apply hne; ext i; rw [NuPath.rowSteps_top]
  by_cases hi : i = Fin.last n
  · subst hi; rw [ite_eq_left rfl]
    have hsum := μ.sum_rowSteps; rw [Fin.sum_univ_castSucc] at hsum
    have h0 : ∑ r : Fin n, μ.rowSteps r.castSucc = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by have := hnone r; omega
    omega
  · rw [ite_eq_right hi]
    have hi_lt : i.1 < n := by
      have := i.isLt
      have hne_val : i.1 ≠ n := fun h ↦ hi (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    have := hnone ⟨i.1, hi_lt⟩
    rw [show (⟨i.1, hi_lt⟩ : Fin n).castSucc = i from Fin.ext rfl] at this; omega

private lemma areaSum_lt_of_nuDyck_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {μ₁ μ₂ : NuPath ν}
    (hlt : (⟨μ₁⟩ : NuDyck ν) < ⟨μ₂⟩) : areaSum μ₂ < areaSum μ₁ :=
  Finset.sum_lt_sum (fun j _ ↦ hlt.le j) <| by
    by_contra hnone; push Not at hnone
    exact hlt.ne (NuDyck.ext (NuPath.ext_of_prefixSum fun j ↦
      le_antisymm (hnone j (mem_univ _)) (hlt.le j)))

/-- Every `μ : NuPath ν` lies below `NuPath.top ν` in `WeightTamariLE ν w hw`. -/
theorem WeightTamariLE.le_top {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) (μ : NuPath ν) :
    WeightTamariLE ν w hw μ (NuPath.top ν) := by
  have haux : ∀ m (μ : NuPath ν), areaSum μ = m → WeightTamariLE ν w hw μ (NuPath.top ν) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro μ hm
      by_cases htop : μ = NuPath.top ν
      · rw [htop]
      · obtain ⟨r, hk⟩ := exists_row_pos_of_ne_top htop
        let μ' := weightRotate w hw μ r hk
        have hlt : areaSum μ' < m :=
          hm ▸ areaSum_lt_of_nuDyck_lt (nuDyck_lt_weightRotate w hw μ r hk)
        exact WeightTamariLE.trans (WeightTamariLE.single ⟨r, hk, rfl⟩) (ih _ hlt μ' rfl)
  exact haux (areaSum μ) μ rfl

namespace WeightTamari

/-- Bounded order structure on `WeightTamari ν w hw` with bottom `NuPath.bottom ν` and top
`NuPath.top ν`. -/
instance instBoundedOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : BoundedOrder (WeightTamari ν w hw) where
  bot := ⟨NuPath.bottom ν⟩
  bot_le x := WeightTamariLE.bottom_le ν w hw x.path
  top := ⟨NuPath.top ν⟩
  le_top x := WeightTamariLE.le_top ν w hw x.path

/-- Underlying path of `⊥ : WeightTamari ν w hw`. -/
@[simp, grind =] theorem path_bot {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : (⊥ : WeightTamari ν w hw).path = NuPath.bottom ν := rfl

/-- Underlying path of `⊤ : WeightTamari ν w hw`. -/
@[simp, grind =] theorem path_top {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : (⊤ : WeightTamari ν w hw).path = NuPath.top ν := rfl

end WeightTamari

end WeightTamariSec

/-! ### Concrete Benchmark on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

/-- Concrete benchmark on $\nu = ENEEN = (1, 2, 0)$ and $\delta = (1, 0)$: rotating
$\mu = (1, 1, 1)$ at valley `0` returns at row `1` to produce $(0, 2, 1)$, and `⊥ < ⊤` holds in
`WeightTamari ![1, 2, 0] ![1, 0]`. -/
theorem weightRotate_eneen_delta1_benchmark :
    ∃ (hw : IsIncrementVec ![1, 2, 0] ![1, 0]) (μ : NuPath ![1, 2, 0])
      (hk : 1 ≤ μ.rowSteps (0 : Fin 2).castSucc),
      μ.rowSteps = ![1, 1, 1] ∧
      excursionEndRow ![1, 0] hw μ 0 = 1 ∧
      (weightRotate ![1, 0] hw μ 0 hk).rowSteps = ![0, 2, 1] ∧
      (⊥ : WeightTamari ![1, 2, 0] ![1, 0] hw) < (⊤ : WeightTamari ![1, 2, 0] ![1, 0] hw) := by
  have hw : IsIncrementVec ![1, 2, 0] ![1, 0] := fun i ↦ by fin_cases i <;> decide
  let μ : NuPath ![1, 2, 0] := ⟨![1, 1, 1],
    fun j ↦ by fin_cases j <;> (rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide),
    by decide⟩
  have hexc : excursionEndRow ![1, 0] hw μ 0 = 1 := by
    refine (excursionEndRow_eq_iff ![1, 0] hw μ 0).mpr ⟨by decide, ?_, fun t ht1 ht2 ↦ ?_⟩
    · rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def,
        TauCeti.prefixSum_def, TauCeti.prefixSum_def]; decide
    · fin_cases t <;> [exact absurd ht1 (by decide); exact absurd ht2 (by decide);
        exact absurd ht2 (by decide)]
  refine ⟨hw, μ, by decide, rfl, hexc, ?_, lt_of_le_of_ne bot_le fun h ↦ ?_⟩
  · ext i; rw [rowSteps_weightRotate, hexc]; fin_cases i <;> decide
  · have h0 := congrArg (fun x : WeightTamari ![1, 2, 0] ![1, 0] hw ↦ x.path.rowSteps 0) h
    simp only [WeightTamari.path_bot, WeightTamari.path_top, NuPath.rowSteps_bottom,
      NuPath.rowSteps_top] at h0
    exact absurd h0 (by decide)

end Benchmarks

end Papers.arxiv_2305_02250
