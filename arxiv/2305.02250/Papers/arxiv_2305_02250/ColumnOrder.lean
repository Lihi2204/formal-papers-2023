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

public import PaperLib.Combinatorics.Enumerative.NuTamari.TreeReversal
public import Papers.arxiv_2305_02250.DeltaNuTrees
import Mathlib.Algebra.BigOperators.Fin

/-!
# Column Orderings, Reduced Column Vectors, and Unit-Decrement Column Shifts

Given a fixed lattice path $\nu = (\nu_0, \dots, \nu_n)$ with East count
$m = \mathrm{NuPath.eastCount}\,\nu$ and an increment vector $\delta = (\delta_1, \dots, \delta_n)$
(`w : Fin n → ℕ`), this module formalizes the column and reduced column orderings, column vectors,
and single-unit increment-decrement column-shift geometry of $L_{\delta,\nu}$ from
`arXiv:2305.02250v1` (`alt-nu-tamari.tex`, Sections 5.2–5.3, lines
1097–1160, 1197–1204, 1263–1310, and 1354–1366):

- **Relevant/non-relevant points & column slices (`IsNonRelevantPoint`, `IsRelevantPoint`,
  `colRowFinset`, `relColRowFinset`)**: partitions $L_{\delta,\nu}$ into row-leftmost non-relevant
  points and strictly interior relevant points, proves upward-closedness and nonemptiness of all
  columns `0 ≤ x ≤ m` and reduced columns `1 ≤ x ≤ m`, and recovers classical Ferrers points at
  $\delta = \delta^{\max}$.
- **Column & reduced column orderings (`colLT`, `colOrderEquiv`, `colOrder`, `relLT`,
  `reducedColOrder`)**: constructs the orderings $j_0 \prec_\delta \dots \prec_\delta j_m$ and
  $\bar{j}_0 \prec_\delta \dots \prec_\delta \bar{j}_{m-1}$ reading columns from shortest to
  longest and breaking ties right-to-left, and proves they specialize to `Fin.rev` at
  $\delta = \delta^{\max}$ (`colOrder_max`, `reducedColOrder_max`).
- **Ordered column vectors & reduced column vectors (`WeightNuTree.orderedColCount`,
  `WeightNuTree.reducedColCount`)**: defines $c_\delta(T)$ and $\bar{c}_\delta(T)$ on
  $(\delta, \nu)$-trees, proves nonemptiness of every reduced column of $T$
  (`WeightNuTree.reducedColFinset_nonempty`), establishes sum identities/bounds, and relates the
  $\delta^{\max}$ case to `NuTree.reverseTree` (`WeightNuTree.orderedColCount_max`,
  `WeightNuTree.reducedColCount_max`).
- **Unit-decrement column-shift geometry (`leftProfile_update_sub_one`,
  `prefixSum_checkNu_update_sub_one`, `colShiftEquiv`, `colOrder_update_sub_one`,
  `reducedColShiftEquiv`, `reducedColOrder_update_sub_one`)**: for $w' = w[a \mapsto w_a - 1]$ with
  $1 \le w_a$, proves the exact boundary shift formulas and constructs cyclic column permutations
  tracking how columns and reduced columns of length $> n - a$ shift one step right while column
  $v + 1$ (of length $n - a$) moves to their left, intertwining `colOrder` and `reducedColOrder`.

## Main declarations

- `Papers.arxiv_2305_02250.IsNonRelevantPoint`, `Papers.arxiv_2305_02250.IsRelevantPoint`,
  `Papers.arxiv_2305_02250.isRelevantPoint_max`, `Papers.arxiv_2305_02250.colRowFinset`,
  `Papers.arxiv_2305_02250.relColRowFinset`.
- `Papers.arxiv_2305_02250.colLT`, `Papers.arxiv_2305_02250.colOrderEquiv`,
  `Papers.arxiv_2305_02250.colOrder`, `Papers.arxiv_2305_02250.colOrder_max`,
  `Papers.arxiv_2305_02250.relLT`, `Papers.arxiv_2305_02250.reducedColOrder`,
  `Papers.arxiv_2305_02250.reducedColOrder_max`.
- `Papers.arxiv_2305_02250.WeightNuTree.orderedColFinset`, `...orderedColCount`,
  `...sum_orderedColCount`, `...orderedColCount_max`, `...reducedColFinset`,
  `...reducedColFinset_nonempty`, `...reducedColCount`, `...sum_reducedColCount_le`,
  `...reducedColCount_max`, `...colCountForCol`, `...relCountForCol`.
- `Papers.arxiv_2305_02250.IsIncrementVec.update_sub_one`,
  `Papers.arxiv_2305_02250.leftProfile_update_sub_one`,
  `Papers.arxiv_2305_02250.prefixSum_checkNu_update_sub_one`,
  `Papers.arxiv_2305_02250.colShiftEquiv`, `Papers.arxiv_2305_02250.colRowFinset_colShiftEquiv`,
  `Papers.arxiv_2305_02250.colOrder_update_sub_one`,
  `Papers.arxiv_2305_02250.reducedColShiftEquiv`,
  `Papers.arxiv_2305_02250.relColRowFinset_reducedColShiftEquiv`,
  `Papers.arxiv_2305_02250.reducedColOrder_update_sub_one`.

## Source correspondence

Corresponds to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`,
Sections 5.2–5.3):
- Column ordering $\prec_\delta$ and column vector $c_\delta(T)$ (lines 1097–1148, 1256–1259):
  `colRowFinset`, `colLT`, `colOrderEquiv`, `colOrder`, `colOrder_max`,
  `WeightNuTree.orderedColFinset`, `WeightNuTree.orderedColCount`,
  `WeightNuTree.sum_orderedColCount`, `WeightNuTree.orderedColCount_max`,
  `WeightNuTree.colCountForCol`.
- Relevant/non-relevant points, reduced column ordering $\bar{j}_0 \prec_\delta \dots \prec_\delta
  \bar{j}_{m-1}$, and reduced column vector $\bar{c}_\delta(T)$ (lines 1263–1298):
  `IsNonRelevantPoint`, `IsRelevantPoint`, `relColRowFinset`, `relLT`, `reducedColOrder`,
  `reducedColOrder_max`, `WeightNuTree.reducedColFinset`, `WeightNuTree.reducedColFinset_nonempty`,
  `WeightNuTree.reducedColCount`, `WeightNuTree.sum_reducedColCount_le`,
  `WeightNuTree.reducedColCount_max`, `WeightNuTree.relCountForCol`.
- Unit-decrement column-shift geometry in  (lines 1197–1204) and
   (lines 1354–1366): `leftProfile_update_sub_one`,
  `prefixSum_checkNu_update_sub_one`, `colShiftEquiv`, `colRowFinset_colShiftEquiv`,
  `colOrder_update_sub_one`, `reducedColShiftEquiv`, `relColRowFinset_reducedColShiftEquiv`,
  `reducedColOrder_update_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Finset

/-! ### Private Helpers -/

section Helpers

private lemma eastCount_le_checkNu {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    NuPath.eastCount ν ≤ NuPath.eastCount (checkNu ν w) := by
  rw [NuPath.eastCount_def (checkNu ν w), Fin.sum_univ_succ, checkNu_zero]
  simp_rw [checkNu_succ]; omega

private lemma prefixSum_last_eq_eastCount {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    TauCeti.prefixSum (n + 1) ν = NuPath.eastCount ν := by
  rw [TauCeti.prefixSum_of_le le_rfl ν, NuPath.eastCount_def]

private lemma strictOrderRank_lt {N : ℕ} (r : Fin N → Fin N → Prop) [DecidableRel r]
    (hirr : ∀ x, ¬ r x x) (x : Fin N) : (Finset.univ.filter fun y : Fin N ↦ r y x).card < N := by
  have hsub : (Finset.univ.filter fun y : Fin N ↦ r y x) ⊆ Finset.univ.erase x := fun y hy ↦
    mem_erase.mpr ⟨fun hyx ↦ hirr x (hyx ▸ (mem_filter.mp hy).2), mem_univ _⟩
  have hcard := (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Fintype.card_fin])
  have hpos := Fin.pos x; omega

private lemma strictOrderRank_lt_of_rel {N : ℕ} (r : Fin N → Fin N → Prop) [DecidableRel r]
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {x y : Fin N} (hxy : r x y) :
    (Finset.univ.filter fun z : Fin N ↦ r z x).card <
      (Finset.univ.filter fun z : Fin N ↦ r z y).card :=
  Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun _ hz ↦
    mem_filter.mpr ⟨mem_univ _, htrans (mem_filter.mp hz).2 hxy⟩) |>.mpr
    ⟨x, mem_filter.mpr ⟨mem_univ _, hxy⟩, fun h ↦ hirr x (mem_filter.mp h).2⟩)

private lemma strictOrderRank_inj {N : ℕ} (r : Fin N → Fin N → Prop) [DecidableRel r]
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htot : ∀ x y, r x y ∨ x = y ∨ r y x) : Function.Injective (fun x : Fin N ↦
      (⟨(Finset.univ.filter fun y ↦ r y x).card, strictOrderRank_lt r hirr x⟩ : Fin N)) := by
  intro x y hxy
  have hcard : (Finset.univ.filter fun z : Fin N ↦ r z x).card =
      (Finset.univ.filter fun z : Fin N ↦ r z y).card := congrArg Fin.val hxy
  rcases htot x y with h1 | rfl | h2
  · exact absurd hcard (Nat.ne_of_lt (strictOrderRank_lt_of_rel r hirr htrans h1))
  · rfl
  · exact absurd hcard.symm (Nat.ne_of_lt (strictOrderRank_lt_of_rel r hirr htrans h2))

private lemma strictOrderRank_exists {N : ℕ} (r : Fin N → Fin N → Prop) [DecidableRel r]
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htot : ∀ x y, r x y ∨ x = y ∨ r y x) (i : Fin N) :
    (Finset.univ.filter fun x : Fin N ↦
      (Finset.univ.filter fun y : Fin N ↦ r y x).card = i.1).Nonempty := by
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨strictOrderRank_inj r hirr htrans htot, rfl⟩).2 i
  exact ⟨x, mem_filter.mpr ⟨mem_univ _, congrArg Fin.val hx⟩⟩

private lemma strictOrderRank_lt_iff {N : ℕ} (r : Fin N → Fin N → Prop) [DecidableRel r]
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htot : ∀ x y, r x y ∨ x = y ∨ r y x) (e : Fin N ≃ Fin N)
    (hsymm : ∀ x, (e.symm x).1 = (Finset.univ.filter fun y : Fin N ↦ r y x).card)
    (i₁ i₂ : Fin N) : i₁ < i₂ ↔ r (e i₁) (e i₂) := by
  have h1 : (Finset.univ.filter fun y ↦ r y (e i₁)).card = i₁.1 := by
    rw [← hsymm (e i₁)]; exact congrArg Fin.val (e.symm_apply_apply i₁)
  have h2 : (Finset.univ.filter fun y ↦ r y (e i₂)).card = i₂.1 := by
    rw [← hsymm (e i₂)]; exact congrArg Fin.val (e.symm_apply_apply i₂)
  refine ⟨fun hij ↦ ?_, fun hrel ↦ ?_⟩
  · have hlt : (Finset.univ.filter fun y ↦ r y (e i₁)).card <
        (Finset.univ.filter fun y ↦ r y (e i₂)).card := by rw [h1, h2]; exact hij
    rcases htot (e i₁) (e i₂) with hrel | heq | hrev
    · exact hrel
    · rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (strictOrderRank_lt_of_rel r hirr htrans hrev) (not_lt_of_gt hlt)
  · have hlt := strictOrderRank_lt_of_rel r hirr htrans hrel; rw [h1, h2] at hlt; exact hlt

private lemma strictOrderRank_eq_of_strictMono {N : ℕ} (r : Fin N → Fin N → Prop)
    [DecidableRel r] (hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (e : Fin N ≃ Fin N)
    (hsymm : ∀ x, (e.symm x).1 = (Finset.univ.filter fun y : Fin N ↦ r y x).card)
    (f : Fin N → Fin N) (hf : ∀ i₁ i₂ : Fin N, i₁ < i₂ → r (f i₁) (f i₂)) (i : Fin N) :
    e i = f i := by
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
    rcases lt_trichotomy i₁ i₂ with h1 | rfl | h2
    · exact absurd h (fun heq ↦ hirr (f i₁) (heq ▸ hf i₁ i₂ h1))
    · rfl
    · exact absurd h.symm (fun heq ↦ hirr (f i₂) (heq ▸ hf i₂ i₁ h2))
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  have himg : (Finset.univ.filter fun y : Fin N ↦ r y (f i)) =
      (Finset.univ.filter fun j : Fin N ↦ j < i).image f := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun hy ↦ ?_, fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hf j i hj⟩
    obtain ⟨j, rfl⟩ := hbij.2 y; refine ⟨j, ?_, rfl⟩
    rcases lt_trichotomy j i with h1 | rfl | h2
    · exact h1
    · exact absurd hy (hirr _)
    · exact absurd (htrans (hf i j h2) hy) (hirr _)
  have hcard_lt : (Finset.univ.filter fun j : Fin N ↦ j < i).card = i.1 := by
    rw [show (Finset.univ.filter fun j : Fin N ↦ j < i) = (Finset.range i.1).attachFin
      (fun _ ha ↦ lt_of_lt_of_le (Finset.mem_range.mp ha) (Nat.le_of_lt i.isLt)) by ext; simp,
      Finset.card_attachFin, Finset.card_range]
  have hrank : e.symm (f i) = i :=
    Fin.ext (by rw [hsymm (f i), himg, Finset.card_image_of_injective _ hinj, hcard_lt])
  simpa using congrArg e hrank.symm

end Helpers

/-! ### Relevant Points, Non-Relevant Points, and Column Slices -/

section RelevantPoints

/-- A lattice point `p : ℕ × ℕ` is a *non-relevant point* of `weightFerrersFinset ν w` if it lies
in `weightFerrersFinset ν w` at the left end of its row (`p.1 = leftProfile ν w ⟨p.2, _⟩`). -/
def IsNonRelevantPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (p : ℕ × ℕ) : Prop :=
  IsWeightFerrersPoint ν w p ∧ ∀ h : p.2 ≤ n, p.1 = leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩

/-- Computable decidability of `IsNonRelevantPoint ν w p`. -/
instance instDecidableIsNonRelevantPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (p : ℕ × ℕ) : Decidable (IsNonRelevantPoint ν w p) :=
  inferInstanceAs (Decidable (IsWeightFerrersPoint ν w p ∧
    ∀ h : p.2 ≤ n, p.1 = leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩))

/-- Definitional expansion of `IsNonRelevantPoint`. -/
theorem isNonRelevantPoint_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    IsNonRelevantPoint ν w = fun p ↦ IsWeightFerrersPoint ν w p ∧
      ∀ h : p.2 ≤ n, p.1 = leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ := rfl

/-- Characterization of `IsNonRelevantPoint ν w p`. -/
@[simp, grind =] theorem isNonRelevantPoint_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (p : ℕ × ℕ) : IsNonRelevantPoint ν w p ↔ IsWeightFerrersPoint ν w p ∧
      ∀ h : p.2 ≤ n, p.1 = leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ := Iff.rfl

/-- Every non-relevant point belongs to the $(\delta, \nu)$-Ferrers shape. -/
theorem IsNonRelevantPoint.isWeightFerrersPoint {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {p : ℕ × ℕ} (hp : IsNonRelevantPoint ν w p) : IsWeightFerrersPoint ν w p := hp.1

/-- A lattice point `p : ℕ × ℕ` is a *relevant point* of `weightFerrersFinset ν w` if it lies in
`weightFerrersFinset ν w` strictly to the right of `leftProfile ν w ⟨p.2, _⟩`. -/
def IsRelevantPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (p : ℕ × ℕ) : Prop :=
  IsWeightFerrersPoint ν w p ∧ ∀ h : p.2 ≤ n, leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ < p.1

/-- Computable decidability of `IsRelevantPoint ν w p`. -/
instance instDecidableIsRelevantPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (p : ℕ × ℕ) : Decidable (IsRelevantPoint ν w p) :=
  inferInstanceAs (Decidable (IsWeightFerrersPoint ν w p ∧
    ∀ h : p.2 ≤ n, leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ < p.1))

/-- Definitional expansion of `IsRelevantPoint`. -/
theorem isRelevantPoint_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    IsRelevantPoint ν w = fun p ↦ IsWeightFerrersPoint ν w p ∧
      ∀ h : p.2 ≤ n, leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ < p.1 := rfl

/-- Characterization of `IsRelevantPoint ν w p`. -/
@[simp, grind =] theorem isRelevantPoint_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (p : ℕ × ℕ) : IsRelevantPoint ν w p ↔ IsWeightFerrersPoint ν w p ∧
      ∀ h : p.2 ≤ n, leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ < p.1 := Iff.rfl

/-- Every relevant point belongs to the $(\delta, \nu)$-Ferrers shape. -/
theorem IsRelevantPoint.isWeightFerrersPoint {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {p : ℕ × ℕ} (hp : IsRelevantPoint ν w p) : IsWeightFerrersPoint ν w p := hp.1

/-- Every point of `weightFerrersFinset ν w` is either non-relevant or relevant. -/
theorem isNonRelevantPoint_or_isRelevantPoint {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {p : ℕ × ℕ} (hp : IsWeightFerrersPoint ν w p) :
    IsNonRelevantPoint ν w p ∨ IsRelevantPoint ν w p := by
  rcases (isWeightFerrersPoint_iff ν w p).mp hp with ⟨_, hlo, _⟩
  exact (eq_or_lt_of_le hlo).elim (fun h ↦ Or.inl ⟨hp, fun _ ↦ h.symm⟩)
    (fun h ↦ Or.inr ⟨hp, fun _ ↦ h⟩)

/-- No point can be simultaneously non-relevant and relevant. -/
theorem not_isNonRelevantPoint_and_isRelevantPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (p : ℕ × ℕ) : ¬ (IsNonRelevantPoint ν w p ∧ IsRelevantPoint ν w p) := by
  rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
  rcases (isWeightFerrersPoint_iff ν w p).mp hp with ⟨h, _, _⟩
  have ha := h1 h; have hb := h2 h; omega

/-- At $\delta^{\max} = \mathrm{fun}\,i \mapsto \nu\,i.\mathrm{succ}$, relevant points are
classical Ferrers points of `ν` with `0 < p.1`. -/
theorem isRelevantPoint_max {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    IsRelevantPoint ν (fun i ↦ ν i.succ) p ↔ IsFerrersPoint ν p ∧ 0 < p.1 := by
  rw [isRelevantPoint_iff, isWeightFerrersPoint_max]
  refine ⟨fun ⟨hp, hlt⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hpos⟩ ↦ ⟨hp, fun _ ↦ ?_⟩⟩
  · simpa [leftProfile_max] using hlt ((isFerrersPoint_iff ν p).mp hp).1
  · rw [leftProfile_max]; exact hpos

/-- Finset of row indices `y ∈ [0, n]` appearing in column `x` of `weightFerrersFinset ν w`. -/
def colRowFinset {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 0 n).filter fun y ↦ (x, y) ∈ weightFerrersFinset ν w

/-- Definitional expansion of `colRowFinset`. -/
theorem colRowFinset_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (x : ℕ) :
    colRowFinset ν w x = (Finset.Icc 0 n).filter fun y ↦ (x, y) ∈ weightFerrersFinset ν w := rfl

/-- Membership characterization for `colRowFinset ν w x`. -/
@[simp, grind =] theorem mem_colRowFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {x y : ℕ} :
    y ∈ colRowFinset ν w x ↔ IsWeightFerrersPoint ν w (x, y) := by
  rw [colRowFinset_def, mem_filter, mem_Icc, mem_weightFerrersFinset]
  exact ⟨fun h ↦ h.2, fun hp ↦ ⟨⟨Nat.zero_le _, ((isWeightFerrersPoint_iff ν w _).mp hp).1⟩, hp⟩⟩

/-- `colRowFinset ν w x` is upward closed inside `[0, n]`. -/
theorem colRowFinset_upward_closed {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {x y₁ y₂ : ℕ} (hy₁ : y₁ ∈ colRowFinset ν w x) (hle : y₁ ≤ y₂) (hy₂ : y₂ ≤ n) :
    y₂ ∈ colRowFinset ν w x := by
  rw [mem_colRowFinset, isWeightFerrersPoint_iff] at hy₁ ⊢
  rcases hy₁ with ⟨_, hlo, hhi⟩
  exact ⟨hy₂, (antitone_leftProfile ν w (Fin.le_def.mpr hle)).trans hlo,
    hhi.trans (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.add_le_add_right hle 1))⟩

/-- For `x ≤ NuPath.eastCount ν`, the top row `n` belongs to `colRowFinset ν w x`. -/
theorem last_mem_colRowFinset {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) {x : ℕ}
    (hx : x ≤ NuPath.eastCount ν) : n ∈ colRowFinset ν w x := by
  rw [mem_colRowFinset, isWeightFerrersPoint_iff]
  refine ⟨le_rfl, ?_,
    by rw [prefixSum_last_eq_eastCount]; exact hx.trans (eastCount_le_checkNu ν w)⟩
  rw [show (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n from rfl, leftProfile_last]
  exact Nat.zero_le _

/-- For `x ≤ NuPath.eastCount ν`, `colRowFinset ν w x` is nonempty. -/
theorem colRowFinset_nonempty {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) {x : ℕ}
    (hx : x ≤ NuPath.eastCount ν) : (colRowFinset ν w x).Nonempty :=
  ⟨n, last_mem_colRowFinset ν w hx⟩

/-- Finset of relevant row indices `y ∈ [0, n]` in column `x` of `weightFerrersFinset ν w`. -/
def relColRowFinset {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 0 n).filter fun y ↦ IsRelevantPoint ν w (x, y)

/-- Definitional expansion of `relColRowFinset`. -/
theorem relColRowFinset_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (x : ℕ) :
    relColRowFinset ν w x = (Finset.Icc 0 n).filter fun y ↦ IsRelevantPoint ν w (x, y) := rfl

/-- Membership characterization for `relColRowFinset ν w x`. -/
@[simp, grind =] theorem mem_relColRowFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {x y : ℕ} : y ∈ relColRowFinset ν w x ↔ IsRelevantPoint ν w (x, y) := by
  rw [relColRowFinset_def, mem_filter, mem_Icc]
  exact ⟨fun h ↦ h.2, fun hp ↦ ⟨⟨Nat.zero_le _, ((isWeightFerrersPoint_iff ν w _).mp hp.1).1⟩, hp⟩⟩

/-- Every relevant row in column `x` belongs to `colRowFinset ν w x`. -/
theorem relColRowFinset_subset_colRowFinset {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x : ℕ) : relColRowFinset ν w x ⊆ colRowFinset ν w x := fun _ hy ↦
  mem_colRowFinset.mpr (mem_relColRowFinset.mp hy).1

/-- `relColRowFinset ν w x` is upward closed inside `[0, n]`. -/
theorem relColRowFinset_upward_closed {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {x y₁ y₂ : ℕ} (hy₁ : y₁ ∈ relColRowFinset ν w x) (hle : y₁ ≤ y₂) (hy₂ : y₂ ≤ n) :
    y₂ ∈ relColRowFinset ν w x := by
  rw [mem_relColRowFinset, isRelevantPoint_iff] at hy₁ ⊢
  refine ⟨mem_colRowFinset.mp (colRowFinset_upward_closed
    (mem_colRowFinset.mpr hy₁.1) hle hy₂), fun _ ↦ ?_⟩
  exact lt_of_le_of_lt (antitone_leftProfile ν w (Fin.le_def.mpr hle))
    (hy₁.2 ((isWeightFerrersPoint_iff ν w _).mp hy₁.1).1)

/-- For `1 ≤ x ≤ NuPath.eastCount ν`, the top row `n` belongs to `relColRowFinset ν w x`. -/
theorem last_mem_relColRowFinset {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ NuPath.eastCount ν) : n ∈ relColRowFinset ν w x := by
  rw [mem_relColRowFinset, isRelevantPoint_iff]
  refine ⟨mem_colRowFinset.mp (last_mem_colRowFinset ν w hx2), fun _ ↦ ?_⟩
  rw [show (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n from rfl, leftProfile_last]
  exact hx1

/-- For `1 ≤ x ≤ NuPath.eastCount ν`, `relColRowFinset ν w x` is nonempty. -/
theorem relColRowFinset_nonempty {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ NuPath.eastCount ν) : (relColRowFinset ν w x).Nonempty :=
  ⟨n, last_mem_relColRowFinset ν w hx1 hx2⟩

/-- Column `0` contains no relevant points. -/
@[simp, grind =] theorem relColRowFinset_zero {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    relColRowFinset ν w 0 = ∅ := by
  ext y; simp only [mem_relColRowFinset, isRelevantPoint_iff, isWeightFerrersPoint_iff,
    notMem_empty, iff_false, not_and]
  rintro ⟨h, _, _⟩ hlt; exact absurd (hlt h) (Nat.not_lt_zero _)

end RelevantPoints

/-! ### Column Order and Reduced Column Order -/

section ColumnOrdering

/-- Strict total order on columns `Fin (NuPath.eastCount ν + 1)` sorting by column length in
`weightFerrersFinset ν w` ascending, breaking ties right-to-left (`y.1 < x.1`). -/
def colLT {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x y : Fin (NuPath.eastCount ν + 1)) : Prop :=
  (colRowFinset ν w x.1).card < (colRowFinset ν w y.1).card ∨
    ((colRowFinset ν w x.1).card = (colRowFinset ν w y.1).card ∧ y.1 < x.1)

/-- Computable decidability of `colLT ν w`. -/
instance instDecidableRelColLT {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    DecidableRel (colLT ν w) := fun x y ↦ inferInstanceAs (Decidable
  ((colRowFinset ν w x.1).card < (colRowFinset ν w y.1).card ∨
    ((colRowFinset ν w x.1).card = (colRowFinset ν w y.1).card ∧ y.1 < x.1)))

/-- Definitional expansion of `colLT`. -/
theorem colLT_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) : colLT ν w = fun x y ↦
    (colRowFinset ν w x.1).card < (colRowFinset ν w y.1).card ∨
      ((colRowFinset ν w x.1).card = (colRowFinset ν w y.1).card ∧ y.1 < x.1) := rfl

/-- Characterization of `colLT ν w x y`. -/
@[simp, grind =] theorem colLT_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x y : Fin (NuPath.eastCount ν + 1)) : colLT ν w x y ↔
      (colRowFinset ν w x.1).card < (colRowFinset ν w y.1).card ∨
        ((colRowFinset ν w x.1).card = (colRowFinset ν w y.1).card ∧ y.1 < x.1) := Iff.rfl

/-- Irreflexivity of `colLT ν w`. -/
theorem colLT_irrefl {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x : Fin (NuPath.eastCount ν + 1)) : ¬ colLT ν w x x := by rw [colLT_iff]; omega

/-- Transitivity of `colLT ν w`. -/
theorem colLT_trans {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    {x y z : Fin (NuPath.eastCount ν + 1)} (hxy : colLT ν w x y) (hyz : colLT ν w y z) :
    colLT ν w x z := by rw [colLT_iff] at hxy hyz ⊢; omega

/-- Trichotomy of `colLT ν w`. -/
theorem colLT_trichotomous {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x y : Fin (NuPath.eastCount ν + 1)) : colLT ν w x y ∨ x = y ∨ colLT ν w y x := by
  rw [colLT_iff, colLT_iff]
  rcases lt_trichotomy (colRowFinset ν w x.1).card (colRowFinset ν w y.1).card with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy y.1 x.1 with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h, h1⟩)
    · exact Or.inr (Or.inl (Fin.ext h1.symm))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h1⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Fewer than `NuPath.eastCount ν + 1` columns precede any `x` under `colLT ν w`. -/
theorem card_filter_colLT_lt {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x : Fin (NuPath.eastCount ν + 1)) :
    (Finset.univ.filter fun y : Fin (NuPath.eastCount ν + 1) ↦ colLT ν w y x).card <
      NuPath.eastCount ν + 1 := strictOrderRank_lt (colLT ν w) (colLT_irrefl ν w) x

/-- Every rank `i` is achieved by some column under `colLT ν w`. -/
theorem exists_card_filter_colLT {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (i : Fin (NuPath.eastCount ν + 1)) :
    (Finset.univ.filter fun x : Fin (NuPath.eastCount ν + 1) ↦
      (Finset.univ.filter fun y ↦ colLT ν w y x).card = i.1).Nonempty :=
  strictOrderRank_exists (colLT ν w) (colLT_irrefl ν w) (colLT_trans ν w) (colLT_trichotomous ν w) i

/-- Rank under `colLT ν w` is injective. -/
theorem colLT_rank_inj {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    Function.Injective (fun x : Fin (NuPath.eastCount ν + 1) ↦
      (⟨(Finset.univ.filter fun y ↦ colLT ν w y x).card, card_filter_colLT_lt ν w x⟩ :
        Fin (NuPath.eastCount ν + 1))) :=
  strictOrderRank_inj (colLT ν w) (colLT_irrefl ν w) (colLT_trans ν w) (colLT_trichotomous ν w)

/-- Rank equivalence sorting `Fin (NuPath.eastCount ν + 1)` by `colLT ν w`. -/
def colOrderEquiv {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    Fin (NuPath.eastCount ν + 1) ≃ Fin (NuPath.eastCount ν + 1) where
  toFun i := (Finset.univ.filter fun x ↦
    (Finset.univ.filter fun y ↦ colLT ν w y x).card = i.1).min' (exists_card_filter_colLT ν w i)
  invFun x := ⟨(Finset.univ.filter fun y ↦ colLT ν w y x).card, card_filter_colLT_lt ν w x⟩
  left_inv i := Fin.ext (mem_filter.mp (Finset.min'_mem _ (exists_card_filter_colLT ν w i))).2
  right_inv x := colLT_rank_inj ν w (Fin.ext (mem_filter.mp
    (Finset.min'_mem _ (exists_card_filter_colLT ν w ⟨_, card_filter_colLT_lt ν w x⟩))).2)

/-- Column ordering $j_0 \prec_\delta j_1 \prec_\delta \cdots \prec_\delta j_m$ of
`weightFerrersFinset ν w`. -/
def colOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (i : Fin (NuPath.eastCount ν + 1)) : Fin (NuPath.eastCount ν + 1) := colOrderEquiv ν w i

/-- Definitional expansion of `colOrder`. -/
theorem colOrder_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    colOrder ν w = colOrderEquiv ν w := rfl

/-- Evaluation of `colOrderEquiv ν w`. -/
@[simp, grind =] theorem colOrderEquiv_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (i : Fin (NuPath.eastCount ν + 1)) : colOrderEquiv ν w i = colOrder ν w i := rfl

/-- `colOrder ν w` is injective. -/
theorem colOrder_injective {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    Function.Injective (colOrder ν w) := (colOrderEquiv ν w).injective

/-- `colOrder ν w` is bijective. -/
theorem colOrder_bijective {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    Function.Bijective (colOrder ν w) := (colOrderEquiv ν w).bijective

/-- `colOrder ν w` satisfies `i₁ < i₂ ↔ colLT ν w (colOrder ν w i₁) (colOrder ν w i₂)`. -/
theorem colOrder_lt_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (i₁ i₂ : Fin (NuPath.eastCount ν + 1)) :
    i₁ < i₂ ↔ colLT ν w (colOrder ν w i₁) (colOrder ν w i₂) :=
  strictOrderRank_lt_iff (colLT ν w) (colLT_irrefl ν w) (colLT_trans ν w)
    (colLT_trichotomous ν w) (colOrderEquiv ν w) (fun _ ↦ rfl) i₁ i₂

/-- Uniqueness of `colOrder ν w`: any strictly `colLT`-increasing map equals `colOrder ν w`. -/
theorem colOrder_eq_of_strictMono {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (f : Fin (NuPath.eastCount ν + 1) → Fin (NuPath.eastCount ν + 1))
    (hf : ∀ i₁ i₂, i₁ < i₂ → colLT ν w (f i₁) (f i₂)) (i : Fin (NuPath.eastCount ν + 1)) :
    colOrder ν w i = f i :=
  strictOrderRank_eq_of_strictMono (colLT ν w) (colLT_irrefl ν w) (colLT_trans ν w)
    (colOrderEquiv ν w) (fun _ ↦ rfl) f hf i

/-- At $\delta^{\max} = \mathrm{fun}\,k \mapsto \nu\,k.\mathrm{succ}$, `colOrder` reverses indices
(`Fin.rev i`). -/
@[simp, grind =] theorem colOrder_max {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (i : Fin (NuPath.eastCount ν + 1)) : colOrder ν (fun k ↦ ν k.succ) i = Fin.rev i := by
  refine colOrder_eq_of_strictMono ν (fun k ↦ ν k.succ) Fin.rev (fun i₁ i₂ h ↦ ?_) i
  have hrev : (Fin.rev i₂).1 < (Fin.rev i₁).1 := Fin.rev_lt_rev.mpr h
  have hsub : colRowFinset ν (fun k ↦ ν k.succ) (Fin.rev i₁).1 ⊆
      colRowFinset ν (fun k ↦ ν k.succ) (Fin.rev i₂).1 := fun y hy ↦ by
    rw [mem_colRowFinset, isWeightFerrersPoint_max, isFerrersPoint_iff] at hy ⊢
    exact ⟨hy.1, hrev.le.trans hy.2⟩
  exact (eq_or_lt_of_le (Finset.card_le_card hsub)).elim
    (fun heq ↦ (colLT_iff _ _ _ _).mpr (Or.inr ⟨heq, hrev⟩))
    (fun hlt ↦ (colLT_iff _ _ _ _).mpr (Or.inl hlt))

/-- Strict total order on reduced columns `Fin (NuPath.eastCount ν)` (`x ↦ x.1 + 1`) sorting by
relevant column length ascending, breaking ties right-to-left (`y.1 < x.1`). -/
def relLT {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x y : Fin (NuPath.eastCount ν)) : Prop :=
  (relColRowFinset ν w (x.1 + 1)).card < (relColRowFinset ν w (y.1 + 1)).card ∨
    ((relColRowFinset ν w (x.1 + 1)).card = (relColRowFinset ν w (y.1 + 1)).card ∧ y.1 < x.1)

/-- Computable decidability of `relLT ν w`. -/
instance instDecidableRelRelLT {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    DecidableRel (relLT ν w) := fun x y ↦ inferInstanceAs (Decidable
  ((relColRowFinset ν w (x.1 + 1)).card < (relColRowFinset ν w (y.1 + 1)).card ∨
    ((relColRowFinset ν w (x.1 + 1)).card = (relColRowFinset ν w (y.1 + 1)).card ∧ y.1 < x.1)))

/-- Definitional expansion of `relLT`. -/
theorem relLT_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) : relLT ν w = fun x y ↦
    (relColRowFinset ν w (x.1 + 1)).card < (relColRowFinset ν w (y.1 + 1)).card ∨
      ((relColRowFinset ν w (x.1 + 1)).card = (relColRowFinset ν w (y.1 + 1)).card ∧ y.1 < x.1) :=
  rfl

/-- Characterization of `relLT ν w x y`. -/
@[simp, grind =] theorem relLT_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x y : Fin (NuPath.eastCount ν)) : relLT ν w x y ↔
      (relColRowFinset ν w (x.1 + 1)).card < (relColRowFinset ν w (y.1 + 1)).card ∨
        ((relColRowFinset ν w (x.1 + 1)).card = (relColRowFinset ν w (y.1 + 1)).card ∧ y.1 < x.1) :=
  Iff.rfl

/-- Irreflexivity of `relLT ν w`. -/
theorem relLT_irrefl {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x : Fin (NuPath.eastCount ν)) : ¬ relLT ν w x x := by rw [relLT_iff]; omega

/-- Transitivity of `relLT ν w`. -/
theorem relLT_trans {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    {x y z : Fin (NuPath.eastCount ν)} (hxy : relLT ν w x y) (hyz : relLT ν w y z) :
    relLT ν w x z := by rw [relLT_iff] at hxy hyz ⊢; omega

/-- Trichotomy of `relLT ν w`. -/
theorem relLT_trichotomous {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x y : Fin (NuPath.eastCount ν)) : relLT ν w x y ∨ x = y ∨ relLT ν w y x := by
  rw [relLT_iff, relLT_iff]
  rcases lt_trichotomy (relColRowFinset ν w (x.1 + 1)).card
      (relColRowFinset ν w (y.1 + 1)).card with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy y.1 x.1 with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h, h1⟩)
    · exact Or.inr (Or.inl (Fin.ext h1.symm))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h1⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Fewer than `NuPath.eastCount ν` reduced columns precede any `x` under `relLT ν w`. -/
theorem card_filter_relLT_lt {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (x : Fin (NuPath.eastCount ν)) :
    (Finset.univ.filter fun y : Fin (NuPath.eastCount ν) ↦ relLT ν w y x).card <
      NuPath.eastCount ν := strictOrderRank_lt (relLT ν w) (relLT_irrefl ν w) x

/-- Every rank `i` is achieved by some reduced column under `relLT ν w`. -/
theorem exists_card_filter_relLT {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (i : Fin (NuPath.eastCount ν)) :
    (Finset.univ.filter fun x : Fin (NuPath.eastCount ν) ↦
      (Finset.univ.filter fun y ↦ relLT ν w y x).card = i.1).Nonempty :=
  strictOrderRank_exists (relLT ν w) (relLT_irrefl ν w) (relLT_trans ν w) (relLT_trichotomous ν w) i

/-- Rank under `relLT ν w` is injective. -/
theorem relLT_rank_inj {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    Function.Injective (fun x : Fin (NuPath.eastCount ν) ↦
      (⟨(Finset.univ.filter fun y ↦ relLT ν w y x).card, card_filter_relLT_lt ν w x⟩ :
        Fin (NuPath.eastCount ν))) :=
  strictOrderRank_inj (relLT ν w) (relLT_irrefl ν w) (relLT_trans ν w) (relLT_trichotomous ν w)

/-- Reduced column ordering $\bar{j}_0 \prec_\delta \bar{j}_1 \prec_\delta \cdots \prec_\delta
\bar{j}_{m-1}$ as an equivalence on `Fin (NuPath.eastCount ν)` (`x ↦ x.1 + 1`). -/
def reducedColOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    Fin (NuPath.eastCount ν) ≃ Fin (NuPath.eastCount ν) where
  toFun i := (Finset.univ.filter fun x ↦
    (Finset.univ.filter fun y ↦ relLT ν w y x).card = i.1).min' (exists_card_filter_relLT ν w i)
  invFun x := ⟨(Finset.univ.filter fun y ↦ relLT ν w y x).card, card_filter_relLT_lt ν w x⟩
  left_inv i := Fin.ext (mem_filter.mp (Finset.min'_mem _ (exists_card_filter_relLT ν w i))).2
  right_inv x := relLT_rank_inj ν w (Fin.ext (mem_filter.mp
    (Finset.min'_mem _ (exists_card_filter_relLT ν w ⟨_, card_filter_relLT_lt ν w x⟩))).2)

/-- `reducedColOrder ν w` satisfies
`i₁ < i₂ ↔ relLT ν w (reducedColOrder ν w i₁) (reducedColOrder ν w i₂)`. -/
theorem reducedColOrder_lt_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (i₁ i₂ : Fin (NuPath.eastCount ν)) :
    i₁ < i₂ ↔ relLT ν w (reducedColOrder ν w i₁) (reducedColOrder ν w i₂) :=
  strictOrderRank_lt_iff (relLT ν w) (relLT_irrefl ν w) (relLT_trans ν w)
    (relLT_trichotomous ν w) (reducedColOrder ν w) (fun _ ↦ rfl) i₁ i₂

/-- Uniqueness of `reducedColOrder ν w`: any strictly `relLT`-increasing map equals it. -/
theorem reducedColOrder_eq_of_strictMono {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (f : Fin (NuPath.eastCount ν) → Fin (NuPath.eastCount ν))
    (hf : ∀ i₁ i₂, i₁ < i₂ → relLT ν w (f i₁) (f i₂)) (i : Fin (NuPath.eastCount ν)) :
    reducedColOrder ν w i = f i :=
  strictOrderRank_eq_of_strictMono (relLT ν w) (relLT_irrefl ν w) (relLT_trans ν w)
    (reducedColOrder ν w) (fun _ ↦ rfl) f hf i

/-- At $\delta^{\max} = \mathrm{fun}\,k \mapsto \nu\,k.\mathrm{succ}$, `reducedColOrder` reverses
indices (`Fin.rev i`). -/
@[simp, grind =] theorem reducedColOrder_max {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (i : Fin (NuPath.eastCount ν)) :
    reducedColOrder ν (fun k ↦ ν k.succ) i = Fin.rev i := by
  refine reducedColOrder_eq_of_strictMono ν (fun k ↦ ν k.succ) Fin.rev (fun i₁ i₂ h ↦ ?_) i
  have hrev : (Fin.rev i₂).1 < (Fin.rev i₁).1 := Fin.rev_lt_rev.mpr h
  have hsub : relColRowFinset ν (fun k ↦ ν k.succ) ((Fin.rev i₁).1 + 1) ⊆
      relColRowFinset ν (fun k ↦ ν k.succ) ((Fin.rev i₂).1 + 1) := fun y hy ↦ by
    rw [mem_relColRowFinset, isRelevantPoint_max, isFerrersPoint_iff] at hy ⊢
    exact ⟨⟨hy.1.1, (Nat.add_le_add_right hrev.le 1).trans hy.1.2⟩, Nat.succ_pos _⟩
  exact (eq_or_lt_of_le (Finset.card_le_card hsub)).elim
    (fun heq ↦ (relLT_iff _ _ _ _).mpr (Or.inr ⟨heq, hrev⟩))
    (fun hlt ↦ (relLT_iff _ _ _ _).mpr (Or.inl hlt))

end ColumnOrdering

/-! ### Ordered and Reduced Column Vectors of $(\delta, \nu)$-Trees -/

section WeightTreeColumns

namespace WeightNuTree

/-- Set of nodes of `T` in the `i`-th ordered column `(colOrder ν w i).1`. -/
def orderedColFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) : Finset (ℕ × ℕ) :=
  T.nodes.filter fun p ↦ p.1 = (colOrder ν w i).1

/-- Definitional expansion of `WeightNuTree.orderedColFinset`. -/
theorem orderedColFinset_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) :
    T.orderedColFinset i = T.nodes.filter fun p ↦ p.1 = (colOrder ν w i).1 := rfl

/-- Membership characterization for `WeightNuTree.orderedColFinset`. -/
@[simp, grind =] theorem mem_orderedColFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1))
    (p : ℕ × ℕ) : p ∈ T.orderedColFinset i ↔ p ∈ T.nodes ∧ p.1 = (colOrder ν w i).1 := by
  rw [orderedColFinset_def, mem_filter]

/-- Every ordered column of a `WeightNuTree` is nonempty. -/
theorem orderedColFinset_nonempty {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) :
    (T.orderedColFinset i).Nonempty := by
  have hcol : T.orderedColFinset i = T.colFinset (Fin.rev (colOrder ν w i)) := by
    ext p; rw [mem_orderedColFinset, colFinset_def, mem_filter, Fin.val_rev]
    have hlt := (colOrder ν w i).isLt
    exact ⟨fun ⟨hp, h1⟩ ↦ ⟨hp, by omega⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, by omega⟩⟩
  rw [hcol]; exact T.colFinset_nonempty _

/-- Ordered column vector entry `c_i(T) = |orderedColFinset i| - 1` of a $(\delta, \nu)$-tree. -/
def orderedColCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) : ℕ :=
  (T.orderedColFinset i).card - 1

/-- Definitional expansion of `WeightNuTree.orderedColCount`. -/
theorem orderedColCount_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) :
    T.orderedColCount i = (T.orderedColFinset i).card - 1 := rfl

/-- Cardinality of `T.orderedColFinset i` equals `T.orderedColCount i + 1`. -/
theorem card_orderedColFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) :
    (T.orderedColFinset i).card = T.orderedColCount i + 1 := by
  have hpos := (T.orderedColFinset_nonempty i).card_pos; rw [orderedColCount_def]; omega

/-- The ordered column counts of any `WeightNuTree ν w hw` sum to `n`. -/
theorem sum_orderedColCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    ∑ i : Fin (NuPath.eastCount ν + 1), T.orderedColCount i = n := by
  let e := (colOrderEquiv ν w).trans Fin.revPerm
  have hcc : ∀ i, T.orderedColCount i = T.colCount (e i) := fun i ↦ by
    rw [orderedColCount_def, colCount_def]; congr 2; ext p
    rw [mem_orderedColFinset, colFinset_def, mem_filter]
    have hval : (e i).1 = NuPath.eastCount ν - (colOrder ν w i).1 := by
      simp [e, Fin.revPerm_apply, Fin.val_rev]
    have hlt := (colOrder ν w i).isLt
    rw [hval]; exact ⟨fun ⟨hp, h1⟩ ↦ ⟨hp, by omega⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, by omega⟩⟩
  simp_rw [hcc]; exact (e.sum_comp T.colCount).trans T.sum_colCount

/-- At $\delta^{\max} = \mathrm{fun}\,i \mapsto \nu\,i.\mathrm{succ}$, `T.orderedColCount i` agrees
with `T.toNuTree.reverseTree.rowCount` at index `i`. -/
theorem orderedColCount_max {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {hw : IsIncrementVec ν (fun i ↦ ν i.succ)} (T : WeightNuTree ν (fun i ↦ ν i.succ) hw)
    (i : Fin (NuPath.eastCount ν + 1)) :
    T.orderedColCount i = T.toNuTree.reverseTree.rowCount
      (Fin.cast (congrArg (· + 1)
        ((eastCount_checkNu hw).symm.trans (NuPath.eastCount_def _))) i) := by
  let ic := Fin.cast (congrArg (· + 1) (eastCount_checkNu hw).symm) i
  have hcol : T.orderedColFinset i = T.toNuTree.colFinset ic := by
    ext p; rw [mem_orderedColFinset, NuTree.colFinset_def, mem_filter, nodes_toNuTree,
      colOrder_max, Fin.val_rev, show ic.1 = i.1 from Fin.val_cast _ _, eastCount_checkNu hw]
    have hi' := i.isLt; exact ⟨fun ⟨hp, h1⟩ ↦ ⟨hp, by omega⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, by omega⟩⟩
  rw [orderedColCount_def, hcol, ← NuTree.colCount_def,
    ← (NuTree.row_reverseTree_eq_col T.toNuTree ic).2]; rfl

/-- Set of relevant nodes of `T` in the `i`-th reduced column `(reducedColOrder ν w i).1 + 1`. -/
def reducedColFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν)) : Finset (ℕ × ℕ) :=
  T.nodes.filter fun p ↦ p.1 = (reducedColOrder ν w i).1 + 1 ∧ IsRelevantPoint ν w p

/-- Definitional expansion of `WeightNuTree.reducedColFinset`. -/
theorem reducedColFinset_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν)) :
    T.reducedColFinset i =
      T.nodes.filter fun p ↦ p.1 = (reducedColOrder ν w i).1 + 1 ∧ IsRelevantPoint ν w p := rfl

/-- Membership characterization for `WeightNuTree.reducedColFinset`. -/
@[simp, grind =] theorem mem_reducedColFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν))
    (p : ℕ × ℕ) : p ∈ T.reducedColFinset i ↔
      p ∈ T.nodes ∧ p.1 = (reducedColOrder ν w i).1 + 1 ∧ IsRelevantPoint ν w p := by
  rw [reducedColFinset_def, mem_filter]

/-- Every reduced column of a `WeightNuTree` is nonempty. -/
theorem reducedColFinset_nonempty {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν)) :
    (T.reducedColFinset i).Nonempty := by
  let x := reducedColOrder ν w i
  let xc := x.cast (eastCount_checkNu hw).symm
  obtain ⟨hp_mem, q, hq_mem, hqy, hqx⟩ :=
    (T.toNuTree.heightVec_eq_iff xc (T.toNuTree.heightVec xc)).mp rfl
  rw [nodes_toNuTree] at hp_mem hq_mem
  have hp_wf :=
    Papers.arxiv_2305_02250.mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hp_mem)
  rcases (isWeightFerrersPoint_iff ν w q).mp
      (Papers.arxiv_2305_02250.mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hq_mem)) with
    ⟨hq2, hqlo, _⟩
  refine ⟨(x.1 + 1, T.toNuTree.heightVec xc), (T.mem_reducedColFinset i _).mpr
    ⟨hp_mem, rfl, (isRelevantPoint_iff ν w _).mpr ⟨hp_wf, fun h2 ↦ ?_⟩⟩⟩
  rw [show (⟨(x.1 + 1, T.toNuTree.heightVec xc).2, Nat.lt_succ_of_le h2⟩ : Fin (n + 1)) =
    ⟨q.2, Nat.lt_succ_of_le hq2⟩ from Fin.ext hqy.symm]
  exact hqlo.trans_lt hqx

/-- Reduced column vector entry $\bar{c}_i(T) = |\mathrm{reducedColFinset}\,i| - 1$. -/
def reducedColCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν)) : ℕ :=
  (T.reducedColFinset i).card - 1

/-- Definitional expansion of `WeightNuTree.reducedColCount`. -/
theorem reducedColCount_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν)) :
    T.reducedColCount i = (T.reducedColFinset i).card - 1 := rfl

/-- Cardinality of `T.reducedColFinset i` equals `T.reducedColCount i + 1`. -/
theorem card_reducedColFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν)) :
    (T.reducedColFinset i).card = T.reducedColCount i + 1 := by
  have hpos := (T.reducedColFinset_nonempty i).card_pos; rw [reducedColCount_def]; omega

/-- The sum of the reduced column counts of any `WeightNuTree ν w hw` is at most `n`. -/
theorem sum_reducedColCount_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    ∑ i : Fin (NuPath.eastCount ν), T.reducedColCount i ≤ n := by
  let f : Fin (NuPath.eastCount ν) → Fin (NuPath.eastCount ν + 1) := fun i ↦
    (colOrderEquiv ν w).symm ⟨(reducedColOrder ν w i).1 + 1,
      Nat.succ_lt_succ (reducedColOrder ν w i).isLt⟩
  have hinj : Function.Injective f := fun i₁ i₂ h ↦ by
    dsimp only [f] at h
    have hval := congrArg Fin.val ((colOrderEquiv ν w).symm.injective h); dsimp only at hval
    exact (reducedColOrder ν w).injective (Fin.ext (by omega))
  have hle : ∀ i, T.reducedColCount i ≤ T.orderedColCount (f i) := fun i ↦ by
    rw [reducedColCount_def, orderedColCount_def]
    refine Nat.sub_le_sub_right (Finset.card_le_card fun p hp ↦ ?_) 1
    rw [mem_reducedColFinset] at hp; rw [mem_orderedColFinset]
    exact ⟨hp.1, by rw [← colOrderEquiv_apply, Equiv.apply_symm_apply]; exact hp.2.1⟩
  calc ∑ i : Fin (NuPath.eastCount ν), T.reducedColCount i
    _ ≤ ∑ i : Fin (NuPath.eastCount ν), T.orderedColCount (f i) :=
        Finset.sum_le_sum fun i _ ↦ hle i
    _ = ∑ j ∈ Finset.univ.image f, T.orderedColCount j :=
        (Finset.sum_image (f := T.orderedColCount) (g := f) fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑ j : Fin (NuPath.eastCount ν + 1), T.orderedColCount j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    _ = n := T.sum_orderedColCount

/-- At $\delta^{\max} = \mathrm{fun}\,i \mapsto \nu\,i.\mathrm{succ}$, `T.reducedColCount i` agrees
with `T.toNuTree.reverseTree.rowCount` at index `i.castSucc`. -/
theorem reducedColCount_max {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {hw : IsIncrementVec ν (fun i ↦ ν i.succ)} (T : WeightNuTree ν (fun i ↦ ν i.succ) hw)
    (i : Fin (NuPath.eastCount ν)) :
    T.reducedColCount i = T.toNuTree.reverseTree.rowCount
      (Fin.cast (congrArg (· + 1)
        ((eastCount_checkNu hw).symm.trans (NuPath.eastCount_def _))) i.castSucc) := by
  have hcol : T.reducedColFinset i = T.orderedColFinset i.castSucc := by
    ext p; rw [mem_reducedColFinset, mem_orderedColFinset, reducedColOrder_max, colOrder_max,
      Fin.val_rev, Fin.val_rev, Fin.val_castSucc]
    have hi := i.isLt
    rw [show (NuPath.eastCount ν - (i.1 + 1)) + 1 = NuPath.eastCount ν + 1 - (i.1 + 1) by omega]
    refine ⟨fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩, fun ⟨hp, h1⟩ ↦ ⟨hp, h1, (isRelevantPoint_max ν p).mpr
      ⟨(isWeightFerrersPoint_max ν p).mp
        (Papers.arxiv_2305_02250.mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hp)),
          by omega⟩⟩⟩
  rw [reducedColCount_def, hcol, ← orderedColCount_def, orderedColCount_max]

/-- Number of nodes of `T` in column `x.1`. -/
def colCountForCol {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1)) : ℕ :=
  (T.nodes.filter fun p ↦ p.1 = x.1).card

/-- Definitional expansion of `WeightNuTree.colCountForCol`. -/
theorem colCountForCol_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1)) :
    T.colCountForCol x = (T.nodes.filter fun p ↦ p.1 = x.1).card := rfl

/-- `T.colCountForCol` determines and is determined by `T.orderedColCount` via `colOrderEquiv`. -/
theorem colCountForCol_eq_orderedColCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν + 1)) :
    T.colCountForCol x = T.orderedColCount ((colOrderEquiv ν w).symm x) + 1 := by
  rw [colCountForCol_def, ← T.card_orderedColFinset ((colOrderEquiv ν w).symm x),
    orderedColFinset_def]
  congr 2; ext p; simp only [← colOrderEquiv_apply, Equiv.apply_symm_apply]

/-- Number of relevant nodes of `T` in column `x.1 + 1`. -/
def relCountForCol {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν)) : ℕ :=
  (T.nodes.filter fun p ↦ p.1 = x.1 + 1 ∧ IsRelevantPoint ν w p).card

/-- Definitional expansion of `WeightNuTree.relCountForCol`. -/
theorem relCountForCol_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν)) :
    T.relCountForCol x = (T.nodes.filter fun p ↦ p.1 = x.1 + 1 ∧ IsRelevantPoint ν w p).card := rfl

/-- `T.relCountForCol` determines and is determined by `T.reducedColCount`. -/
theorem relCountForCol_eq_reducedColCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν)) :
    T.relCountForCol x = T.reducedColCount ((reducedColOrder ν w).symm x) + 1 := by
  rw [relCountForCol_def, ← T.card_reducedColFinset ((reducedColOrder ν w).symm x),
    reducedColFinset_def]
  congr 2; ext p; simp only [Equiv.apply_symm_apply]

end WeightNuTree

end WeightTreeColumns

/-! ### Single-Unit Increment Decrement Column-Shift Geometry -/

section UnitDecrementShift

/-- Subtracting `1` from entry `a` of a valid increment vector preserves `IsIncrementVec`. -/
theorem IsIncrementVec.update_sub_one {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) :
    IsIncrementVec ν (Function.update w a (w a - 1)) := fun i ↦ by
  by_cases hia : i = a
  · subst hia; rw [Function.update_self]; exact (Nat.sub_le _ _).trans (hw i)
  · rw [Function.update_of_ne hia]; exact hw i

/-- Decrementing `w a` by `1` (when `1 ≤ w a`) shifts `leftProfile ν w y` up by `+1` on rows
`y.1 ≤ a.1` and leaves rows `a.1 < y.1` unchanged. -/
theorem leftProfile_update_sub_one {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (y : Fin (n + 1)) :
    leftProfile ν (Function.update w a (w a - 1)) y =
      if y.1 ≤ a.1 then leftProfile ν w y + 1 else leftProfile ν w y := by
  rw [leftProfile_apply, leftProfile_apply]
  have hterm : ∀ k : Fin n, ν k.succ - Function.update w a (w a - 1) k =
      (ν k.succ - w k) + if k = a then 1 else 0 := fun k ↦ by
    by_cases hka : k = a
    · subst hka; rw [Function.update_self, ite_eq_left rfl]; have := hw k; omega
    · rw [Function.update_of_ne hka, ite_eq_right hka, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and]; split_ifs <;> omega

/-- Decrementing `w a` by `1` (when `1 ≤ w a`) shifts `TauCeti.prefixSum (y.1 + 1) (checkNu ν w)`
up by `+1` on rows `y.1 ≤ a.1` and leaves rows `a.1 < y.1` unchanged. -/
theorem prefixSum_checkNu_update_sub_one {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (y : Fin (n + 1)) :
    TauCeti.prefixSum (y.1 + 1) (checkNu ν (Function.update w a (w a - 1))) =
      if y.1 ≤ a.1 then TauCeti.prefixSum (y.1 + 1) (checkNu ν w) + 1
      else TauCeti.prefixSum (y.1 + 1) (checkNu ν w) := by
  rw [prefixSum_checkNu_eq_add_leftProfile (hw.update_sub_one a) y,
    prefixSum_checkNu_eq_add_leftProfile hw y, leftProfile_update_sub_one hw a ha y]
  split_ifs <;> omega

/-- When `hw : IsIncrementVec ν w` and `1 ≤ w a`, the column index
`TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1` is at most `NuPath.eastCount ν`. -/
theorem prefixSum_checkNu_add_one_le_eastCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 ≤ NuPath.eastCount ν := by
  have hlt : a.1 + 1 < n + 1 := Nat.succ_lt_succ a.isLt
  have hstep : TauCeti.prefixSum (a.1 + 1 + 1) (checkNu ν w) =
      TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + w a := by
    rw [TauCeti.prefixSum_succ hlt (checkNu ν w),
      show (⟨a.1 + 1, hlt⟩ : Fin (n + 1)) = a.succ from rfl, checkNu_succ]
  have hmono : TauCeti.prefixSum (a.1 + 1 + 1) (checkNu ν w) ≤
      TauCeti.prefixSum (n + 1) (checkNu ν w) :=
    TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hlt
  rw [prefixSum_last_eq_eastCount, eastCount_checkNu hw] at hmono; omega

private lemma bounds_le_of_le_row {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) {y : ℕ} (hya : y ≤ a.1) (hyn : y ≤ n) :
    leftProfile ν w a.castSucc ≤ leftProfile ν w ⟨y, Nat.lt_succ_of_le hyn⟩ ∧
      TauCeti.prefixSum (y + 1) (checkNu ν w) ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
  ⟨antitone_leftProfile ν w (Fin.le_def.mpr hya),
    TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.add_le_add_right hya 1)⟩

private lemma bounds_of_gt_row {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) (ha : 1 ≤ w a) {y : ℕ} (hay : a.1 + 1 ≤ y) (hyn : y ≤ n) :
    leftProfile ν w ⟨y, Nat.lt_succ_of_le hyn⟩ ≤ leftProfile ν w a.castSucc ∧
      TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 ≤ TauCeti.prefixSum (y + 1) (checkNu ν w) := by
  have ha_step := leftProfile_castSucc ν w a
  have hanti : leftProfile ν w ⟨y, Nat.lt_succ_of_le hyn⟩ ≤ leftProfile ν w a.succ :=
    antitone_leftProfile ν w (Fin.le_def.mpr hay)
  have hlt : a.1 + 1 < n + 1 := Nat.succ_lt_succ a.isLt
  have hps_step : TauCeti.prefixSum (a.1 + 1 + 1) (checkNu ν w) =
      TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + w a := by
    rw [TauCeti.prefixSum_succ hlt (checkNu ν w),
      show (⟨a.1 + 1, hlt⟩ : Fin (n + 1)) = a.succ from rfl, checkNu_succ]
  have hps_mono : TauCeti.prefixSum (a.1 + 1 + 1) (checkNu ν w) ≤
      TauCeti.prefixSum (y + 1) (checkNu ν w) :=
    TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (Nat.add_le_add_right hay 1)
  omega

private lemma isRelevantPoint_mk_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {x y : ℕ} :
    IsRelevantPoint ν w (x, y) ↔ ∃ h : y ≤ n,
      leftProfile ν w ⟨y, Nat.lt_succ_of_le h⟩ < x ∧
        x ≤ TauCeti.prefixSum (y + 1) (checkNu ν w) := by
  rw [isRelevantPoint_iff, isWeightFerrersPoint_iff]; dsimp only
  exact ⟨fun ⟨⟨h, _, hhi⟩, hlt⟩ ↦ ⟨h, hlt h, hhi⟩,
    fun ⟨h, hlt, hhi⟩ ↦ ⟨⟨h, hlt.le, hhi⟩, fun _ ↦ hlt⟩⟩

/-- Column `v + 1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1` of `L_{w, ν}` consists of the
rows `Finset.Icc (a.1 + 1) n`. -/
theorem colRowFinset_succ_prefixSum_checkNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    colRowFinset ν w (TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1) =
      Finset.Icc (a.1 + 1) n := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  ext y; simp only [mem_colRowFinset, isWeightFerrersPoint_iff, mem_Icc]
  refine ⟨fun ⟨hyn, _, hhi⟩ ↦ ⟨?_, hyn⟩, fun ⟨hay, hyn⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hbd := (bounds_le_of_le_row (ν := ν) (w := w) a (Nat.lt_succ_iff.mp hlt) hyn).2; omega
  · obtain ⟨hlo, hhi⟩ := bounds_of_gt_row (ν := ν) a ha hay hyn
    exact ⟨hyn, hlo.trans (by omega), hhi⟩

/-- Column `v + 1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1` of `L_{w, ν}` has cardinality
`n - a.1`. -/
theorem card_colRowFinset_succ_prefixSum_checkNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    (colRowFinset ν w (TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1)).card = n - a.1 := by
  rw [colRowFinset_succ_prefixSum_checkNu hw a ha, Nat.card_Icc]; have := a.isLt; omega

/-- Every column `x` in `[leftProfile ν w a.castSucc, TauCeti.prefixSum (a.1 + 1) (checkNu ν w)]`
contains `Finset.Icc (a.1 + 1) n`. -/
theorem Icc_subset_colRowFinset_of_mem_Icc {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) (ha : 1 ≤ w a) {x : ℕ} (hux : leftProfile ν w a.castSucc ≤ x)
    (hxv : x ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) :
    Finset.Icc (a.1 + 1) n ⊆ colRowFinset ν w x := fun y hy ↦ by
  rcases mem_Icc.mp hy with ⟨hay, hyn⟩
  obtain ⟨hlo, hhi⟩ := bounds_of_gt_row (ν := ν) a ha hay hyn
  exact mem_colRowFinset.mpr ⟨hyn, hlo.trans hux, (by omega : x ≤ _ + 1).trans hhi⟩

/-- Every column `x` in `[leftProfile ν w a.castSucc, TauCeti.prefixSum (a.1 + 1) (checkNu ν w)]`
contains row `a.1`. -/
theorem mem_colRowFinset_of_mem_Icc {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) {x : ℕ} (hux : leftProfile ν w a.castSucc ≤ x)
    (hxv : x ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) : a.1 ∈ colRowFinset ν w x :=
  mem_colRowFinset.mpr ⟨a.isLt.le, hux, hxv⟩

/-- Every column `x` in `[leftProfile ν w a.castSucc, TauCeti.prefixSum (a.1 + 1) (checkNu ν w)]`
has length strictly greater than `n - a.1`. -/
theorem lt_card_colRowFinset_of_mem_Icc {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) (ha : 1 ≤ w a) {x : ℕ} (hux : leftProfile ν w a.castSucc ≤ x)
    (hxv : x ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) :
    n - a.1 < (colRowFinset ν w x).card := by
  have hsub : insert a.1 (Finset.Icc (a.1 + 1) n) ⊆ colRowFinset ν w x :=
    insert_subset_iff.mpr ⟨mem_colRowFinset_of_mem_Icc a hux hxv,
      Icc_subset_colRowFinset_of_mem_Icc a ha hux hxv⟩
  have hcard := Finset.card_le_card hsub
  rw [card_insert_of_notMem (by simp), Nat.card_Icc] at hcard; have := a.isLt; omega

/-- Permutation of columns `Fin (NuPath.eastCount ν + 1)` induced by decrementing `w a` by `1`:
sends `v + 1 ↦ u`, shifts `x ↦ x + 1` on `u ≤ x ≤ v`, and fixes columns outside `[u, v + 1]`,
where `u = leftProfile ν w a.castSucc` and `v = TauCeti.prefixSum (a.1 + 1) (checkNu ν w)`. -/
def colShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    Fin (NuPath.eastCount ν + 1) ≃ Fin (NuPath.eastCount ν + 1) where
  toFun x :=
    ⟨if x.1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 then leftProfile ν w a.castSucc
      else if leftProfile ν w a.castSucc ≤ x.1 ∧
          x.1 ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) then x.1 + 1
      else x.1, by
      have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
        leftProfile_le_prefixSum_checkNu hw a.castSucc
      have hv := prefixSum_checkNu_add_one_le_eastCount hw a ha
      have hx := x.isLt; split_ifs <;> omega⟩
  invFun y :=
    ⟨if y.1 = leftProfile ν w a.castSucc then TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1
      else if leftProfile ν w a.castSucc < y.1 ∧
          y.1 ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 then y.1 - 1
      else y.1, by
      have hv := prefixSum_checkNu_add_one_le_eastCount hw a ha
      have hy := y.isLt; split_ifs <;> omega⟩
  left_inv x := Fin.ext (by
    have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
      leftProfile_le_prefixSum_checkNu hw a.castSucc
    dsimp only; split_ifs <;> omega)
  right_inv y := Fin.ext (by
    have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
      leftProfile_le_prefixSum_checkNu hw a.castSucc
    dsimp only; split_ifs <;> omega)

/-- Piecewise evaluation of `(colShiftEquiv hw a ha x).1`. -/
theorem val_colShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (x : Fin (NuPath.eastCount ν + 1)) :
    (colShiftEquiv hw a ha x).1 =
      if x.1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 then leftProfile ν w a.castSucc
      else if leftProfile ν w a.castSucc ≤ x.1 ∧
          x.1 ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) then x.1 + 1
      else x.1 := rfl

/-- Piecewise evaluation of `((colShiftEquiv hw a ha).symm y).1`. -/
theorem val_colShiftEquiv_symm {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (y : Fin (NuPath.eastCount ν + 1)) :
    ((colShiftEquiv hw a ha).symm y).1 =
      if y.1 = leftProfile ν w a.castSucc then TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1
      else if leftProfile ν w a.castSucc < y.1 ∧
          y.1 ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1 then y.1 - 1
      else y.1 := rfl

private lemma colShiftEquiv_lt_or_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    {x y : Fin (NuPath.eastCount ν + 1)} (hyx : y.1 < x.1) :
    (colShiftEquiv hw a ha y).1 < (colShiftEquiv hw a ha x).1 ∨
      (leftProfile ν w a.castSucc ≤ y.1 ∧ y.1 ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) ∧
        x.1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1) := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  rw [val_colShiftEquiv, val_colShiftEquiv]; split_ifs <;> omega

/-- `colShiftEquiv hw a ha` transports each column slice `colRowFinset ν w x.1` identically to
`colRowFinset ν (Function.update w a (w a - 1)) (colShiftEquiv hw a ha x).1`. -/
theorem colRowFinset_colShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (x : Fin (NuPath.eastCount ν + 1)) :
    colRowFinset ν (Function.update w a (w a - 1)) (colShiftEquiv hw a ha x).1 =
      colRowFinset ν w x.1 := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  ext y; simp only [mem_colRowFinset, isWeightFerrersPoint_iff]
  refine exists_congr fun hyn ↦ ?_
  have hl := leftProfile_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩
  have hs := prefixSum_checkNu_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩
  dsimp only at hl hs
  rw [hl, hs, val_colShiftEquiv hw a ha x]
  by_cases hya : y ≤ a.1
  · obtain ⟨h1, h2⟩ := bounds_le_of_le_row (ν := ν) (w := w) a hya hyn
    rw [ite_eq_left hya, ite_eq_left hya]; split_ifs <;> omega
  · obtain ⟨h1, h2⟩ := bounds_of_gt_row (ν := ν) a ha (by omega) hyn
    rw [ite_eq_right hya, ite_eq_right hya]; split_ifs <;> omega

/-- Under the unit decrement `w' = Function.update w a (w a - 1)`, the `i`-th ordered column of
`L_{w', ν}` is the `colShiftEquiv hw a ha`-image of the `i`-th ordered column of `L_{w, ν}`. -/
theorem colOrder_update_sub_one {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (i : Fin (NuPath.eastCount ν + 1)) :
    colOrder ν (Function.update w a (w a - 1)) i = colShiftEquiv hw a ha (colOrder ν w i) := by
  refine colOrder_eq_of_strictMono ν _ (fun j ↦ colShiftEquiv hw a ha (colOrder ν w j))
    (fun i₁ i₂ hij ↦ ?_) i
  have hlt := (colOrder_lt_iff ν w i₁ i₂).mp hij
  rw [colLT_iff] at hlt ⊢
  rw [colRowFinset_colShiftEquiv hw a ha, colRowFinset_colShiftEquiv hw a ha]
  rcases hlt with hcard | ⟨hcard, hpos⟩
  · exact Or.inl hcard
  · rcases colShiftEquiv_lt_or_eq hw a ha hpos with hord | ⟨huy, hyv, hxv⟩
    · exact Or.inr ⟨hcard, hord⟩
    · have hc1 : (colRowFinset ν w (colOrder ν w i₁).1).card = n - a.1 := by
        rw [hxv]; exact card_colRowFinset_succ_prefixSum_checkNu hw a ha
      have hc2 := lt_card_colRowFinset_of_mem_Icc a ha huy hyv
      omega

/-- `colShiftEquiv hw a ha` preserves column ranks under `colOrderEquiv`. -/
theorem colOrderEquiv_symm_colShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (x : Fin (NuPath.eastCount ν + 1)) :
    (colOrderEquiv ν (Function.update w a (w a - 1))).symm (colShiftEquiv hw a ha x) =
      (colOrderEquiv ν w).symm x := by
  apply (colOrderEquiv ν (Function.update w a (w a - 1))).injective
  rw [Equiv.apply_symm_apply, colOrderEquiv_apply, colOrder_update_sub_one hw a ha,
    ← colOrderEquiv_apply, Equiv.apply_symm_apply]

/-- Reduced column `v + 1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1` of `L_{w, ν}` consists
of the relevant rows `Finset.Icc (a.1 + 1) n`. -/
theorem relColRowFinset_succ_prefixSum_checkNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    relColRowFinset ν w (TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1) =
      Finset.Icc (a.1 + 1) n := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  ext y; rw [mem_relColRowFinset, isRelevantPoint_mk_iff, mem_Icc]
  refine ⟨fun ⟨hyn, _, hhi⟩ ↦ ⟨?_, hyn⟩, fun ⟨hay, hyn⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hbd := (bounds_le_of_le_row (ν := ν) (w := w) a (Nat.lt_succ_iff.mp hlt) hyn).2; omega
  · obtain ⟨hlo, hhi⟩ := bounds_of_gt_row (ν := ν) a ha hay hyn
    exact ⟨hyn, by omega, hhi⟩

/-- Reduced column `v + 1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1` has cardinality
`n - a.1`. -/
theorem card_relColRowFinset_succ_prefixSum_checkNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    (relColRowFinset ν w (TauCeti.prefixSum (a.1 + 1) (checkNu ν w) + 1)).card = n - a.1 := by
  rw [relColRowFinset_succ_prefixSum_checkNu hw a ha, Nat.card_Icc]; have := a.isLt; omega

/-- Every reduced column `x` in
`[leftProfile ν w a.castSucc + 1, TauCeti.prefixSum (a.1 + 1) (checkNu ν w)]` contains
`Finset.Icc (a.1 + 1) n`. -/
theorem Icc_subset_relColRowFinset_of_mem_Ioc {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) (ha : 1 ≤ w a) {x : ℕ} (hux : leftProfile ν w a.castSucc + 1 ≤ x)
    (hxv : x ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) :
    Finset.Icc (a.1 + 1) n ⊆ relColRowFinset ν w x := fun y hy ↦ by
  rcases mem_Icc.mp hy with ⟨hay, hyn⟩
  obtain ⟨hlo, hhi⟩ := bounds_of_gt_row (ν := ν) a ha hay hyn
  exact mem_relColRowFinset.mpr (isRelevantPoint_mk_iff.mpr
    ⟨hyn, by omega, (by omega : x ≤ _ + 1).trans hhi⟩)

/-- Every reduced column `x` in
`[leftProfile ν w a.castSucc + 1, TauCeti.prefixSum (a.1 + 1) (checkNu ν w)]` contains row `a.1`. -/
theorem mem_relColRowFinset_of_mem_Ioc {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) {x : ℕ} (hux : leftProfile ν w a.castSucc + 1 ≤ x)
    (hxv : x ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) : a.1 ∈ relColRowFinset ν w x :=
  mem_relColRowFinset.mpr (isRelevantPoint_mk_iff.mpr ⟨a.isLt.le, by
    rw [show (⟨a.1, Nat.lt_succ_of_le a.isLt.le⟩ : Fin (n + 1)) = a.castSucc from rfl]
    omega, hxv⟩)

/-- Every reduced column `x` in
`[leftProfile ν w a.castSucc + 1, TauCeti.prefixSum (a.1 + 1) (checkNu ν w)]` has length strictly
greater than `n - a.1`. -/
theorem lt_card_relColRowFinset_of_mem_Ioc {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (a : Fin n) (ha : 1 ≤ w a) {x : ℕ} (hux : leftProfile ν w a.castSucc + 1 ≤ x)
    (hxv : x ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) :
    n - a.1 < (relColRowFinset ν w x).card := by
  have hsub : insert a.1 (Finset.Icc (a.1 + 1) n) ⊆ relColRowFinset ν w x :=
    insert_subset_iff.mpr ⟨mem_relColRowFinset_of_mem_Ioc a hux hxv,
      Icc_subset_relColRowFinset_of_mem_Ioc a ha hux hxv⟩
  have hcard := Finset.card_le_card hsub
  rw [card_insert_of_notMem (by simp), Nat.card_Icc] at hcard; have := a.isLt; omega

/-- Permutation of reduced-column indices `Fin (NuPath.eastCount ν)` (`j ↦ col j.1 + 1`) induced
by decrementing `w a` by `1`: sends `v ↦ u`, shifts `j ↦ j + 1` on `u ≤ j < v`, and fixes indices
outside `[u, v]`, where `u = leftProfile ν w a.castSucc` and
`v = TauCeti.prefixSum (a.1 + 1) (checkNu ν w)`. -/
def reducedColShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) :
    Fin (NuPath.eastCount ν) ≃ Fin (NuPath.eastCount ν) where
  toFun j :=
    ⟨if j.1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) then leftProfile ν w a.castSucc
      else if leftProfile ν w a.castSucc ≤ j.1 ∧
          j.1 < TauCeti.prefixSum (a.1 + 1) (checkNu ν w) then j.1 + 1
      else j.1, by
      have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
        leftProfile_le_prefixSum_checkNu hw a.castSucc
      have hv := prefixSum_checkNu_add_one_le_eastCount hw a ha
      have hj := j.isLt; split_ifs <;> omega⟩
  invFun j :=
    ⟨if j.1 = leftProfile ν w a.castSucc then TauCeti.prefixSum (a.1 + 1) (checkNu ν w)
      else if leftProfile ν w a.castSucc < j.1 ∧
          j.1 ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) then j.1 - 1
      else j.1, by
      have hv := prefixSum_checkNu_add_one_le_eastCount hw a ha
      have hj := j.isLt; split_ifs <;> omega⟩
  left_inv j := Fin.ext (by
    have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
      leftProfile_le_prefixSum_checkNu hw a.castSucc
    dsimp only; split_ifs <;> omega)
  right_inv j := Fin.ext (by
    have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
      leftProfile_le_prefixSum_checkNu hw a.castSucc
    dsimp only; split_ifs <;> omega)

/-- Piecewise evaluation of `(reducedColShiftEquiv hw a ha j).1`. -/
theorem val_reducedColShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (j : Fin (NuPath.eastCount ν)) :
    (reducedColShiftEquiv hw a ha j).1 =
      if j.1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w) then leftProfile ν w a.castSucc
      else if leftProfile ν w a.castSucc ≤ j.1 ∧
          j.1 < TauCeti.prefixSum (a.1 + 1) (checkNu ν w) then j.1 + 1
      else j.1 := rfl

/-- Piecewise evaluation of `((reducedColShiftEquiv hw a ha).symm j).1`. -/
theorem val_reducedColShiftEquiv_symm {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (j : Fin (NuPath.eastCount ν)) :
    ((reducedColShiftEquiv hw a ha).symm j).1 =
      if j.1 = leftProfile ν w a.castSucc then TauCeti.prefixSum (a.1 + 1) (checkNu ν w)
      else if leftProfile ν w a.castSucc < j.1 ∧
          j.1 ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) then j.1 - 1
      else j.1 := rfl

private lemma reducedColShiftEquiv_lt_or_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a)
    {x y : Fin (NuPath.eastCount ν)} (hyx : y.1 < x.1) :
    (reducedColShiftEquiv hw a ha y).1 < (reducedColShiftEquiv hw a ha x).1 ∨
      (leftProfile ν w a.castSucc ≤ y.1 ∧ y.1 < TauCeti.prefixSum (a.1 + 1) (checkNu ν w) ∧
        x.1 = TauCeti.prefixSum (a.1 + 1) (checkNu ν w)) := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  rw [val_reducedColShiftEquiv, val_reducedColShiftEquiv]; split_ifs <;> omega

/-- `reducedColShiftEquiv hw a ha` transports each reduced column slice
`relColRowFinset ν w (j.1 + 1)` identically to
`relColRowFinset ν (Function.update w a (w a - 1)) ((reducedColShiftEquiv hw a ha j).1 + 1)`. -/
theorem relColRowFinset_reducedColShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (j : Fin (NuPath.eastCount ν)) :
    relColRowFinset ν (Function.update w a (w a - 1))
        ((reducedColShiftEquiv hw a ha j).1 + 1) = relColRowFinset ν w (j.1 + 1) := by
  have huv : leftProfile ν w a.castSucc ≤ TauCeti.prefixSum (a.1 + 1) (checkNu ν w) :=
    leftProfile_le_prefixSum_checkNu hw a.castSucc
  ext y; rw [mem_relColRowFinset, mem_relColRowFinset, isRelevantPoint_mk_iff,
    isRelevantPoint_mk_iff]
  refine exists_congr fun hyn ↦ ?_
  have hl := leftProfile_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩
  have hs := prefixSum_checkNu_update_sub_one hw a ha ⟨y, Nat.lt_succ_of_le hyn⟩
  dsimp only at hl hs
  rw [hl, hs, val_reducedColShiftEquiv hw a ha j]
  by_cases hya : y ≤ a.1
  · obtain ⟨h1, h2⟩ := bounds_le_of_le_row (ν := ν) (w := w) a hya hyn
    rw [ite_eq_left hya, ite_eq_left hya]; split_ifs <;> omega
  · obtain ⟨h1, h2⟩ := bounds_of_gt_row (ν := ν) a ha (by omega) hyn
    rw [ite_eq_right hya, ite_eq_right hya]; split_ifs <;> omega

/-- Under the unit decrement `w' = Function.update w a (w a - 1)`, the `i`-th reduced column of
`L_{w', ν}` is the `reducedColShiftEquiv hw a ha`-image of the `i`-th reduced column of `L_{w, ν}`.
-/
theorem reducedColOrder_update_sub_one {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (i : Fin (NuPath.eastCount ν)) :
    reducedColOrder ν (Function.update w a (w a - 1)) i =
      reducedColShiftEquiv hw a ha (reducedColOrder ν w i) := by
  refine reducedColOrder_eq_of_strictMono ν _
    (fun j ↦ reducedColShiftEquiv hw a ha (reducedColOrder ν w j)) (fun i₁ i₂ hij ↦ ?_) i
  have hlt := (reducedColOrder_lt_iff ν w i₁ i₂).mp hij
  rw [relLT_iff] at hlt ⊢
  rw [relColRowFinset_reducedColShiftEquiv hw a ha, relColRowFinset_reducedColShiftEquiv hw a ha]
  rcases hlt with hcard | ⟨hcard, hpos⟩
  · exact Or.inl hcard
  · rcases reducedColShiftEquiv_lt_or_eq hw a ha hpos with hord | ⟨huy, hyv, hxv⟩
    · exact Or.inr ⟨hcard, hord⟩
    · have hc1 : (relColRowFinset ν w ((reducedColOrder ν w i₁).1 + 1)).card = n - a.1 := by
        rw [hxv]; exact card_relColRowFinset_succ_prefixSum_checkNu hw a ha
      have hc2 := lt_card_relColRowFinset_of_mem_Ioc a ha (Nat.add_le_add_right huy 1) hyv
      omega

/-- `reducedColShiftEquiv hw a ha` preserves reduced-column ranks under `reducedColOrder`. -/
theorem reducedColOrder_symm_reducedColShiftEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (a : Fin n) (ha : 1 ≤ w a) (j : Fin (NuPath.eastCount ν)) :
    (reducedColOrder ν (Function.update w a (w a - 1))).symm (reducedColShiftEquiv hw a ha j) =
      (reducedColOrder ν w).symm j := by
  apply (reducedColOrder ν (Function.update w a (w a - 1))).injective
  rw [Equiv.apply_symm_apply, reducedColOrder_update_sub_one hw a ha, Equiv.apply_symm_apply]

end UnitDecrementShift

/-! ### Benchmark Witnesses on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

private lemma eastCount_eneen : NuPath.eastCount ![1, 2, 0] = 3 := by
  rw [NuPath.eastCount_def]; decide

private lemma wMax_eneen_eq :
    (fun i : Fin 2 ↦ (![1, 2, 0] : Fin 3 → ℕ) i.succ) = ![2, 0] := by
  ext i; fin_cases i <;> decide

private lemma eneen4_cases (i : Fin (NuPath.eastCount ![1, 2, 0] + 1)) :
    i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by
  have hi : i.1 < 4 := lt_of_lt_of_eq i.isLt (congrArg (· + 1) eastCount_eneen); omega

private lemma eneen3_cases (j : Fin (NuPath.eastCount ![1, 2, 0])) :
    j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by
  have hj : j.1 < 3 := lt_of_lt_of_eq j.isLt eastCount_eneen; omega

private lemma colRowFinset_eneen_w1 (x : Fin 4) :
    colRowFinset ![1, 2, 0] ![1, 0] x.1 = ![{1, 2}, {0, 1, 2}, {0, 1, 2}, {1, 2}] x := by
  fin_cases x <;> (rw [colRowFinset_def, weightFerrersFinset_eneen_benchmark.1]; decide)

private lemma relColRowFinset_eneen_w1 (x : Fin 3) :
    relColRowFinset ![1, 2, 0] ![1, 0] (x.1 + 1) = ![{1, 2}, {0, 1, 2}, {1, 2}] x := by
  have hsub : relColRowFinset ![1, 2, 0] ![1, 0] (x.1 + 1) =
      (Finset.Icc 0 2).filter fun y ↦
        if hy : y ≤ 2 then (x.1 + 1, y) ∈ weightFerrersFinset ![1, 2, 0] ![1, 0] ∧
          leftProfile ![1, 2, 0] ![1, 0] ⟨y, Nat.lt_succ_of_le hy⟩ < x.1 + 1 else False := by
    rw [relColRowFinset_def]; refine Finset.filter_congr fun y hy ↦ ?_
    have hy2 : y ≤ 2 := (mem_Icc.mp hy).2
    rw [dite_eq_left hy2, isRelevantPoint_iff, mem_weightFerrersFinset]
    exact ⟨fun ⟨hp, hlt⟩ ↦ ⟨hp, hlt hy2⟩, fun ⟨hp, hlt⟩ ↦ ⟨hp, fun _ ↦ hlt⟩⟩
  rw [hsub, weightFerrersFinset_eneen_benchmark.1, leftProfile_eneen_benchmark.1]
  fin_cases x <;> decide

/-- Positive and negative witnesses for `IsNonRelevantPoint` and `IsRelevantPoint` on
`ν = ![1, 2, 0]` (`ENEEN`) for `w = ![1, 0]` and `w = ![2, 0]`. -/
theorem relevant_points_eneen_benchmark :
    IsNonRelevantPoint ![1, 2, 0] ![1, 0] (1, 0) ∧
      ¬ IsRelevantPoint ![1, 2, 0] ![1, 0] (1, 0) ∧
      IsRelevantPoint ![1, 2, 0] ![1, 0] (2, 0) ∧
      ¬ IsNonRelevantPoint ![1, 2, 0] ![1, 0] (2, 0) ∧
      ¬ IsNonRelevantPoint ![1, 2, 0] ![1, 0] (0, 0) ∧
      ¬ IsRelevantPoint ![1, 2, 0] ![1, 0] (0, 0) ∧
      IsNonRelevantPoint ![1, 2, 0] ![2, 0] (0, 0) ∧
      IsRelevantPoint ![1, 2, 0] ![2, 0] (1, 0) := by
  have hwf := weightFerrersFinset_eneen_benchmark; have hp1 := leftProfile_eneen_benchmark.1
  have h10_nr : IsNonRelevantPoint ![1, 2, 0] ![1, 0] (1, 0) :=
    (isNonRelevantPoint_iff _ _ _).mpr
      ⟨mem_weightFerrersFinset.mp hwf.2.2.1, fun _ ↦ by rw [hp1]; rfl⟩
  have h20_rel : IsRelevantPoint ![1, 2, 0] ![1, 0] (2, 0) := (isRelevantPoint_iff _ _ _).mpr
    ⟨mem_weightFerrersFinset.mp (by rw [hwf.1]; decide), fun _ ↦ by rw [hp1]; decide +revert⟩
  have h00_nr2 : IsNonRelevantPoint ![1, 2, 0] (fun i ↦ (![1, 2, 0] : Fin 3 → ℕ) i.succ) (0, 0) :=
    (isNonRelevantPoint_iff _ _ _).mpr ⟨(isWeightFerrersPoint_max _ _).mpr
      (by rw [isFerrersPoint_iff, TauCeti.prefixSum_def]; decide), fun _ ↦ by rw [leftProfile_max]⟩
  have h10_r2 : IsRelevantPoint ![1, 2, 0] (fun i ↦ (![1, 2, 0] : Fin 3 → ℕ) i.succ) (1, 0) :=
    (isRelevantPoint_max _ _).mpr
      ⟨by rw [isFerrersPoint_iff, TauCeti.prefixSum_def]; decide, by decide⟩
  rw [wMax_eneen_eq] at h00_nr2 h10_r2
  exact ⟨h10_nr, fun h ↦ not_isNonRelevantPoint_and_isRelevantPoint _ _ _ ⟨h10_nr, h⟩,
    h20_rel, fun h ↦ not_isNonRelevantPoint_and_isRelevantPoint _ _ _ ⟨h, h20_rel⟩,
    fun h ↦ hwf.2.1 (mem_weightFerrersFinset.mpr h.isWeightFerrersPoint),
    fun h ↦ hwf.2.1 (mem_weightFerrersFinset.mpr h.isWeightFerrersPoint), h00_nr2, h10_r2⟩

/-- Exact evaluation of `colOrder`, `reducedColOrder`, and the unit-decrement column shifts from
`w = ![2, 0]` to `w' = ![1, 0]` on `ν = ![1, 2, 0]` (`ENEEN`). -/
theorem colOrder_eneen_benchmark :
    (∀ i : Fin (NuPath.eastCount ![1, 2, 0] + 1), (colOrder ![1, 2, 0] ![1, 0] i).1 =
      if i.1 = 0 then 3 else if i.1 = 1 then 0 else if i.1 = 2 then 2 else 1) ∧
    (∀ j : Fin (NuPath.eastCount ![1, 2, 0]), (reducedColOrder ![1, 2, 0] ![1, 0] j).1 =
      if j.1 = 0 then 2 else if j.1 = 1 then 0 else 1) ∧
    (∀ i : Fin (NuPath.eastCount ![1, 2, 0] + 1),
      (colOrder ![1, 2, 0] ![2, 0] i).1 = 3 - i.1) ∧
    (∀ j : Fin (NuPath.eastCount ![1, 2, 0]),
      (reducedColOrder ![1, 2, 0] ![2, 0] j).1 = 2 - j.1) := by
  have hcol2 : ∀ i, colOrder ![1, 2, 0] (fun k ↦ (![1, 2, 0] : Fin 3 → ℕ) k.succ) i = Fin.rev i :=
    colOrder_max ![1, 2, 0]
  have hrel2 : ∀ j, reducedColOrder ![1, 2, 0] (fun k ↦ (![1, 2, 0] : Fin 3 → ℕ) k.succ) j =
      Fin.rev j := reducedColOrder_max ![1, 2, 0]
  have h3 := eastCount_eneen
  rw [wMax_eneen_eq] at hcol2 hrel2
  refine ⟨fun i ↦ ?_, fun j ↦ ?_,
    fun i ↦ by rw [hcol2, Fin.val_rev]; have hi := i.isLt; omega,
    fun j ↦ by rw [hrel2, Fin.val_rev]; have hj := j.isLt; omega⟩
  · let f : Fin (NuPath.eastCount ![1, 2, 0] + 1) → Fin (NuPath.eastCount ![1, 2, 0] + 1) :=
      fun k ↦ ⟨if k.1 = 0 then 3 else if k.1 = 1 then 0 else if k.1 = 2 then 2 else 1,
        by split_ifs <;> omega⟩
    rw [colOrder_eq_of_strictMono ![1, 2, 0] ![1, 0] f (fun i₁ i₂ h ↦ ?_) i]
    have hf1 : (f i₁).1 < 4 := lt_of_lt_of_eq (f i₁).isLt (congrArg (· + 1) eastCount_eneen)
    have hf2 : (f i₂).1 < 4 := lt_of_lt_of_eq (f i₂).isLt (congrArg (· + 1) eastCount_eneen)
    have h12 : i₁.1 < i₂.1 := h
    rw [colLT_iff, colRowFinset_eneen_w1 ⟨(f i₁).1, hf1⟩, colRowFinset_eneen_w1 ⟨(f i₂).1, hf2⟩]
    rcases eneen4_cases i₁ with h1 | h1 | h1 | h1 <;>
      rcases eneen4_cases i₂ with h2 | h2 | h2 | h2 <;>
      (try omega) <;> simp [f, h1, h2]
  · let g : Fin (NuPath.eastCount ![1, 2, 0]) → Fin (NuPath.eastCount ![1, 2, 0]) :=
      fun k ↦ ⟨if k.1 = 0 then 2 else if k.1 = 1 then 0 else 1, by split_ifs <;> omega⟩
    rw [reducedColOrder_eq_of_strictMono ![1, 2, 0] ![1, 0] g (fun j₁ j₂ h ↦ ?_) j]
    have hg1 : (g j₁).1 < 3 := lt_of_lt_of_eq (g j₁).isLt eastCount_eneen
    have hg2 : (g j₂).1 < 3 := lt_of_lt_of_eq (g j₂).isLt eastCount_eneen
    have h12 : j₁.1 < j₂.1 := h
    rw [relLT_iff, relColRowFinset_eneen_w1 ⟨(g j₁).1, hg1⟩,
      relColRowFinset_eneen_w1 ⟨(g j₂).1, hg2⟩]
    rcases eneen3_cases j₁ with h1 | h1 | h1 <;>
      rcases eneen3_cases j₂ with h2 | h2 | h2 <;>
      (try omega) <;> simp [g, h1, h2]

end Benchmarks

end Papers.arxiv_2305_02250
