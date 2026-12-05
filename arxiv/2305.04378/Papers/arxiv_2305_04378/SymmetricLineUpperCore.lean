module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.CrossDynamics
public import Papers.arxiv_2305_04378.ZeroSets

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Symmetric Line Growth Upper Bound: Deterministic Chains and Adaptive Tree Concentration

Core combinatorial and probabilistic infrastructure for the general symmetric line-growth upper
bound for
$\mathcal{Z} = [0, r - 1]^2$ (`lineGrowthZeroSet r r`) with $r \ge 2$ and $\rho \ge r$:

1. **Deterministic line propagation**: horizontal and vertical $r$-intervals expand at unit speed
   inside $0$-boundary boxes, filling a row or column of $B_N$ in $N$ steps, and $r$ filled bottom
   rows span $B_n$.
2. **Lot grid, marked lots, and ancestor chains**: decomposition of $B_{m(r-1)}$ into an
   $m \times m$ grid of $(r - 1) \times (r - 1)$ lots (`lotBox`, `lotSeg`, `lotTrigger`), valid
   parent-linked marked-lot lists (`MarkedLot`, `LotsValid`), and deterministic propagation from
   any triggered generation-$g$ lot to the bottom row in $(g + 1) m (r - 1)$ steps
   (`ancestor_chain_fill_bottom_row`).
3. **Adaptive decision-tree concentration (`StateTree`)**: sequential fresh-lot query trees,
   box-restricted measurability/independence (`DependsOnBoxes`, `stateTree_leaf_union_bound`), and
   the multiplicative Chernoff bound `lotTree_chernoff_bound` giving failure probability
   $\le e^{-K q / 7}$.

## Main declarations

- `Papers.arxiv_2305_04378.crossGrowthOn_latticeBox2D_row_fill`,
  `Papers.arxiv_2305_04378.crossGrowthOn_latticeBox2D_col_fill`,
  `Papers.arxiv_2305_04378.isBoxSpanned_of_bottom_rows`.
- `Papers.arxiv_2305_04378.lotBox`, `Papers.arxiv_2305_04378.lotSeg`,
  `Papers.arxiv_2305_04378.lotTrigger`, `Papers.arxiv_2305_04378.MarkedLot`,
  `Papers.arxiv_2305_04378.LotsValid`, `Papers.arxiv_2305_04378.ancestor_chain_fill_bottom_row`.
- `Papers.arxiv_2305_04378.StateTree`, `Papers.arxiv_2305_04378.DependsOnBoxes`,
  `Papers.arxiv_2305_04378.HasFailBounds`,
  `Papers.arxiv_2305_04378.stateTree_leaf_union_bound`,
  `Papers.arxiv_2305_04378.lotTree_chernoff_bound`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-line-sym-upper}`, and `\label{fig-line-supercr}`
  (lines 1411–1582).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset unitInterval

/-! ### 1. Deterministic line propagation for symmetric line growth -/

section DeterministicPropagation

private lemma mem_crossStep_lineGrowthZeroSet_of_horiz {r ρ : ℕ} {A : Set (ℤ × ℤ)}
    {x : ℤ × ℤ} (h : r ≤ crossHorizCount ρ x A) :
    x ∈ crossStep (lineGrowthZeroSet r r) ρ A := by
  rw [mem_crossStep]
  refine Or.inr ?_
  rw [mem_lineGrowthZeroSet, not_and_or, not_lt]
  exact Or.inl h

private lemma mem_crossStep_lineGrowthZeroSet_of_vert {r ρ : ℕ} {A : Set (ℤ × ℤ)}
    {x : ℤ × ℤ} (h : r ≤ crossVertCount ρ x A) :
    x ∈ crossStep (lineGrowthZeroSet r r) ρ A := by
  rw [mem_crossStep]
  refine Or.inr ?_
  rw [mem_lineGrowthZeroSet, not_and_or, not_lt, not_lt]
  exact Or.inr h

private lemma crossGrowthOn_horiz_expand {r ρ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    {S A : Set (ℤ × ℤ)} {y a b i : ℤ} (ha : a ≤ i) (hb : i + (r : ℤ) ≤ b)
    (hS : ∀ x : ℤ, a ≤ x → x < b → (x, y) ∈ S)
    (hA : ∀ x : ℤ, i ≤ x → x < i + (r : ℤ) → (x, y) ∈ A) :
    ∀ (t : ℕ) (x : ℤ), a ≤ x → x < b → i - (t : ℤ) ≤ x → x < i + (r : ℤ) + (t : ℤ) →
      (x, y) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ S A t := by
  intro t
  induction t with
  | zero =>
    intro x hax hxb hix hxi
    rw [crossGrowthOn_zero]
    exact ⟨hA x (by omega) (by omega), hS x hax hxb⟩
  | succ t ih =>
    intro x hax hxb hix hxi
    by_cases hprev : i - (t : ℤ) ≤ x ∧ x < i + (r : ℤ) + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t) (ih x hax hxb hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨?_, hS x hax hxb⟩
      refine mem_crossStep_lineGrowthZeroSet_of_horiz ?_
      rw [crossHorizCount_def]
      by_cases hleft : x = i - ((t + 1 : ℕ) : ℤ)
      · let seg : Finset (ℤ × ℤ) := (Finset.range r).image fun k : ℕ ↦ (x + 1 + (k : ℤ), y)
        have hsub : (seg : Set (ℤ × ℤ)) ⊆
            (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩
              crossGrowthOn (lineGrowthZeroSet r r) ρ S A t := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨k, hk, rfl⟩ := hz
          rw [Finset.mem_range] at hk
          refine ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨?_, rfl⟩),
            ih (x + 1 + (k : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
          rw [abs_le]
          omega
        have hcard : #seg = r := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj ↦ by injection hj with h1; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle
      · have hright : x = i + (r : ℤ) + (t : ℤ) := by push_cast at hix hxi; omega
        let seg : Finset (ℤ × ℤ) :=
          (Finset.range r).image fun k : ℕ ↦ (x - (r : ℤ) + (k : ℤ), y)
        have hsub : (seg : Set (ℤ × ℤ)) ⊆
            (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩
              crossGrowthOn (lineGrowthZeroSet r r) ρ S A t := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨k, hk, rfl⟩ := hz
          rw [Finset.mem_range] at hk
          refine ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨?_, rfl⟩),
            ih (x - (r : ℤ) + (k : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
          rw [abs_le]
          omega
        have hcard : #seg = r := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj ↦ by injection hj with h1; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle

private lemma crossGrowthOn_vert_expand {r ρ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    {S A : Set (ℤ × ℤ)} {x a b j : ℤ} (ha : a ≤ j) (hb : j + (r : ℤ) ≤ b)
    (hS : ∀ y : ℤ, a ≤ y → y < b → (x, y) ∈ S)
    (hA : ∀ y : ℤ, j ≤ y → y < j + (r : ℤ) → (x, y) ∈ A) :
    ∀ (t : ℕ) (y : ℤ), a ≤ y → y < b → j - (t : ℤ) ≤ y → y < j + (r : ℤ) + (t : ℤ) →
      (x, y) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ S A t := by
  intro t
  induction t with
  | zero =>
    intro y hay hyb hjy hyj
    rw [crossGrowthOn_zero]
    exact ⟨hA y (by omega) (by omega), hS y hay hyb⟩
  | succ t ih =>
    intro y hay hyb hjy hyj
    by_cases hprev : j - (t : ℤ) ≤ y ∧ y < j + (r : ℤ) + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t) (ih y hay hyb hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨?_, hS y hay hyb⟩
      refine mem_crossStep_lineGrowthZeroSet_of_vert ?_
      rw [crossVertCount_def]
      by_cases hbot : y = j - ((t + 1 : ℕ) : ℤ)
      · let seg : Finset (ℤ × ℤ) := (Finset.range r).image fun k : ℕ ↦ (x, y + 1 + (k : ℤ))
        have hsub : (seg : Set (ℤ × ℤ)) ⊆
            (crossVertNhd ρ (x, y) : Set (ℤ × ℤ)) ∩
              crossGrowthOn (lineGrowthZeroSet r r) ρ S A t := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨k, hk, rfl⟩ := hz
          rw [Finset.mem_range] at hk
          refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩),
            ih (y + 1 + (k : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
          rw [abs_le]
          omega
        have hcard : #seg = r := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj ↦ by injection hj with _ h2; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle
      · have htop : y = j + (r : ℤ) + (t : ℤ) := by push_cast at hjy hyj; omega
        let seg : Finset (ℤ × ℤ) :=
          (Finset.range r).image fun k : ℕ ↦ (x, y - (r : ℤ) + (k : ℤ))
        have hsub : (seg : Set (ℤ × ℤ)) ⊆
            (crossVertNhd ρ (x, y) : Set (ℤ × ℤ)) ∩
              crossGrowthOn (lineGrowthZeroSet r r) ρ S A t := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨k, hk, rfl⟩ := hz
          rw [Finset.mem_range] at hk
          refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩),
            ih (y - (r : ℤ) + (k : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
          rw [abs_le]
          omega
        have hcard : #seg = r := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj ↦ by injection hj with _ h2; omega),
            Finset.card_range]
        have hle := Set.ncard_le_ncard hsub
          ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hcard] at hle

/-- A contiguous horizontal $r$-interval inside row $y$ of $B_N$ fills the entire row of $B_N$
within $N$ steps under $0$-boundary symmetric line growth. -/
theorem crossGrowthOn_latticeBox2D_row_fill {r ρ N : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    {A : Set (ℤ × ℤ)} {y i : ℤ} (hy0 : 0 ≤ y) (hyN : y < (N : ℤ))
    (hi0 : 0 ≤ i) (hiN : i + (r : ℤ) ≤ (N : ℤ))
    (hA : ∀ x : ℤ, i ≤ x → x < i + (r : ℤ) → (x, y) ∈ A) :
    ∀ x : ℤ, 0 ≤ x → x < (N : ℤ) →
      (x, y) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ (latticeBox2D N : Set (ℤ × ℤ)) A N := by
  intro x hx0 hxN
  refine crossGrowthOn_horiz_expand hr hρ (a := 0) (b := N) (i := i) hi0 hiN
    (fun x' h1 h2 ↦ Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨h1, h2⟩, hy0, hyN⟩))
    hA N x hx0 hxN (by omega) (by omega)

/-- A contiguous vertical $r$-interval inside column $x$ of $B_N$ fills the entire column of $B_N$
within $N$ steps under $0$-boundary symmetric line growth. -/
theorem crossGrowthOn_latticeBox2D_col_fill {r ρ N : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    {A : Set (ℤ × ℤ)} {x j : ℤ} (hx0 : 0 ≤ x) (hxN : x < (N : ℤ))
    (hj0 : 0 ≤ j) (hjN : j + (r : ℤ) ≤ (N : ℤ))
    (hA : ∀ y : ℤ, j ≤ y → y < j + (r : ℤ) → (x, y) ∈ A) :
    ∀ y : ℤ, 0 ≤ y → y < (N : ℤ) →
      (x, y) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ (latticeBox2D N : Set (ℤ × ℤ)) A N := by
  intro y hy0 hyN
  refine crossGrowthOn_vert_expand hr hρ (a := 0) (b := N) (j := j) hj0 hjN
    (fun y' h1 h2 ↦ Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxN⟩, h1, h2⟩))
    hA N y hy0 hyN (by omega) (by omega)

/-- If the bottom $r$ rows $[0, n - 1] \times [0, r - 1]$ of $B_n$ become occupied under
$0$-boundary symmetric line growth, then $B_n$ is spanned. -/
theorem isBoxSpanned_of_bottom_rows {r ρ n : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ) (hrn : r ≤ n)
    {ξ₀ : Set (ℤ × ℤ)}
    (hrows : ∀ y : ℕ, y < r → ∀ x : ℤ, 0 ≤ x → x < (n : ℤ) →
      (x, (y : ℤ)) ∈ crossGrowthOnInf (lineGrowthZeroSet r r) ρ
        (latticeBox2D n : Set (ℤ × ℤ)) ξ₀) :
    IsBoxSpanned (lineGrowthZeroSet r r) ρ n ξ₀ := by
  rw [isBoxSpanned_def]
  refine Set.Subset.antisymm (crossGrowthOnInf_subset _ _ _ _) ?_
  intro ⟨x, y⟩ hxy
  rw [Finset.mem_coe, mem_latticeBox2D] at hxy
  have hsq : ∀ (y₀ : ℕ), y₀ < r → ∀ x' : ℤ, 0 ≤ x' → x' < (n : ℤ) →
      (x', (y₀ : ℤ)) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ
        (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (n ^ 2) := by
    intro y₀ hy₀ x' hx'0 hx'n
    have hmem := hrows y₀ hy₀ x' hx'0 hx'n
    rwa [crossGrowthOnInf_latticeBox2D_eq] at hmem
  have hcol := crossGrowthOn_latticeBox2D_col_fill hr hρ (N := n) (x := x) (j := 0)
    hxy.1.1 hxy.1.2 le_rfl (by simpa using (by exact_mod_cast hrn : (r : ℤ) ≤ (n : ℤ)))
    (fun z hz0 hzr ↦ by
      have hzn : z.toNat < r := by omega
      simpa [Int.toNat_of_nonneg hz0] using hsq z.toNat hzn x hxy.1.1 hxy.1.2)
    y hxy.2.1 hxy.2.2
  rw [crossGrowthOn_add] at hcol
  exact mem_crossGrowthOnInf.mpr ⟨n ^ 2 + n, hcol⟩

end DeterministicPropagation

/-! ### 2. Lot grid, marked lots, and deterministic ancestor chains -/

section LotGridAndChains

/-- The $(r - 1) \times (r - 1)$ subbox (lot) at column $c$ and row $l$:
$[c(r - 1), (c + 1)(r - 1)) \times [l(r - 1), (l + 1)(r - 1))$. -/
def lotBox (r c l : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico ((c * (r - 1) : ℕ) : ℤ) (((c + 1) * (r - 1) : ℕ) : ℤ) ×ˢ
    Finset.Ico ((l * (r - 1) : ℕ) : ℤ) (((l + 1) * (r - 1) : ℕ) : ℤ)

/-- Definitional unfolding of `lotBox`. -/
theorem lotBox_def (r c l : ℕ) :
    lotBox r c l =
      Finset.Ico ((c * (r - 1) : ℕ) : ℤ) (((c + 1) * (r - 1) : ℕ) : ℤ) ×ˢ
        Finset.Ico ((l * (r - 1) : ℕ) : ℤ) (((l + 1) * (r - 1) : ℕ) : ℤ) := by
  rfl

/-- The $(r - 1)$-site bottommost row (`isRow = true`) or leftmost column (`isRow = false`) of lot
$(c, l)$. -/
def lotSeg (r c l : ℕ) (isRow : Bool) : Finset (ℤ × ℤ) :=
  if isRow then
    (Finset.range (r - 1)).image fun k : ℕ ↦
      (((c * (r - 1) + k : ℕ) : ℤ), ((l * (r - 1) : ℕ) : ℤ))
  else
    (Finset.range (r - 1)).image fun k : ℕ ↦
      (((c * (r - 1) : ℕ) : ℤ), ((l * (r - 1) + k : ℕ) : ℤ))

/-- Definitional unfolding of `lotSeg`. -/
theorem lotSeg_def (r c l : ℕ) (isRow : Bool) :
    lotSeg r c l isRow =
      if isRow then
        (Finset.range (r - 1)).image fun k : ℕ ↦
          (((c * (r - 1) + k : ℕ) : ℤ), ((l * (r - 1) : ℕ) : ℤ))
      else
        (Finset.range (r - 1)).image fun k : ℕ ↦
          (((c * (r - 1) : ℕ) : ℤ), ((l * (r - 1) + k : ℕ) : ℤ)) := by
  rfl

/-- The external trigger site turning a bottom-filled (`isRow = true`) or left-filled
(`isRow = false`) lot $(c, l)$ into a contiguous $r$-site nucleus. -/
def lotTrigger (r c l : ℕ) (isRow : Bool) : ℤ × ℤ :=
  if isRow then ((((c + 1) * (r - 1) : ℕ) : ℤ), ((l * (r - 1) : ℕ) : ℤ))
  else (((c * (r - 1) : ℕ) : ℤ), (((l + 1) * (r - 1) : ℕ) : ℤ))

/-- Definitional unfolding of `lotTrigger`. -/
theorem lotTrigger_def (r c l : ℕ) (isRow : Bool) :
    lotTrigger r c l isRow =
      if isRow then ((((c + 1) * (r - 1) : ℕ) : ℤ), ((l * (r - 1) : ℕ) : ℤ))
      else (((c * (r - 1) : ℕ) : ℤ), (((l + 1) * (r - 1) : ℕ) : ℤ)) := by
  rfl

/-- Trigger site of a bottom-filled row lot $(c, l)$. -/
@[simp]
theorem lotTrigger_true (r c l : ℕ) :
    lotTrigger r c l true = ((((c + 1) * (r - 1) : ℕ) : ℤ), ((l * (r - 1) : ℕ) : ℤ)) := by
  rfl

/-- Trigger site of a left-filled column lot $(c, l)$. -/
@[simp]
theorem lotTrigger_false (r c l : ℕ) :
    lotTrigger r c l false = (((c * (r - 1) : ℕ) : ℤ), (((l + 1) * (r - 1) : ℕ) : ℤ)) := by
  rfl

/-- Every lot segment lies inside its enclosing $(r - 1) \times (r - 1)$ lot box. -/
theorem lotSeg_subset_lotBox {r c l : ℕ} (isRow : Bool) :
    lotSeg r c l isRow ⊆ lotBox r c l := by
  intro x hx
  cases isRow
  · simp only [lotSeg, Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [lotBox, Finset.mem_product, Finset.mem_Ico]
    push_cast
    refine ⟨⟨le_rfl, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · simp only [lotSeg, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [lotBox, Finset.mem_product, Finset.mem_Ico]
    push_cast
    refine ⟨⟨?_, ?_⟩, le_rfl, ?_⟩ <;> nlinarith

/-- Each lot segment has cardinality $r - 1$. -/
@[simp]
theorem card_lotSeg (r c l : ℕ) (isRow : Bool) : #(lotSeg r c l isRow) = r - 1 := by
  cases isRow
  · simp only [lotSeg, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj ↦ by injection hj with _ h2; omega),
      Finset.card_range]
  · simp only [lotSeg, ↓reduceIte]
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ hj ↦ by injection hj with h1; omega),
      Finset.card_range]

/-- Distinct lot indices have pairwise disjoint $(r - 1) \times (r - 1)$ lot boxes. -/
theorem disjoint_lotBox {r c₁ l₁ c₂ l₂ : ℕ} (hne : (c₁, l₁) ≠ (c₂, l₂)) :
    Disjoint (lotBox r c₁ l₁) (lotBox r c₂ l₂) := by
  rw [Finset.disjoint_left]
  intro ⟨x, y⟩ h1 h2
  simp only [lotBox, Finset.mem_product, Finset.mem_Ico] at h1 h2
  have hc : c₁ = c₂ := by
    by_contra hne_c
    rcases lt_or_gt_of_ne hne_c with hlt | hgt
    · have : ((c₁ + 1) * (r - 1) : ℕ) ≤ c₂ * (r - 1) := Nat.mul_le_mul_right _ hlt
      omega
    · have : ((c₂ + 1) * (r - 1) : ℕ) ≤ c₁ * (r - 1) := Nat.mul_le_mul_right _ hgt
      omega
  have hl : l₁ = l₂ := by
    by_contra hne_l
    rcases lt_or_gt_of_ne hne_l with hlt | hgt
    · have : ((l₁ + 1) * (r - 1) : ℕ) ≤ l₂ * (r - 1) := Nat.mul_le_mul_right _ hlt
      omega
    · have : ((l₂ + 1) * (r - 1) : ℕ) ≤ l₁ * (r - 1) := Nat.mul_le_mul_right _ hgt
      omega
  exact hne (Prod.ext hc hl)

/-- Every lot $(c, l)$ with $c < m$ and $l < m$ lies inside $B_{m(r - 1)}$. -/
theorem lotBox_subset_latticeBox2D {r m c l : ℕ} (hc : c < m) (hl : l < m) :
    lotBox r c l ⊆ latticeBox2D (m * (r - 1)) := by
  intro ⟨x, y⟩ hxy
  simp only [lotBox, Finset.mem_product, Finset.mem_Ico, mem_latticeBox2D] at hxy ⊢
  have h1 : (c + 1) * (r - 1) ≤ m * (r - 1) := Nat.mul_le_mul_right _ hc
  have h2 : (l + 1) * (r - 1) ≤ m * (r - 1) := Nat.mul_le_mul_right _ hl
  omega

/-- For an unstamped lot $(c, l)$ ($c + 1 < m, l < m$ for row lots; $c < m, l + 1 < m$ for column
lots), its trigger site lies inside $B_{m(r - 1)}$. -/
theorem lotTrigger_mem_latticeBox2D {r m c l : ℕ} (hr : 2 ≤ r) (isRow : Bool)
    (hb : if isRow then c + 1 < m ∧ l < m else c < m ∧ l + 1 < m) :
    lotTrigger r c l isRow ∈ latticeBox2D (m * (r - 1)) := by
  cases isRow
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb
    simp only [lotTrigger, Bool.false_eq_true, ↓reduceIte, mem_latticeBox2D]
    have hr1 : 1 ≤ r - 1 := by omega
    have h1 : c * (r - 1) < m * (r - 1) := Nat.mul_lt_mul_of_pos_right hb.1 hr1
    have h2 : (l + 1) * (r - 1) < m * (r - 1) := Nat.mul_lt_mul_of_pos_right hb.2 hr1
    omega
  · simp only [↓reduceIte] at hb
    simp only [lotTrigger, ↓reduceIte, mem_latticeBox2D]
    have hr1 : 1 ≤ r - 1 := by omega
    have h1 : (c + 1) * (r - 1) < m * (r - 1) := Nat.mul_lt_mul_of_pos_right hb.1 hr1
    have h2 : l * (r - 1) < m * (r - 1) := Nat.mul_lt_mul_of_pos_right hb.2 hr1
    omega

private lemma crossGrowthOn_lotTrigger_fill_line {r ρ m c l : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    (isRow : Bool) (hb : if isRow then c + 1 < m ∧ l < m else c < m ∧ l + 1 < m)
    {A : Set (ℤ × ℤ)}
    (hseg : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ A)
    (htrig : lotTrigger r c l isRow ∈ A) :
    if isRow then
      ∀ x : ℤ, 0 ≤ x → x < ((m * (r - 1) : ℕ) : ℤ) →
        (x, ((l * (r - 1) : ℕ) : ℤ)) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ
          (latticeBox2D (m * (r - 1)) : Set (ℤ × ℤ)) A (m * (r - 1))
    else
      ∀ y : ℤ, 0 ≤ y → y < ((m * (r - 1) : ℕ) : ℤ) →
        (((c * (r - 1) : ℕ) : ℤ), y) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ
          (latticeBox2D (m * (r - 1)) : Set (ℤ × ℤ)) A (m * (r - 1)) := by
  have hr1 : 1 ≤ r - 1 := by omega
  cases isRow
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    have hcx : (((c * (r - 1) : ℕ) : ℤ)) < ((m * (r - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hb.1 hr1
    have hjr_nat : l * (r - 1) + r ≤ m * (r - 1) := by
      calc
        l * (r - 1) + r ≤ l * (r - 1) + 2 * (r - 1) := by omega
        _ = (l + 2) * (r - 1) := by ring
        _ ≤ m * (r - 1) := Nat.mul_le_mul_right _ hb.2
    have hjr : ((l * (r - 1) : ℕ) : ℤ) + (r : ℤ) ≤ ((m * (r - 1) : ℕ) : ℤ) := by
      exact_mod_cast hjr_nat
    refine crossGrowthOn_latticeBox2D_col_fill (by omega) hρ (Int.natCast_nonneg _) hcx
      (Int.natCast_nonneg _) hjr ?_
    intro y hy1 hy2
    by_cases hy_top : y = (((l + 1) * (r - 1) : ℕ) : ℤ)
    · simpa [lotTrigger, hy_top] using htrig
    · have hk_lt : (y - ((l * (r - 1) : ℕ) : ℤ)).toNat < r - 1 := by
        have : (((l + 1) * (r - 1) : ℕ) : ℤ) =
            ((l * (r - 1) : ℕ) : ℤ) + ((r - 1 : ℕ) : ℤ) := by
          push_cast; ring
        omega
      have hmem : (((c * (r - 1) : ℕ) : ℤ), y) ∈ (lotSeg r c l false : Set (ℤ × ℤ)) := by
        simp only [lotSeg, Bool.false_eq_true, ↓reduceIte, Finset.coe_image, Finset.coe_range,
          Set.mem_image, Set.mem_Iio]
        exact ⟨(y - ((l * (r - 1) : ℕ) : ℤ)).toNat, hk_lt, Prod.ext rfl (by omega)⟩
      exact hseg hmem
  · simp only [↓reduceIte] at hb ⊢
    have hly : ((l * (r - 1) : ℕ) : ℤ) < ((m * (r - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hb.2 hr1
    have hir_nat : c * (r - 1) + r ≤ m * (r - 1) := by
      calc
        c * (r - 1) + r ≤ c * (r - 1) + 2 * (r - 1) := by omega
        _ = (c + 2) * (r - 1) := by ring
        _ ≤ m * (r - 1) := Nat.mul_le_mul_right _ hb.1
    have hir : ((c * (r - 1) : ℕ) : ℤ) + (r : ℤ) ≤ ((m * (r - 1) : ℕ) : ℤ) := by
      exact_mod_cast hir_nat
    refine crossGrowthOn_latticeBox2D_row_fill (by omega) hρ (Int.natCast_nonneg _) hly
      (Int.natCast_nonneg _) hir ?_
    intro x hx1 hx2
    by_cases hx_right : x = (((c + 1) * (r - 1) : ℕ) : ℤ)
    · simpa [lotTrigger, hx_right] using htrig
    · have hk_lt : (x - ((c * (r - 1) : ℕ) : ℤ)).toNat < r - 1 := by
        have : (((c + 1) * (r - 1) : ℕ) : ℤ) =
            ((c * (r - 1) : ℕ) : ℤ) + ((r - 1 : ℕ) : ℤ) := by
          push_cast; ring
        omega
      have hmem : (x, ((l * (r - 1) : ℕ) : ℤ)) ∈ (lotSeg r c l true : Set (ℤ × ℤ)) := by
        simp only [lotSeg, ↓reduceIte, Finset.coe_image, Finset.coe_range, Set.mem_image,
          Set.mem_Iio]
        exact ⟨(x - ((c * (r - 1) : ℕ) : ℤ)).toNat, hk_lt, Prod.ext (by omega) rfl⟩
      exact hseg hmem

/-- Record for a marked lot discovered during the alternating row/column branching exploration. -/
structure MarkedLot where
  /-- Lot column index $c \in [0, m - 1]$. -/
  col : ℕ
  /-- Lot row index $l \in [0, m - 1]$. -/
  row : ℕ
  /-- Orientation flag: `true` if bottom-filled (marked during a row inspection), `false` if
  left-filled (marked during a column inspection). -/
  isRow : Bool
  /-- Generation index $g \ge 0$ (`0` for the initial bottom row). -/
  gen : ℕ
  /-- Column index of the parent marked lot when `gen > 0`. -/
  parentCol : ℕ
  /-- Row index of the parent marked lot when `gen > 0`. -/
  parentRow : ℕ
  deriving DecidableEq

/-- Validity predicate for a list $L$ of marked lots in $B_{m(r - 1)}$ relative to an occupied set
$A \subseteq \mathbb{Z}^2$: every lot lies strictly inside the unstamped region, has its $(r - 1)$
segment occupied in $A$, and either starts in row $0$ at generation $0$ or links to a parent lot in
$L$ of the previous generation and opposite orientation. -/
def LotsValid (r m : ℕ) (L : List MarkedLot) (A : Set (ℤ × ℤ)) : Prop :=
  ∀ v ∈ L,
    (if v.isRow then v.col + 1 < m ∧ v.row < m else v.col < m ∧ v.row + 1 < m) ∧
    (lotSeg r v.col v.row v.isRow : Set (ℤ × ℤ)) ⊆ A ∧
    ((v.gen = 0 ∧ v.isRow = true ∧ v.row = 0) ∨
      ∃ p ∈ L, p.gen + 1 = v.gen ∧ p.isRow = !v.isRow ∧
        v.parentCol = p.col ∧ v.parentRow = p.row ∧
        (v.isRow = true → v.row = p.row + 1) ∧
        (v.isRow = false → v.col = p.col + 1))

/-- Definitional unfolding of `LotsValid`. -/
theorem lotsValid_def (r m : ℕ) (L : List MarkedLot) (A : Set (ℤ × ℤ)) :
    LotsValid r m L A ↔
      ∀ v ∈ L,
        (if v.isRow then v.col + 1 < m ∧ v.row < m else v.col < m ∧ v.row + 1 < m) ∧
        (lotSeg r v.col v.row v.isRow : Set (ℤ × ℤ)) ⊆ A ∧
        ((v.gen = 0 ∧ v.isRow = true ∧ v.row = 0) ∨
          ∃ p ∈ L, p.gen + 1 = v.gen ∧ p.isRow = !v.isRow ∧
            v.parentCol = p.col ∧ v.parentRow = p.row ∧
            (v.isRow = true → v.row = p.row + 1) ∧
            (v.isRow = false → v.col = p.col + 1)) :=
  Iff.rfl

/-- `LotsValid` is monotone in the ambient occupied configuration $A$. -/
theorem LotsValid.mono_set {r m : ℕ} {L : List MarkedLot} {A B : Set (ℤ × ℤ)}
    (hAB : A ⊆ B) (hL : LotsValid r m L A) : LotsValid r m L B := by
  intro v hv
  obtain ⟨hb, hseg, hanc⟩ := hL v hv
  exact ⟨hb, hseg.trans hAB, hanc⟩

private lemma lotsValid_step {r ρ m : ℕ} {L : List MarkedLot} {A : Set (ℤ × ℤ)}
    (hL : LotsValid r m L A) :
    LotsValid r m L (crossGrowthOn (lineGrowthZeroSet r r) ρ
      (latticeBox2D (m * (r - 1)) : Set (ℤ × ℤ)) A (m * (r - 1))) := by
  intro v hv
  obtain ⟨hb, hseg, hanc⟩ := hL v hv
  refine ⟨hb, fun z hz ↦ ?_, hanc⟩
  have hcol : v.col < m := by
    cases h : v.isRow
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hb; exact hb.1
    · simp only [h, ↓reduceIte] at hb; omega
  have hrow : v.row < m := by
    cases h : v.isRow
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hb; omega
    · simp only [h, ↓reduceIte] at hb; exact hb.2
  have hzB : z ∈ (latticeBox2D (m * (r - 1)) : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (lotBox_subset_latticeBox2D hcol hrow (lotSeg_subset_lotBox v.isRow hz))
  refine crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le _) ?_
  rw [crossGrowthOn_zero]
  exact ⟨hseg hz, hzB⟩

private lemma ancestor_chain_fill_bottom_row_aux {r ρ m : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    ∀ (g : ℕ) (L : List MarkedLot) (A : Set (ℤ × ℤ)),
      LotsValid r m L A →
      ∀ v ∈ L, v.gen = g → lotTrigger r v.col v.row v.isRow ∈ A →
      ∀ x : ℤ, 0 ≤ x → x < ((m * (r - 1) : ℕ) : ℤ) →
        (x, (0 : ℤ)) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ
          (latticeBox2D (m * (r - 1)) : Set (ℤ × ℤ)) A ((g + 1) * (m * (r - 1))) := by
  intro g
  induction g with
  | zero =>
    intro L A hL v hv hgen htrig x hx0 hxN
    obtain ⟨hb, hseg, hanc⟩ := hL v hv
    rcases hanc with ⟨_, hisRow, hrow0⟩ | ⟨p, _, hpgen, _⟩
    · have hfill := crossGrowthOn_lotTrigger_fill_line hr hρ v.isRow hb hseg htrig
      rw [hisRow, hrow0, Nat.zero_mul, Nat.cast_zero] at hfill
      simpa using hfill x hx0 hxN
    · omega
  | succ g ih =>
    intro L A hL v hv hgen htrig x hx0 hxN
    obtain ⟨hb, hseg, hanc⟩ := hL v hv
    rcases hanc with ⟨hgen0, _⟩ | ⟨p, hpL, hpgen, hpis, _, _, hrowLink, hcolLink⟩
    · omega
    · have hfill := crossGrowthOn_lotTrigger_fill_line hr hρ v.isRow hb hseg htrig
      let N := m * (r - 1)
      let A₁ := crossGrowthOn (lineGrowthZeroSet r r) ρ (latticeBox2D N : Set (ℤ × ℤ)) A N
      have hp_trig : lotTrigger r p.col p.row p.isRow ∈ A₁ := by
        obtain ⟨hpb, _⟩ := hL p hpL
        have hr1 : 1 ≤ r - 1 := by omega
        cases hvis : v.isRow
        · have hpis' : p.isRow = true := by rw [hvis] at hpis; simpa using hpis
          have hvc : v.col = p.col + 1 := hcolLink hvis
          have hpy0 : 0 ≤ ((p.row * (r - 1) : ℕ) : ℤ) := Int.natCast_nonneg _
          have hpyN : ((p.row * (r - 1) : ℕ) : ℤ) < (N : ℤ) := by
            simp only [hpis', ↓reduceIte] at hpb
            exact_mod_cast Nat.mul_lt_mul_of_pos_right hpb.2 hr1
          simp only [hvis, Bool.false_eq_true, ↓reduceIte] at hfill
          simpa [lotTrigger, hpis', hvc] using hfill ((p.row * (r - 1) : ℕ) : ℤ) hpy0 hpyN
        · have hpis' : p.isRow = false := by rw [hvis] at hpis; simpa using hpis
          have hvr : v.row = p.row + 1 := hrowLink hvis
          have hpx0 : 0 ≤ ((p.col * (r - 1) : ℕ) : ℤ) := Int.natCast_nonneg _
          have hpxN : ((p.col * (r - 1) : ℕ) : ℤ) < (N : ℤ) := by
            simp only [hpis', Bool.false_eq_true, ↓reduceIte] at hpb
            exact_mod_cast Nat.mul_lt_mul_of_pos_right hpb.1 hr1
          simp only [hvis, ↓reduceIte] at hfill
          simpa [lotTrigger, hpis', hvr] using hfill ((p.col * (r - 1) : ℕ) : ℤ) hpx0 hpxN
      have hih := ih L A₁ (lotsValid_step hL) p hpL (by omega) hp_trig x hx0 hxN
      rw [crossGrowthOn_add] at hih
      simpa [N, show N + (g + 1) * N = (g + 2) * N by ring] using hih

/-- **Ancestor-chain propagation**: if $L$ is a valid marked-lot list in $A$ and some lot $v \in L$
of generation $v.\mathrm{gen} \le G$ has its trigger site in $A$, then the entire bottom row
$[0, m(r - 1) - 1] \times \{0\}$ of $B_{m(r - 1)}$ is occupied by time $(G + 1) m (r - 1)$. -/
theorem ancestor_chain_fill_bottom_row {r ρ m : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ)
    {L : List MarkedLot} {A : Set (ℤ × ℤ)} (hL : LotsValid r m L A)
    {v : MarkedLot} (hv : v ∈ L) (htrig : lotTrigger r v.col v.row v.isRow ∈ A)
    {G : ℕ} (hg : v.gen ≤ G) :
    ∀ x : ℤ, 0 ≤ x → x < ((m * (r - 1) : ℕ) : ℤ) →
      (x, (0 : ℤ)) ∈ crossGrowthOn (lineGrowthZeroSet r r) ρ
        (latticeBox2D (m * (r - 1)) : Set (ℤ × ℤ)) A ((G + 1) * (m * (r - 1))) := by
  intro x hx0 hxN
  have h1 := ancestor_chain_fill_bottom_row_aux hr hρ v.gen L A hL v hv rfl htrig x hx0 hxN
  exact crossGrowthOn_mono_time _ _ _ _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hg 1)) h1

end LotGridAndChains

/-! ### 3. Decision-tree adaptive Chernoff bound (`StateTree`) -/

section StateTreeChernoff

/-- Finite adaptive decision tree querying $(r - 1)$-segments `lotSeg r col row isRow` of distinct
lots in $\mathbb{Z}^2$. -/
inductive StateTree (α : Type*) where
  /-- Terminal leaf returning `val`. -/
  | leaf (val : α)
  /-- Adaptive query of `lotSeg r col row isRow`, branching to `filled` if occupied and `unfilled`
  otherwise. -/
  | branch (col row : ℕ) (isRow : Bool) (filled unfilled : StateTree α)

/-- Evaluates a `StateTree` on a configuration $S_1 \subseteq \mathbb{Z}^2$ at threshold $r$. -/
noncomputable def StateTree.eval {α : Type*} (r : ℕ) (S₁ : Set (ℤ × ℤ)) : StateTree α → α
  | .leaf a => a
  | .branch c l isRow L R => by
    classical
    exact if (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁ then L.eval r S₁ else R.eval r S₁

/-- Leaf evaluation rule for `StateTree.eval`. -/
@[simp]
theorem StateTree.eval_leaf {α : Type*} (r : ℕ) (S₁ : Set (ℤ × ℤ)) (a : α) :
    (StateTree.leaf a).eval r S₁ = a := by rfl

/-- Branch evaluation rule for `StateTree.eval`. -/
theorem StateTree.eval_branch {α : Type*} (r : ℕ) (S₁ : Set (ℤ × ℤ)) (c l : ℕ)
    (isRow : Bool) (L R : StateTree α) :
    (StateTree.branch c l isRow L R).eval r S₁ =
      @ite α ((lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁) (Classical.propDecidable _)
        (L.eval r S₁) (R.eval r S₁) := by rfl

/-- Left-branch evaluation of `StateTree.branch` when `lotSeg` is contained in $S_1$. -/
@[simp]
theorem StateTree.eval_branch_of_subset {α : Type*} (r : ℕ) {S₁ : Set (ℤ × ℤ)} {c l : ℕ}
    {isRow : Bool} (L R : StateTree α) (h : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁) :
    (StateTree.branch c l isRow L R).eval r S₁ = L.eval r S₁ := by
  classical
  rw [StateTree.eval_branch]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- Right-branch evaluation of `StateTree.branch` when `lotSeg` is not contained in $S_1$. -/
@[simp]
theorem StateTree.eval_branch_of_not_subset {α : Type*} (r : ℕ) {S₁ : Set (ℤ × ℤ)} {c l : ℕ}
    {isRow : Bool} (L R : StateTree α) (h : ¬ (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁) :
    (StateTree.branch c l isRow L R).eval r S₁ = R.eval r S₁ := by
  classical
  rw [StateTree.eval_branch]
  exact ite_eq_right_iff.mpr fun hmem ↦ (h hmem).elim

/-- Monadic sequential composition of adaptive `StateTree`s. -/
def StateTree.bind {α β : Type*} : StateTree α → (α → StateTree β) → StateTree β
  | .leaf a, f => f a
  | .branch c l isRow L R, f => .branch c l isRow (L.bind f) (R.bind f)

/-- `StateTree.bind` on a leaf. -/
@[simp]
theorem StateTree.bind_leaf {α β : Type*} (a : α) (f : α → StateTree β) :
    (StateTree.leaf a).bind f = f a := by rfl

/-- `StateTree.bind` on a branch. -/
@[simp]
theorem StateTree.bind_branch {α β : Type*} (c l : ℕ) (isRow : Bool) (L R : StateTree α)
    (f : α → StateTree β) :
    (StateTree.branch c l isRow L R).bind f = .branch c l isRow (L.bind f) (R.bind f) := by rfl

/-- Functorial post-composition on `StateTree` leaf values. -/
def StateTree.map {α β : Type*} (f : α → β) : StateTree α → StateTree β
  | .leaf a => .leaf (f a)
  | .branch c l isRow L R => .branch c l isRow (L.map f) (R.map f)

/-- `StateTree.map` on a leaf. -/
@[simp]
theorem StateTree.map_leaf {α β : Type*} (f : α → β) (a : α) :
    (StateTree.map f (.leaf a)) = .leaf (f a) := by rfl

/-- `StateTree.map` on a branch. -/
@[simp]
theorem StateTree.map_branch {α β : Type*} (f : α → β) (c l : ℕ) (isRow : Bool)
    (L R : StateTree α) :
    (StateTree.branch c l isRow L R).map f = .branch c l isRow (L.map f) (R.map f) := by rfl

/-- Evaluation commutes with `StateTree.bind`. -/
@[simp]
theorem StateTree.eval_bind {α β : Type*} (r : ℕ) (S₁ : Set (ℤ × ℤ))
    (t : StateTree α) (f : α → StateTree β) :
    (t.bind f).eval r S₁ = (f (t.eval r S₁)).eval r S₁ := by
  classical
  induction t with
  | leaf a => rfl
  | branch c l isRow L R ihL ihR =>
    simp only [StateTree.bind, StateTree.eval_branch]
    split_ifs <;> assumption

/-- Evaluation commutes with `StateTree.map`. -/
@[simp]
theorem StateTree.eval_map {α β : Type*} (r : ℕ) (S₁ : Set (ℤ × ℤ))
    (t : StateTree α) (f : α → β) :
    (t.map f).eval r S₁ = f (t.eval r S₁) := by
  classical
  induction t with
  | leaf a => rfl
  | branch c l isRow L R ihL ihR =>
    simp only [StateTree.map, StateTree.eval_branch]
    split_ifs <;> assumption

/-- Freshness and postcondition invariant for a `StateTree`: every queried lot $(c, l)$ lies in
$[0, m - 1]^2 \setminus U$ and is added to $U$ for its subtrees, with leaf postcondition $P$. -/
def StateTree.FreshWith {α : Type*} (m : ℕ) (P : α → Finset (ℕ × ℕ) → Prop) :
    Finset (ℕ × ℕ) → StateTree α → Prop
  | U, .leaf a => P a U
  | U, .branch c l _ L R =>
    c < m ∧ l < m ∧ (c, l) ∉ U ∧
      L.FreshWith m P (insert (c, l) U) ∧ R.FreshWith m P (insert (c, l) U)

/-- `StateTree.FreshWith` at a leaf. -/
@[simp]
theorem StateTree.freshWith_leaf {α : Type*} (m : ℕ) (P : α → Finset (ℕ × ℕ) → Prop)
    (U : Finset (ℕ × ℕ)) (a : α) :
    (StateTree.leaf a).FreshWith m P U ↔ P a U := Iff.rfl

/-- `StateTree.FreshWith` at a branch. -/
@[simp]
theorem StateTree.freshWith_branch {α : Type*} (m : ℕ) (P : α → Finset (ℕ × ℕ) → Prop)
    (U : Finset (ℕ × ℕ)) (c l : ℕ) (isRow : Bool) (L R : StateTree α) :
    (StateTree.branch c l isRow L R).FreshWith m P U ↔
      c < m ∧ l < m ∧ (c, l) ∉ U ∧
        L.FreshWith m P (insert (c, l) U) ∧ R.FreshWith m P (insert (c, l) U) := Iff.rfl

/-- Composition rule for `StateTree.FreshWith` across `StateTree.bind`. -/
theorem StateTree.freshWith_bind {α β : Type*} {m : ℕ} {P : α → Finset (ℕ × ℕ) → Prop}
    {Q : β → Finset (ℕ × ℕ) → Prop} {U : Finset (ℕ × ℕ)} {t : StateTree α}
    {f : α → StateTree β} (ht : t.FreshWith m P U)
    (hf : ∀ a U', P a U' → (f a).FreshWith m Q U') :
    (t.bind f).FreshWith m Q U := by
  induction t generalizing U with
  | leaf a => exact hf a U ht
  | branch c l isRow L R ihL ihR =>
    obtain ⟨hc, hl, hnotin, hL, hR⟩ := ht
    exact ⟨hc, hl, hnotin, ihL hL, ihR hR⟩

/-- Postcondition mapping rule for `StateTree.FreshWith` across `StateTree.map`. -/
theorem StateTree.freshWith_map {α β : Type*} {m : ℕ} {P : α → Finset (ℕ × ℕ) → Prop}
    {Q : β → Finset (ℕ × ℕ) → Prop} {U : Finset (ℕ × ℕ)} {t : StateTree α}
    {f : α → β} (ht : t.FreshWith m P U) (hf : ∀ a U', P a U' → Q (f a) U') :
    (t.map f).FreshWith m Q U := by
  induction t generalizing U with
  | leaf a => exact hf a U ht
  | branch c l isRow L R ihL ihR =>
    obtain ⟨hc, hl, hnotin, hL, hR⟩ := ht
    exact ⟨hc, hl, hnotin, ihL hL, ihR hR⟩

/-- Event $E \subseteq \mathcal{P}(\mathbb{Z}^2)$ depends only on sites inside the union of lot
boxes indexed by $U$. -/
def DependsOnBoxes (r : ℕ) (U : Finset (ℕ × ℕ)) (E : Set (Set (ℤ × ℤ))) : Prop :=
  ∀ S₁ : Set (ℤ × ℤ), S₁ ∈ E ↔ S₁ ∩ (⋃ u ∈ U, (lotBox r u.1 u.2 : Set (ℤ × ℤ))) ∈ E

/-- Definitional unfolding of `DependsOnBoxes`. -/
theorem dependsOnBoxes_def (r : ℕ) (U : Finset (ℕ × ℕ)) (E : Set (Set (ℤ × ℤ))) :
    DependsOnBoxes r U E ↔
      ∀ S₁ : Set (ℤ × ℤ), S₁ ∈ E ↔ S₁ ∩ (⋃ u ∈ U, (lotBox r u.1 u.2 : Set (ℤ × ℤ))) ∈ E :=
  Iff.rfl

/-- `Set.univ` trivially depends only on the empty set of lot boxes. -/
theorem dependsOnBoxes_empty (r : ℕ) : DependsOnBoxes r ∅ Set.univ := fun _ ↦ Iff.rfl

/-- Conditioning on `lotSeg r c l isRow ⊆ S₁` extends box dependence from $U$ to
`insert (c, l) U`. -/
theorem dependsOnBoxes_insert_seg {r c l : ℕ} (isRow : Bool)
    {U : Finset (ℕ × ℕ)} {E : Set (Set (ℤ × ℤ))} (hE : DependsOnBoxes r U E) :
    DependsOnBoxes r (insert (c, l) U)
      (E ∩ {S₁ | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁}) := by
  intro S₁
  let V : Set (ℤ × ℤ) := ⋃ u ∈ U, (lotBox r u.1 u.2 : Set (ℤ × ℤ))
  let W : Set (ℤ × ℤ) := ⋃ u ∈ insert (c, l) U, (lotBox r u.1 u.2 : Set (ℤ × ℤ))
  have hVW : V ⊆ W := Set.biUnion_subset_biUnion_left (Finset.subset_insert _ _)
  have hBW : (lotBox r c l : Set (ℤ × ℤ)) ⊆ W :=
    fun z hz ↦ Set.mem_biUnion (Finset.mem_insert_self _ _) hz
  have hSW : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ W :=
    (Finset.coe_subset.mpr (lotSeg_subset_lotBox isRow)).trans hBW
  have hE_W : S₁ ∈ E ↔ S₁ ∩ W ∈ E := by
    rw [hE S₁, hE (S₁ ∩ W), Set.inter_assoc, Set.inter_eq_right.mpr hVW]
  change S₁ ∈ E ∩ {S | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S} ↔
    S₁ ∩ W ∈ E ∩ {S | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S}
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_inter_iff, hSW, and_true, hE_W]

/-- Conditioning on `¬ (lotSeg r c l isRow ⊆ S₁)` extends box dependence from $U$ to
`insert (c, l) U`. -/
theorem dependsOnBoxes_insert_seg_compl {r c l : ℕ} (isRow : Bool)
    {U : Finset (ℕ × ℕ)} {E : Set (Set (ℤ × ℤ))} (hE : DependsOnBoxes r U E) :
    DependsOnBoxes r (insert (c, l) U)
      (E ∩ {S₁ | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁}ᶜ) := by
  intro S₁
  let V : Set (ℤ × ℤ) := ⋃ u ∈ U, (lotBox r u.1 u.2 : Set (ℤ × ℤ))
  let W : Set (ℤ × ℤ) := ⋃ u ∈ insert (c, l) U, (lotBox r u.1 u.2 : Set (ℤ × ℤ))
  have hVW : V ⊆ W := Set.biUnion_subset_biUnion_left (Finset.subset_insert _ _)
  have hBW : (lotBox r c l : Set (ℤ × ℤ)) ⊆ W :=
    fun z hz ↦ Set.mem_biUnion (Finset.mem_insert_self _ _) hz
  have hSW : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ W :=
    (Finset.coe_subset.mpr (lotSeg_subset_lotBox isRow)).trans hBW
  have hE_W : S₁ ∈ E ↔ S₁ ∩ W ∈ E := by
    rw [hE S₁, hE (S₁ ∩ W), Set.inter_assoc, Set.inter_eq_right.mpr hVW]
  change S₁ ∈ E ∩ {S | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S}ᶜ ↔
    S₁ ∩ W ∈ E ∩ {S | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S}ᶜ
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.subset_inter_iff, hSW,
    and_true, hE_W]

private lemma measureReal_inter_add_inter_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E A : Set Ω} (hmE : MeasurableSet E) (hmA : MeasurableSet A) :
    μ.real (E ∩ A) + μ.real (E ∩ Aᶜ) = μ.real E := by
  have hdisj : Disjoint (E ∩ A) (E ∩ Aᶜ) :=
    Disjoint.mono_left Set.inter_subset_right
      (Disjoint.mono_right Set.inter_subset_right disjoint_compl_right)
  rw [← measureReal_union hdisj (hmE.inter hmA.compl) (measure_ne_top _ _) (measure_ne_top _ _),
    Set.inter_union_compl]

private lemma seg_event_inter_eq_mul {r c l : ℕ} (isRow : Bool) (p' : unitInterval)
    {U : Finset (ℕ × ℕ)} (hcl : (c, l) ∉ U) {E : Set (Set (ℤ × ℤ))}
    (hmE : MeasurableSet E) (hE : DependsOnBoxes r U E) :
    let A : Set (Set (ℤ × ℤ)) := {S₁ | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁}
    (setBer((Set.univ : Set (ℤ × ℤ)), p')).real (E ∩ A) =
        (setBer((Set.univ : Set (ℤ × ℤ)), p')).real E * (p' : ℝ) ^ (r - 1) ∧
      (setBer((Set.univ : Set (ℤ × ℤ)), p')).real (E ∩ Aᶜ) =
        (setBer((Set.univ : Set (ℤ × ℤ)), p')).real E * (1 - (p' : ℝ) ^ (r - 1)) := by
  intro A
  let V : Set (ℤ × ℤ) := ⋃ u ∈ U, (lotBox r u.1 u.2 : Set (ℤ × ℤ))
  let W : Set (ℤ × ℤ) := (lotBox r c l : Set (ℤ × ℤ))
  have hdisj : Disjoint V W := by
    refine Set.disjoint_iUnion₂_left.mpr fun u hu ↦ Finset.disjoint_coe.mpr ?_
    exact disjoint_lotBox fun heq ↦ hcl (heq ▸ hu)
  have hmA : MeasurableSet A := measurableSet_subset_finset (lotSeg r c l isRow)
  have hSW : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ W :=
    Finset.coe_subset.mpr (lotSeg_subset_lotBox isRow)
  have hAdep : ∀ S : Set (ℤ × ℤ), S ∈ A ↔ S ∩ W ∈ A := fun S ↦ by
    simp only [A, Set.mem_ofPred_eq, Set.subset_inter_iff, hSW, and_true]
  have hmul := setBernoulli_real_inter_eq_mul_of_restrict (Set.univ : Set (ℤ × ℤ)) p' hdisj
    hmE hmA hE hAdep
  have hprobA : (setBer((Set.univ : Set (ℤ × ℤ)), p')).real A = (p' : ℝ) ^ (r - 1) := by
    rw [setBernoulli_real_subset_finset p' (Set.subset_univ _), card_lotSeg]
  have hEA : (setBer((Set.univ : Set (ℤ × ℤ)), p')).real (E ∩ A) =
      (setBer((Set.univ : Set (ℤ × ℤ)), p')).real E * (p' : ℝ) ^ (r - 1) := by
    rw [hmul, hprobA]
  have hadd := measureReal_inter_add_inter_compl
    (setBer((Set.univ : Set (ℤ × ℤ)), p')) hmE hmA
  refine ⟨hEA, by linarith⟩

/-- Disintegration over the leaves of a fresh `StateTree`: if at every leaf satisfying $P(a, U')$
the conditional failure bound $\mathbb{P}(E' \cap \mathrm{fail}(a)) \le \mathbb{P}(E') \, \delta$
holds for all measurable $U'$-box events $E'$, then the same bound holds for `t.eval r S₁`. -/
theorem stateTree_leaf_union_bound {α : Type*} {r m : ℕ} (p' : unitInterval)
    {P : α → Finset (ℕ × ℕ) → Prop} {U : Finset (ℕ × ℕ)} {t : StateTree α}
    (ht : t.FreshWith m P U) {E : Set (Set (ℤ × ℤ))} (hmE : MeasurableSet E)
    (hE : DependsOnBoxes r U E) (fail : α → Set (ℤ × ℤ) → Prop)
    (hmfail : ∀ a, MeasurableSet {S₁ | fail a S₁}) {δ : ℝ}
    (hleaf : ∀ a U', P a U' → ∀ E', MeasurableSet E' → DependsOnBoxes r U' E' →
      (setBer((Set.univ : Set (ℤ × ℤ)), p')).real (E' ∩ {S₁ | fail a S₁}) ≤
        (setBer((Set.univ : Set (ℤ × ℤ)), p')).real E' * δ) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p')).real (E ∩ {S₁ | fail (t.eval r S₁) S₁}) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p')).real E * δ := by
  classical
  induction t generalizing U E with
  | leaf a => exact hleaf a U ht E hmE hE
  | branch c l isRow L R ihL ihR =>
    obtain ⟨_, _, _, hL, hR⟩ := ht
    let A : Set (Set (ℤ × ℤ)) := {S₁ | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁}
    have hmA : MeasurableSet A := measurableSet_subset_finset (lotSeg r c l isRow)
    have hsplit : E ∩ {S₁ | fail ((StateTree.branch c l isRow L R).eval r S₁) S₁} =
        ((E ∩ A) ∩ {S₁ | fail (L.eval r S₁) S₁}) ∪
          ((E ∩ Aᶜ) ∩ {S₁ | fail (R.eval r S₁) S₁}) := by
      ext S₁
      simp only [StateTree.eval_branch, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_compl_iff, A]
      by_cases hA : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁ <;> simp [hA]
    have hdisj : Disjoint ((E ∩ A) ∩ {S₁ | fail (L.eval r S₁) S₁})
        ((E ∩ Aᶜ) ∩ {S₁ | fail (R.eval r S₁) S₁}) := by
      rw [Set.disjoint_left]
      intro S₁ h1 h2
      exact h2.1.2 h1.1.2
    have hm_eval : ∀ (tr : StateTree α), MeasurableSet {S₁ | fail (tr.eval r S₁) S₁} := by
      intro tr
      induction tr with
      | leaf a => exact hmfail a
      | branch c' l' isRow' L' R' ih1 ih2 =>
        let A' : Set (Set (ℤ × ℤ)) := {S₁ | (lotSeg r c' l' isRow' : Set (ℤ × ℤ)) ⊆ S₁}
        have hmA' : MeasurableSet A' := measurableSet_subset_finset (lotSeg r c' l' isRow')
        have heq : {S₁ | fail ((StateTree.branch c' l' isRow' L' R').eval r S₁) S₁} =
            (A' ∩ {S₁ | fail (L'.eval r S₁) S₁}) ∪
              (A'ᶜ ∩ {S₁ | fail (R'.eval r S₁) S₁}) := by
          ext S₁
          simp only [StateTree.eval_branch, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
            Set.mem_compl_iff, A']
          by_cases h : (lotSeg r c' l' isRow' : Set (ℤ × ℤ)) ⊆ S₁ <;> simp [h]
        rw [heq]
        exact (hmA'.inter ih1).union (hmA'.compl.inter ih2)
    rw [hsplit, measureReal_union hdisj ((hmE.inter hmA.compl).inter (hm_eval R))
      (measure_ne_top _ _) (measure_ne_top _ _)]
    have h1 := ihL hL (hmE.inter hmA) (dependsOnBoxes_insert_seg isRow hE)
    have h2 := ihR hR (hmE.inter hmA.compl) (dependsOnBoxes_insert_seg_compl isRow hE)
    have hadd := measureReal_inter_add_inter_compl
      (setBer((Set.univ : Set (ℤ × ℤ)), p')) hmE hmA
    exact (add_le_add h1 h2).trans_eq (by rw [← add_mul, hadd])

private noncomputable def treeFailScore (r : ℕ) : StateTree Bool → Set (ℤ × ℤ) → ℝ
  | .leaf true, _ => 0
  | .leaf false, _ => 1
  | .branch c l isRow L R, S₁ => by
    classical
    exact if (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁ then (1 / 2 : ℝ) * treeFailScore r L S₁
    else treeFailScore r R S₁

private lemma treeFailScore_branch (r c l : ℕ) (isRow : Bool) (L R : StateTree Bool)
    (S₁ : Set (ℤ × ℤ)) :
    treeFailScore r (.branch c l isRow L R) S₁ =
      @ite ℝ ((lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁) (Classical.propDecidable _)
        ((1 / 2 : ℝ) * treeFailScore r L S₁) (treeFailScore r R S₁) := rfl

private lemma treeFailScore_nonneg (r : ℕ) (tr : StateTree Bool) (S₁ : Set (ℤ × ℤ)) :
    0 ≤ treeFailScore r tr S₁ := by
  classical
  induction tr with
  | leaf b => cases b <;> simp [treeFailScore]
  | branch c l isRow L R ihL ihR =>
    rw [treeFailScore_branch]
    split_ifs <;> linarith

private lemma treeFailScore_le_one (r : ℕ) (tr : StateTree Bool) (S₁ : Set (ℤ × ℤ)) :
    treeFailScore r tr S₁ ≤ 1 := by
  classical
  induction tr with
  | leaf b => cases b <;> simp [treeFailScore]
  | branch c l isRow L R ihL ihR =>
    rw [treeFailScore_branch]
    split_ifs <;> linarith

private lemma measurable_treeFailScore (r : ℕ) (tr : StateTree Bool) :
    Measurable (treeFailScore r tr) := by
  classical
  induction tr with
  | leaf b =>
    cases b
    · change Measurable (fun _ : Set (ℤ × ℤ) ↦ (1 : ℝ))
      exact measurable_const
    · change Measurable (fun _ : Set (ℤ × ℤ) ↦ (0 : ℝ))
      exact measurable_const
  | branch c l isRow L R ihL ihR =>
    have hm : MeasurableSet {S₁ : Set (ℤ × ℤ) | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁} :=
      measurableSet_subset_finset (lotSeg r c l isRow)
    have hfun : treeFailScore r (.branch c l isRow L R) = fun S₁ ↦
        if (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁ then
          (1 / 2 : ℝ) * treeFailScore r L S₁ else treeFailScore r R S₁ := by
      ext S₁
      exact treeFailScore_branch r c l isRow L R S₁
    rw [hfun]
    exact Measurable.ite hm (measurable_const.mul ihL) ihR

private lemma integrable_indicator_treeFailScore (r : ℕ) (tr : StateTree Bool)
    (p' : unitInterval) {E : Set (Set (ℤ × ℤ))} (hmE : MeasurableSet E) :
    Integrable (E.indicator (treeFailScore r tr)) (setBer((Set.univ : Set (ℤ × ℤ)), p')) := by
  refine Integrable.of_bound
    (((measurable_treeFailScore r tr).indicator hmE).aestronglyMeasurable) 1 ?_
  filter_upwards with S₁
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun S _ ↦ treeFailScore_nonneg r tr S) S₁)]
  by_cases hS : S₁ ∈ E
  · simpa [hS] using treeFailScore_le_one r tr S₁
  · simp [hS]

/-- Pathwise failure-leaf certificate on a `StateTree Bool`: starting from `(steps, left)` already
accumulated, every `false` leaf has inspected at least `minSteps` lots and taken at most
`maxLefts` filled (left) branches. -/
def HasFailBounds (minSteps maxLefts : ℕ) : ℕ → ℕ → StateTree Bool → Prop
  | _, _, .leaf true => True
  | steps, left, .leaf false => minSteps ≤ steps ∧ left ≤ maxLefts
  | steps, left, .branch _ _ _ L R =>
    HasFailBounds minSteps maxLefts (steps + 1) (left + 1) L ∧
      HasFailBounds minSteps maxLefts (steps + 1) left R

/-- `HasFailBounds` on `.leaf true`. -/
@[simp]
theorem hasFailBounds_leaf_true (minSteps maxLefts steps left : ℕ) :
    HasFailBounds minSteps maxLefts steps left (.leaf true) := trivial

/-- `HasFailBounds` on `.leaf false`. -/
@[simp]
theorem hasFailBounds_leaf_false (minSteps maxLefts steps left : ℕ) :
    HasFailBounds minSteps maxLefts steps left (.leaf false) ↔
      minSteps ≤ steps ∧ left ≤ maxLefts := Iff.rfl

/-- `HasFailBounds` on `.branch`. -/
@[simp]
theorem hasFailBounds_branch (minSteps maxLefts steps left c l : ℕ) (isRow : Bool)
    (L R : StateTree Bool) :
    HasFailBounds minSteps maxLefts steps left (.branch c l isRow L R) ↔
      HasFailBounds minSteps maxLefts (steps + 1) (left + 1) L ∧
        HasFailBounds minSteps maxLefts (steps + 1) left R := Iff.rfl

private lemma treeFailScore_ge_of_eval_false {r minSteps maxLefts : ℕ} :
    ∀ (steps left : ℕ) (tr : StateTree Bool) (S₁ : Set (ℤ × ℤ)),
      HasFailBounds minSteps maxLefts steps left tr →
      tr.eval r S₁ = false →
      (1 / 2 : ℝ) ^ (maxLefts - left) ≤ treeFailScore r tr S₁ ∧ left ≤ maxLefts := by
  classical
  intro steps left tr S₁ hb hev
  induction tr generalizing steps left with
  | leaf b =>
    cases b
    · obtain ⟨_, hle⟩ := hb
      refine ⟨?_, hle⟩
      simp only [treeFailScore, one_div, inv_pow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    · simp [StateTree.eval_leaf] at hev
  | branch c l isRow L R ihL ihR =>
    obtain ⟨hbL, hbR⟩ := hb
    rw [StateTree.eval_branch] at hev
    rw [treeFailScore_branch]
    split_ifs at hev ⊢
    · obtain ⟨hscore, hle⟩ := ihL (steps + 1) (left + 1) hbL hev
      refine ⟨?_, by omega⟩
      have hexp : maxLefts - left = (maxLefts - (left + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      exact mul_le_mul_of_nonneg_left hscore (by norm_num)
    · exact ihR (steps + 1) left hbR hev

private lemma integral_indicator_treeFailScore_le {r m minSteps maxLefts : ℕ}
    (p' : unitInterval) :
    ∀ (steps left : ℕ) (U : Finset (ℕ × ℕ)) (tr : StateTree Bool) (E : Set (Set (ℤ × ℤ))),
      tr.FreshWith m (fun _ _ ↦ True) U →
      HasFailBounds minSteps maxLefts steps left tr →
      MeasurableSet E →
      DependsOnBoxes r U E →
      ∫ S₁, E.indicator (treeFailScore r tr) S₁ ∂(setBer((Set.univ : Set (ℤ × ℤ)), p')) ≤
        (setBer((Set.univ : Set (ℤ × ℤ)), p')).real E *
          (1 - (p' : ℝ) ^ (r - 1) / 2) ^ (minSteps - steps) := by
  classical
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  let q : ℝ := (p' : ℝ) ^ (r - 1)
  have hq0 : 0 ≤ q := pow_nonneg (unitInterval.nonneg p') _
  have hq1 : q ≤ 1 := pow_le_one₀ (unitInterval.nonneg p') (unitInterval.le_one p')
  have h1q_nn : 0 ≤ 1 - q / 2 := by linarith
  have h1q_le1 : 1 - q / 2 ≤ 1 := by linarith
  intro steps left U tr E hfresh hb hmE hE
  induction tr generalizing steps left U E with
  | leaf b =>
    cases b
    · have hmin : minSteps ≤ steps := hb.1
      have hsub : minSteps - steps = 0 := Nat.sub_eq_zero_of_le hmin
      rw [hsub, pow_zero, mul_one]
      have hfun : E.indicator (treeFailScore r (.leaf false)) =
          E.indicator (1 : Set (ℤ × ℤ) → ℝ) := rfl
      rw [hfun, integral_indicator_one hmE]
    · have hfun : ∀ S₁, E.indicator (treeFailScore r (.leaf true)) S₁ = 0 := by
        intro S₁; simp [treeFailScore]
      simp_rw [hfun, integral_zero]
      exact mul_nonneg measureReal_nonneg (pow_nonneg h1q_nn _)
  | branch c l isRow L R ihL ihR =>
    obtain ⟨_, _, hnotin, hfL, hfR⟩ := hfresh
    obtain ⟨hbL, hbR⟩ := hb
    let A : Set (Set (ℤ × ℤ)) := {S₁ | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁}
    have hmA : MeasurableSet A := measurableSet_subset_finset (lotSeg r c l isRow)
    have hsplit : ∀ S₁, E.indicator (treeFailScore r (.branch c l isRow L R)) S₁ =
        (1 / 2 : ℝ) * (E ∩ A).indicator (treeFailScore r L) S₁ +
          (E ∩ Aᶜ).indicator (treeFailScore r R) S₁ := by
      intro S₁
      by_cases hS : S₁ ∈ E
      · rw [Set.indicator_of_mem hS, treeFailScore_branch]
        by_cases hSA : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁
        · have h1 : S₁ ∈ E ∩ A := ⟨hS, hSA⟩
          have h2 : S₁ ∉ E ∩ Aᶜ := fun h ↦ h.2 hSA
          have hite : @ite ℝ ((lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁) (Classical.propDecidable _)
              ((1 / 2 : ℝ) * treeFailScore r L S₁) (treeFailScore r R S₁) =
              (1 / 2 : ℝ) * treeFailScore r L S₁ :=
            ite_eq_left_iff.mpr fun hnot ↦ (hnot hSA).elim
          rw [hite, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
        · have h1 : S₁ ∉ E ∩ A := fun h ↦ hSA h.2
          have h2 : S₁ ∈ E ∩ Aᶜ := ⟨hS, hSA⟩
          have hite : @ite ℝ ((lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁) (Classical.propDecidable _)
              ((1 / 2 : ℝ) * treeFailScore r L S₁) (treeFailScore r R S₁) =
              treeFailScore r R S₁ :=
            ite_eq_right_iff.mpr fun hmem ↦ (hSA hmem).elim
          rw [hite, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, mul_zero, zero_add]
      · have h1 : S₁ ∉ E ∩ A := fun h ↦ hS h.1
        have h2 : S₁ ∉ E ∩ Aᶜ := fun h ↦ hS h.1
        rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          mul_zero, add_zero]
    have hint1 : Integrable (fun S₁ ↦ (1 / 2 : ℝ) * (E ∩ A).indicator (treeFailScore r L) S₁) μ :=
      (integrable_indicator_treeFailScore r L p' (hmE.inter hmA)).const_mul _
    have hint2 : Integrable ((E ∩ Aᶜ).indicator (treeFailScore r R)) μ :=
      integrable_indicator_treeFailScore r R p' (hmE.inter hmA.compl)
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_add hint1 hint2,
      integral_const_mul]
    have hL_le := ihL (steps + 1) (left + 1) (insert (c, l) U) (E ∩ A) hfL hbL (hmE.inter hmA)
      (dependsOnBoxes_insert_seg isRow hE)
    have hR_le := ihR (steps + 1) left (insert (c, l) U) (E ∩ Aᶜ) hfR hbR (hmE.inter hmA.compl)
      (dependsOnBoxes_insert_seg_compl isRow hE)
    obtain ⟨hEA, hEAc⟩ := seg_event_inter_eq_mul isRow p' hnotin hmE hE
    have hpow_le : (1 - q / 2) * (1 - q / 2) ^ (minSteps - (steps + 1)) ≤
        (1 - q / 2) ^ (minSteps - steps) := by
      by_cases hlt : steps < minSteps
      · have heq : minSteps - steps = (minSteps - (steps + 1)) + 1 := by omega
        rw [heq, pow_succ']
      · have h0a : minSteps - steps = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlt)
        have h0b : minSteps - (steps + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
        simpa [h0a, h0b] using h1q_le1
    calc
      (1 / 2 : ℝ) * ∫ S₁, (E ∩ A).indicator (treeFailScore r L) S₁ ∂μ +
          ∫ S₁, (E ∩ Aᶜ).indicator (treeFailScore r R) S₁ ∂μ
        ≤ (1 / 2 : ℝ) * (μ.real (E ∩ A) * (1 - q / 2) ^ (minSteps - (steps + 1))) +
            μ.real (E ∩ Aᶜ) * (1 - q / 2) ^ (minSteps - (steps + 1)) := by linarith
      _ = μ.real E * ((1 - q / 2) * (1 - q / 2) ^ (minSteps - (steps + 1))) := by
            rw [hEA, hEAc]; ring
      _ ≤ μ.real E * (1 - q / 2) ^ (minSteps - steps) :=
            mul_le_mul_of_nonneg_left hpow_le measureReal_nonneg

private lemma one_div_two_sub_log_two_div_two_ge : (1 : ℝ) / 7 ≤ (1 - Real.log 2) / 2 := by
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    have hval : (∑ k ∈ Finset.range 5, (1 : ℝ) ^ k / k.factorial) = 65 / 24 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp5 : (2 : ℝ) ^ (7 : ℕ) < Real.exp 5 := by
    have h27 : (2 : ℝ) ^ (7 : ℕ) < (27 / 10 : ℝ) ^ (5 : ℕ) := by norm_num
    have hpow : (27 / 10 : ℝ) ^ (5 : ℕ) < Real.exp 1 ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
    have hmul : Real.exp 1 ^ (5 : ℕ) = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog2 : Real.log 2 ≤ 5 / 7 := by
    have hlog128 : Real.log ((2 : ℝ) ^ (7 : ℕ)) < Real.log (Real.exp 5) :=
      Real.log_lt_log (by norm_num) hexp5
    rw [Real.log_pow, Real.log_exp] at hlog128
    push_cast at hlog128
    linarith
  linarith

/-- Measurability of the failure event `{S₁ | tr.eval r S₁ = false}` for a `StateTree Bool`. -/
theorem measurableSet_stateTree_eval_false (r : ℕ) (tr : StateTree Bool) :
    MeasurableSet {S₁ : Set (ℤ × ℤ) | tr.eval r S₁ = false} := by
  classical
  induction tr with
  | leaf b =>
    cases b
    · convert MeasurableSet.univ using 1; ext S₁; simp [StateTree.eval_leaf]
    · convert MeasurableSet.empty using 1; ext S₁; simp [StateTree.eval_leaf]
  | branch c l isRow L R ihL ihR =>
    let A : Set (Set (ℤ × ℤ)) := {S₁ | (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁}
    have hmA : MeasurableSet A := measurableSet_subset_finset (lotSeg r c l isRow)
    have heq : {S₁ : Set (ℤ × ℤ) | (StateTree.branch c l isRow L R).eval r S₁ = false} =
        (A ∩ {S₁ | L.eval r S₁ = false}) ∪ (Aᶜ ∩ {S₁ | R.eval r S₁ = false}) := by
      ext S₁
      simp only [StateTree.eval_branch, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, A]
      by_cases h : (lotSeg r c l isRow : Set (ℤ × ℤ)) ⊆ S₁ <;> simp [h]
    rw [heq]
    exact (hmA.inter ihL).union (hmA.compl.inter ihR)

/-- **Adaptive lot-tree Chernoff bound**: if `tr` queries only fresh lots outside $U$ and every
`false` leaf has at least `minSteps` queries and at most `maxLefts` filled lots with
$\mathrm{maxLefts} \le \frac{1}{2} \mathrm{minSteps} \cdot (p')^{r - 1}$, then for any measurable
$U$-box event $E$,
$\mathbb{P}_{p'}(E \cap \{\mathrm{tr.eval} = \mathrm{false}\}) \le \mathbb{P}_{p'}(E) \exp(-
\mathrm{minSteps} \cdot (p')^{r - 1} / 7)$. -/
theorem lotTree_chernoff_bound {r m minSteps maxLefts : ℕ}
    (p' : unitInterval) {U : Finset (ℕ × ℕ)} {tr : StateTree Bool}
    (hfresh : tr.FreshWith m (fun _ _ ↦ True) U)
    (hb : HasFailBounds minSteps maxLefts 0 0 tr)
    (hmax : (maxLefts : ℝ) ≤ (minSteps : ℝ) * (p' : ℝ) ^ (r - 1) / 2)
    {E : Set (Set (ℤ × ℤ))} (hmE : MeasurableSet E) (hE : DependsOnBoxes r U E) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p')).real (E ∩ {S₁ | tr.eval r S₁ = false}) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p')).real E *
        Real.exp (-((minSteps : ℝ) * (p' : ℝ) ^ (r - 1)) / 7) := by
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  let F : Set (Set (ℤ × ℤ)) := E ∩ {S₁ | tr.eval r S₁ = false}
  have hmF : MeasurableSet F := hmE.inter (measurableSet_stateTree_eval_false r tr)
  have hint_const : Integrable (F.indicator fun _ ↦ (1 / 2 : ℝ) ^ maxLefts) μ :=
    (integrable_const _).indicator hmF
  have hint_score : Integrable (E.indicator (treeFailScore r tr)) μ :=
    integrable_indicator_treeFailScore r tr p' hmE
  have hpt : ∀ S₁, F.indicator (fun _ ↦ (1 / 2 : ℝ) ^ maxLefts) S₁ ≤
      E.indicator (treeFailScore r tr) S₁ := by
    intro S₁
    by_cases hS : S₁ ∈ F
    · have hSE : S₁ ∈ E := hS.1
      have hSev : tr.eval r S₁ = false := hS.2
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hSE]
      simpa using (treeFailScore_ge_of_eval_false 0 0 tr S₁ hb hSev).1
    · rw [Set.indicator_of_notMem hS]
      exact Set.indicator_nonneg (fun S _ ↦ treeFailScore_nonneg r tr S) S₁
  have hmono := integral_mono hint_const hint_score hpt
  rw [integral_indicator_const _ hmF, smul_eq_mul] at hmono
  have hint_le := integral_indicator_treeFailScore_le p' 0 0 U tr E hfresh hb hmE hE
  rw [Nat.sub_zero] at hint_le
  have hprob_le : μ.real F ≤
      μ.real E * ((2 : ℝ) ^ maxLefts * (1 - (p' : ℝ) ^ (r - 1) / 2) ^ minSteps) := by
    have hmul := mul_le_mul_of_nonneg_left (hmono.trans hint_le)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ maxLefts)
    have h2 : (2 : ℝ) ^ maxLefts * (μ.real F * (1 / 2 : ℝ) ^ maxLefts) = μ.real F := by
      rw [mul_left_comm, ← mul_pow]; norm_num
    linarith [show (2 : ℝ) ^ maxLefts * (μ.real E * (1 - (p' : ℝ) ^ (r - 1) / 2) ^ minSteps) =
        μ.real E * ((2 : ℝ) ^ maxLefts * (1 - (p' : ℝ) ^ (r - 1) / 2) ^ minSteps) by ring]
  refine hprob_le.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  let q : ℝ := (p' : ℝ) ^ (r - 1)
  have hq0 : 0 ≤ q := pow_nonneg (unitInterval.nonneg p') _
  have hq1 : q ≤ 1 := pow_le_one₀ (unitInterval.nonneg p') (unitInterval.le_one p')
  have hexp1 : (2 : ℝ) ^ maxLefts = Real.exp ((maxLefts : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have hexp2 : (1 - q / 2) ^ minSteps ≤ Real.exp (-((minSteps : ℝ) * q / 2)) := by
    calc
      (1 - q / 2) ^ minSteps ≤ (Real.exp (-(q / 2))) ^ minSteps :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-((minSteps : ℝ) * q / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_prod : (2 : ℝ) ^ maxLefts * (1 - q / 2) ^ minSteps ≤
      Real.exp ((maxLefts : ℝ) * Real.log 2 - (minSteps : ℝ) * q / 2) := by
    calc
      (2 : ℝ) ^ maxLefts * (1 - q / 2) ^ minSteps
        ≤ Real.exp ((maxLefts : ℝ) * Real.log 2) * Real.exp (-((minSteps : ℝ) * q / 2)) := by
          rw [hexp1]
          exact mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
      _ = Real.exp ((maxLefts : ℝ) * Real.log 2 - (minSteps : ℝ) * q / 2) := by
          rw [← Real.exp_add, sub_eq_add_neg]
  refine hexp_prod.trans (Real.exp_le_exp.mpr ?_)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmq_nn : 0 ≤ (minSteps : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
  have h1 : (maxLefts : ℝ) * Real.log 2 - (minSteps : ℝ) * q / 2 ≤
      ((minSteps : ℝ) * q / 2) * Real.log 2 - (minSteps : ℝ) * q / 2 := by
    nlinarith [hmax]
  have h2 : ((minSteps : ℝ) * q / 2) * Real.log 2 - (minSteps : ℝ) * q / 2 =
      -((minSteps : ℝ) * q) * ((1 - Real.log 2) / 2) := by ring
  have h3 :
      -((minSteps : ℝ) * q) * ((1 - Real.log 2) / 2) ≤ -((minSteps : ℝ) * q) * (1 / 7) := by
    have := mul_le_mul_of_nonneg_left one_div_two_sub_log_two_div_two_ge hmq_nn
    linarith
  linarith

end StateTreeChernoff

end Papers.arxiv_2305_04378
