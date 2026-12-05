module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Johnson, Andrew Lavengood-Ryan,
   "Analysis and Algorithmic Construction of Self-Assembled DNA Complexes", arXiv:2310.04398 (v1),
   https://arxiv.org/abs/2310.04398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04398.ConstructionMatrix

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrum Parameterization, Universal Graph Orders, and Half-Edge Realization

This module formalizes Section 3.0 (`Results.tex` lines 1--134) of Cory Johnson and Andrew
Lavengood-Ryan, *Analysis and Algorithmic Construction of Self-Assembled DNA Complexes*
(`arXiv:2310.04398v1`), together with the general half-edge bijection multigraph builder for
three-tile single-bond-type pots.

We establish cohesive-end polarity-swap duality via orientation reversal, compute the reduced
row-echelon form and rational spectrum $\mathcal{S}(P)$ of the three-tile single-bond-type pot
$P = \{\{a^{e_1}\}, \{\hat{a}^{e_2}\}, \{\hat{a}\}\}$, construct the three universal families of
realizable graph orders ($q + r + 1$ via Euclidean division, $1 + e_1$, and $e_1 + e_2$) alongside
their $P = \{\{a^9\}, \{\hat{a}^6\}, \{\hat{a}\}\}$ specializations and the universal bound
$2 \le m_P$, and provide the explicit half-edge bijection constructor `graphOfHalfEdgeEquiv`
underlying Section 4's connected graph algorithms.

## Main declarations

* `Papers.«arxiv-2310.04398».Tile.dual`, `Papers.«arxiv-2310.04398».AssemblyDesign.reverse`,
  `Papers.«arxiv-2310.04398».singleBondDualTiles`, `Papers.«arxiv-2310.04398».singleBondDualPot`,
  `Papers.«arxiv-2310.04398».realizesWithDist_singleBondTiles_iff_dual`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_iff_dual`: polarity-swap symmetry via
  orientation reversal.
* `Papers.«arxiv-2310.04398».singleBondRrefMatrix`,
  `Papers.«arxiv-2310.04398».constructionMatrix_singleBondTiles_iff_rref`,
  `Papers.«arxiv-2310.04398».spectrum_singleBondTiles`: reduced row-echelon system and rational
  spectrum of `singleBondTiles`.
* `Papers.«arxiv-2310.04398».divAlg_mem_spectrum_singleBondTiles`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_div_add_mod`,
  `Papers.«arxiv-2310.04398».star_mem_spectrum_singleBondTiles`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_one_add`,
  `Papers.«arxiv-2310.04398».lcm_mem_spectrum_singleBondTiles`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_add`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_nine_six`,
  `Papers.«arxiv-2310.04398».two_le_minOrder_singleBondPot`: universal realizable orders,
  $e_1 = 9$, $e_2 = 6$ specialization, and minimum-order lower bound $2 \le m_P$.
* `Papers.«arxiv-2310.04398».inHalfEdgeVertex`, `Papers.«arxiv-2310.04398».graphOfHalfEdgeEquiv`,
  `Papers.«arxiv-2310.04398».realizesWithDist_of_halfEdgeEquiv`: multigraph construction from a
  half-edge bijection `Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃`.

## Source correspondence

Source file: `Results.tex` (`\label{sec:Results}`, lines 1--134):

* Polarity-swap remark (`Results.tex` line 3): `Tile.dual`, `AssemblyDesign.reverse`,
  `singleBondDualTiles`, `singleBondDualPot`, `realizesWithDist_singleBondTiles_iff_dual`,
  `realizes_singleBondPot_iff_dual`, `realizesOrder_singleBondPot_iff_dual`.
* `\label{lem:SpectrumofP}`, `\label{equ:conmat}`, `\label{lem1equ1}`, `\label{lem1equ3}`,
  `\label{lem1equ4}`, `\label{lem1equ5}` (`Results.tex` lines 13--42):
  `singleBondRrefMatrix`, `constructionMatrix_singleBondTiles_iff_eqs`,
  `constructionMatrix_singleBondTiles_iff_rref`, `spectrum_singleBondTiles`.
* `\label{ex:DivAlgGraph}`, `\label{ex:StarGraph}`, `\label{ex:lcmGraph}`,
  `\label{ex:threegraphsinO(P)}` (`Results.tex` lines 49--131):
  `divAlg_mem_spectrum_singleBondTiles`, `exists_realizesWithDist_singleBondTiles_divAlg`,
  `realizesOrder_singleBondPot_div_add_mod`, `star_mem_spectrum_singleBondTiles`,
  `exists_realizesWithDist_singleBondTiles_star`, `realizesOrder_singleBondPot_one_add`,
  `lcm_mem_spectrum_singleBondTiles`, `exists_realizesWithDist_singleBondTiles_lcm`,
  `realizesOrder_singleBondPot_add`, `exists_loopless_realizes_singleBondPot_nine_six`,
  `realizesOrder_singleBondPot_nine_six`, `realizesOrder_nonempty_singleBondPot`,
  `two_le_minOrder_singleBondPot`.
-/

public section

namespace Papers.arxiv_2310_04398

open Set Graph
open scoped BigOperators Graph

universe u v w

/-! ### Polarity-Swap Symmetry via Orientation Reversal -/

namespace Tile

variable {ι : Type w}

/-- Polarity-dual tile obtained by replacing every cohesive-end arm with its complement, swapping
unhatted cohesive-ends $a_i$ and hatted cohesive-ends $\hat{a}_i$. -/
def dual (t : Tile ι) : Tile ι := ⟨t.arms.map CohesiveEnd.complement⟩

theorem dual_def (t : Tile ι) : t.dual = ⟨t.arms.map CohesiveEnd.complement⟩ := (rfl)
@[simp, grind =] theorem arms_dual (t : Tile ι) :
    t.dual.arms = t.arms.map CohesiveEnd.complement := (rfl)
@[simp, grind =] theorem armCount_dual (t : Tile ι) : t.dual.armCount = t.armCount := by
  simp [armCount_def]

@[simp, grind =] theorem unhatCount_dual (t : Tile ι) (i : ι) :
    t.dual.unhatCount i = t.hatCount i := by
  classical
  rw [unhatCount_eq_count, hatCount_eq_count, arms_dual, ← CohesiveEnd.complement_hat i]
  exact Multiset.count_map_eq_count' CohesiveEnd.complement t.arms
    CohesiveEnd.complement_involutive.injective (.hat i)

@[simp, grind =] theorem hatCount_dual (t : Tile ι) (i : ι) :
    t.dual.hatCount i = t.unhatCount i := by
  classical
  rw [hatCount_eq_count, unhatCount_eq_count, arms_dual, ← CohesiveEnd.complement_unhat i]
  exact Multiset.count_map_eq_count' CohesiveEnd.complement t.arms
    CohesiveEnd.complement_involutive.injective (.unhat i)

@[simp, grind =] theorem dual_dual (t : Tile ι) : t.dual.dual = t := by
  apply ext_of_counts <;> intro i <;> simp

theorem dual_involutive : Function.Involutive (dual (ι := ι)) := dual_dual
@[simp] theorem dual_inj {t₁ t₂ : Tile ι} : t₁.dual = t₂.dual ↔ t₁ = t₂ :=
  dual_involutive.injective.eq_iff
@[simp, grind =] theorem dual_pureUnhat (i : ι) (k : ℕ) : (pureUnhat i k).dual = pureHat i k := by
  ext : 1; simp
@[simp, grind =] theorem dual_pureHat (i : ι) (k : ℕ) : (pureHat i k).dual = pureUnhat i k := by
  ext : 1; simp

end Tile

namespace AssemblyDesign

variable {α : Type u} {β : Type v} {ι : Type w} {G : Graph α β}

/-- Reverse the orientation of every edge in an assembly design while retaining bond-edge types,
exchanging outgoing ($a_i$) and incoming ($\hat{a}_i$) cohesive-ends at every vertex. -/
def reverse (d : AssemblyDesign G ι) : AssemblyDesign G ι where
  orientation := d.orientation.reverse
  bondType := d.bondType

theorem reverse_def (d : AssemblyDesign G ι) :
    d.reverse = ⟨d.orientation.reverse, d.bondType⟩ := (rfl)
@[simp, grind =] theorem reverse_orientation (d : AssemblyDesign G ι) :
    d.reverse.orientation = d.orientation.reverse := (rfl)
@[simp, grind =] theorem reverse_bondType (d : AssemblyDesign G ι) :
    d.reverse.bondType = d.bondType := (rfl)
@[simp, grind =] theorem reverse_reverse (d : AssemblyDesign G ι) : d.reverse.reverse = d := by
  ext : 1 <;> simp

@[simp] theorem tileAt_reverse (d : AssemblyDesign G ι) (hE : E(G).Finite) (v : V(G)) :
    d.reverse.tileAt v = (d.tileAt v).dual := by
  apply Tile.ext_of_counts <;> intro i
  · rw [d.reverse.unhatCount_tileAt hE, Tile.unhatCount_dual, d.hatCount_tileAt hE]
    simp only [reverse_orientation, reverse_bondType, Orientation.reverse_tail]
  · rw [d.reverse.hatCount_tileAt hE, Tile.hatCount_dual, d.unhatCount_tileAt hE]
    simp only [reverse_orientation, reverse_bondType, Orientation.reverse_head]

@[simp] theorem tileCount_reverse_dual (d : AssemblyDesign G ι) (hE : E(G).Finite) (t : Tile ι) :
    d.reverse.tileCount t.dual = d.tileCount t := by
  rw [tileCount_def, tileCount_def]; congr 1; ext v; simp [d.tileAt_reverse hE]

end AssemblyDesign

/-- Polarity-swapped three-tile family `({â^{e₁}}, {a^{e₂}}, {a})` over `Unit`, obtained from
`singleBondTiles e₁ e₂` by swapping the roles of $a$ and $\hat{a}$. -/
def singleBondDualTiles (e₁ e₂ : ℕ) : Fin 3 → Tile Unit :=
  ![Tile.pureHat () e₁, Tile.pureUnhat () e₂, Tile.pureUnhat () 1]

theorem singleBondDualTiles_def (e₁ e₂ : ℕ) :
    singleBondDualTiles e₁ e₂ =
      ![Tile.pureHat () e₁, Tile.pureUnhat () e₂, Tile.pureUnhat () 1] := (rfl)
@[simp, grind =] theorem singleBondDualTiles_zero (e₁ e₂ : ℕ) :
    singleBondDualTiles e₁ e₂ 0 = Tile.pureHat () e₁ := (rfl)
@[simp, grind =] theorem singleBondDualTiles_one (e₁ e₂ : ℕ) :
    singleBondDualTiles e₁ e₂ 1 = Tile.pureUnhat () e₂ := (rfl)
@[simp, grind =] theorem singleBondDualTiles_two (e₁ e₂ : ℕ) :
    singleBondDualTiles e₁ e₂ 2 = Tile.pureUnhat () 1 := (rfl)

/-- Polarity-swapped three-tile pot $P' = \{\{\hat{a}^{e_1}\}, \{a^{e_2}\}, \{a\}\}$ over `Unit`. -/
def singleBondDualPot (e₁ e₂ : ℕ) : Set (Tile Unit) := Set.range (singleBondDualTiles e₁ e₂)

theorem singleBondDualPot_def (e₁ e₂ : ℕ) :
    singleBondDualPot e₁ e₂ = Set.range (singleBondDualTiles e₁ e₂) := (rfl)
@[simp] theorem dual_singleBondTiles (e₁ e₂ : ℕ) (j : Fin 3) :
    (singleBondTiles e₁ e₂ j).dual = singleBondDualTiles e₁ e₂ j := by fin_cases j <;> simp
@[simp] theorem dual_singleBondDualTiles (e₁ e₂ : ℕ) (j : Fin 3) :
    (singleBondDualTiles e₁ e₂ j).dual = singleBondTiles e₁ e₂ j := by fin_cases j <;> simp

private theorem realizesWithDist_dual_of_realizesWithDist {α : Type u} {β : Type v} {ι : Type w}
    {p : ℕ} {tiles : Fin p → Tile ι} {G : Graph α β} {R : Fin p → ℕ}
    (h : RealizesWithDist tiles G R) :
    RealizesWithDist (fun j ↦ (tiles j).dual) G R := by
  rw [realizesWithDist_def] at h ⊢
  obtain ⟨hVf, hVne, hEf, d, hv, hcount⟩ := h
  refine ⟨hVf, hVne, hEf, d.reverse, fun v ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hv v; exact ⟨j, by simp [d.tileAt_reverse hEf, hj]⟩
  · simpa using (d.tileCount_reverse_dual hEf (tiles j)).trans (hcount j)

/-- Polarity-swap invariance of tile-distribution realization: reversing edge orientations exchanges
`singleBondTiles e₁ e₂` and `singleBondDualTiles e₁ e₂` on any multigraph `G` with the same tile
distribution `R`. -/
theorem realizesWithDist_singleBondTiles_iff_dual {α : Type u} {β : Type v} {e₁ e₂ : ℕ}
    {G : Graph α β} {R : Fin 3 → ℕ} :
    RealizesWithDist (singleBondTiles e₁ e₂) G R ↔
      RealizesWithDist (singleBondDualTiles e₁ e₂) G R := by
  have h₁ := funext (dual_singleBondTiles e₁ e₂)
  have h₂ := funext (dual_singleBondDualTiles e₁ e₂)
  exact ⟨fun h ↦ h₁ ▸ realizesWithDist_dual_of_realizesWithDist h,
    fun h ↦ h₂ ▸ realizesWithDist_dual_of_realizesWithDist h⟩

/-- Polarity-swap invariance of pot realization between `singleBondPot e₁ e₂` and
`singleBondDualPot e₁ e₂`. -/
theorem realizes_singleBondPot_iff_dual {α : Type u} {β : Type v} {e₁ e₂ : ℕ} {G : Graph α β} :
    Realizes (singleBondPot e₁ e₂) G ↔ Realizes (singleBondDualPot e₁ e₂) G := by
  rw [singleBondPot_def, singleBondDualPot_def]
  exact ⟨fun h ↦ let ⟨_, hR⟩ := h.exists_realizesWithDist
      (realizesWithDist_singleBondTiles_iff_dual.mp hR).realizes,
    fun h ↦ let ⟨_, hR⟩ := h.exists_realizesWithDist
      (realizesWithDist_singleBondTiles_iff_dual.mpr hR).realizes⟩

/-- Polarity-swap invariance of realized orders between `singleBondPot` and `singleBondDualPot`. -/
theorem realizesOrder_singleBondPot_iff_dual {e₁ e₂ n : ℕ} :
    RealizesOrder (singleBondPot e₁ e₂) n ↔ RealizesOrder (singleBondDualPot e₁ e₂) n := by
  simp only [realizesOrder_def, realizes_singleBondPot_iff_dual]

/-! ### Reduced Row-Echelon Matrix and Spectrum of `singleBondTiles` -/

/-- Reduced row-echelon matrix $\mathrm{rref}(M_P)$ of `singleBondTiles e₁ e₂`:
$\begin{bmatrix} 1 & 0 & \frac{e_2 - 1}{e_1 + e_2} & \frac{e_2}{e_1 + e_2} \\
0 & 1 & \frac{e_1 + 1}{e_1 + e_2} & \frac{e_1}{e_1 + e_2} \end{bmatrix}$ over $\mathbb{Q}$. -/
def singleBondRrefMatrix (e₁ e₂ : ℕ) : Matrix (Fin 1 ⊕ Unit) (Fin 3 ⊕ Unit) ℚ :=
  Matrix.of fun
    | .inl _, .inl 0 => 1 | .inl _, .inl 1 => 0
    | .inl _, .inl 2 => ((e₂ : ℚ) - 1) / ((e₁ : ℚ) + e₂)
    | .inl _, .inr () => (e₂ : ℚ) / ((e₁ : ℚ) + e₂)
    | .inr (), .inl 0 => 0 | .inr (), .inl 1 => 1
    | .inr (), .inl 2 => ((e₁ : ℚ) + 1) / ((e₁ : ℚ) + e₂)
    | .inr (), .inr () => (e₁ : ℚ) / ((e₁ : ℚ) + e₂)

theorem singleBondRrefMatrix_def (e₁ e₂ : ℕ) :
    singleBondRrefMatrix e₁ e₂ = Matrix.of fun
      | .inl _, .inl 0 => 1 | .inl _, .inl 1 => 0
      | .inl _, .inl 2 => ((e₂ : ℚ) - 1) / ((e₁ : ℚ) + e₂)
      | .inl _, .inr () => (e₂ : ℚ) / ((e₁ : ℚ) + e₂)
      | .inr (), .inl 0 => 0 | .inr (), .inl 1 => 1
      | .inr (), .inl 2 => ((e₁ : ℚ) + 1) / ((e₁ : ℚ) + e₂)
      | .inr (), .inr () => (e₁ : ℚ) / ((e₁ : ℚ) + e₂) := (rfl)
@[simp, grind =] theorem singleBondRrefMatrix_inl_zero (e₁ e₂ : ℕ) (i : Fin 1) :
    singleBondRrefMatrix e₁ e₂ (.inl i) (.inl 0) = 1 := (rfl)
@[simp, grind =] theorem singleBondRrefMatrix_inl_one (e₁ e₂ : ℕ) (i : Fin 1) :
    singleBondRrefMatrix e₁ e₂ (.inl i) (.inl 1) = 0 := (rfl)
@[simp, grind =] theorem singleBondRrefMatrix_inl_two (e₁ e₂ : ℕ) (i : Fin 1) :
    singleBondRrefMatrix e₁ e₂ (.inl i) (.inl 2) = ((e₂ : ℚ) - 1) / ((e₁ : ℚ) + e₂) := (rfl)
@[simp, grind =] theorem singleBondRrefMatrix_inl_inr (e₁ e₂ : ℕ) (i : Fin 1) :
    singleBondRrefMatrix e₁ e₂ (.inl i) (.inr ()) = (e₂ : ℚ) / ((e₁ : ℚ) + e₂) := (rfl)
@[simp, grind =] theorem singleBondRrefMatrix_inr_zero (e₁ e₂ : ℕ) :
    singleBondRrefMatrix e₁ e₂ (.inr ()) (.inl 0) = 0 := (rfl)
@[simp, grind =] theorem singleBondRrefMatrix_inr_one (e₁ e₂ : ℕ) :
    singleBondRrefMatrix e₁ e₂ (.inr ()) (.inl 1) = 1 := (rfl)
@[simp, grind =] theorem singleBondRrefMatrix_inr_two (e₁ e₂ : ℕ) :
    singleBondRrefMatrix e₁ e₂ (.inr ()) (.inl 2) = ((e₁ : ℚ) + 1) / ((e₁ : ℚ) + e₂) := (rfl)
@[simp, grind =] theorem singleBondRrefMatrix_inr_inr (e₁ e₂ : ℕ) :
    singleBondRrefMatrix e₁ e₂ (.inr ()) (.inr ()) = (e₁ : ℚ) / ((e₁ : ℚ) + e₂) := (rfl)

/-- For `0 < e₁` and `0 < e₂`, a vector `r : Fin 3 → ℚ` satisfies the linear equations of the
augmented construction matrix `constructionMatrix (fun _ : Fin 1 ↦ ()) (singleBondTiles e₁ e₂)` if
and only if its first two coordinates are given in terms of `r 2` by the solved row-reduced formulas
$r_0 = \frac{e_2 - (e_2 - 1) r_2}{e_1 + e_2}$ and $r_1 = \frac{e_1 - (e_1 + 1) r_2}{e_1 + e_2}$. -/
theorem constructionMatrix_singleBondTiles_iff_eqs {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (r : Fin 3 → ℚ) :
    (∀ row : Fin 1 ⊕ Unit,
      ∑ j : Fin 3,
        constructionMatrix (fun _ : Fin 1 ↦ ()) (singleBondTiles e₁ e₂) row (.inl j) * r j =
          constructionMatrix (fun _ : Fin 1 ↦ ()) (singleBondTiles e₁ e₂) row (.inr ())) ↔
      r 0 = ((e₂ : ℚ) - ((e₂ : ℚ) - 1) * r 2) / ((e₁ : ℚ) + e₂) ∧
        r 1 = ((e₁ : ℚ) - ((e₁ : ℚ) + 1) * r 2) / ((e₁ : ℚ) + e₂) := by
  have hsum_pos : (0 : ℚ) < (e₁ : ℚ) + e₂ := by positivity
  have hsum_ne : (e₁ : ℚ) + e₂ ≠ 0 := hsum_pos.ne'
  constructor
  · intro hrow
    have h0 := hrow (.inl 0); have h1 := hrow (.inr ())
    rw [Fin.sum_univ_three] at h0 h1
    simp only [constructionMatrix_inl_inl, constructionMatrix_inl_inr,
      constructionMatrix_inr_inl, constructionMatrix_inr_inr,
      singleBondTiles_zero, singleBondTiles_one, singleBondTiles_two,
      Tile.netCharge_pureUnhat_self, Tile.netCharge_pureHat_self,
      Nat.cast_one, Int.cast_natCast, Int.cast_neg, Int.cast_one, one_mul] at h0 h1
    exact ⟨by field_simp [hsum_ne]; linear_combination h0 + (e₂ : ℚ) * h1,
      by field_simp [hsum_ne]; linear_combination -h0 + (e₁ : ℚ) * h1⟩
  · rintro ⟨hr0, hr1⟩ row
    rcases row with i | ⟨⟨⟩⟩
    · fin_cases i; rw [Fin.sum_univ_three]
      simp only [constructionMatrix_inl_inl, constructionMatrix_inl_inr,
        singleBondTiles_zero, singleBondTiles_one, singleBondTiles_two,
        Tile.netCharge_pureUnhat_self, Tile.netCharge_pureHat_self,
        Nat.cast_one, Int.cast_natCast, Int.cast_neg, Int.cast_one, hr0, hr1]
      field_simp [hsum_ne]; ring
    · rw [Fin.sum_univ_three]
      simp only [constructionMatrix_inr_inl, constructionMatrix_inr_inr, one_mul, hr0, hr1]
      field_simp [hsum_ne]; ring

/-- Equivalence between the linear system of `constructionMatrix` for `singleBondTiles e₁ e₂` and
the linear system of its reduced row-echelon matrix `singleBondRrefMatrix e₁ e₂` (`0 < e₁`,
`0 < e₂`). -/
theorem constructionMatrix_singleBondTiles_iff_rref {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (r : Fin 3 → ℚ) :
    (∀ row : Fin 1 ⊕ Unit,
      ∑ j : Fin 3,
        constructionMatrix (fun _ : Fin 1 ↦ ()) (singleBondTiles e₁ e₂) row (.inl j) * r j =
          constructionMatrix (fun _ : Fin 1 ↦ ()) (singleBondTiles e₁ e₂) row (.inr ())) ↔
      (∀ row : Fin 1 ⊕ Unit,
        ∑ j : Fin 3, singleBondRrefMatrix e₁ e₂ row (.inl j) * r j =
          singleBondRrefMatrix e₁ e₂ row (.inr ())) := by
  rw [constructionMatrix_singleBondTiles_iff_eqs he₁ he₂]
  have hsum_pos : (0 : ℚ) < (e₁ : ℚ) + e₂ := by positivity
  have hsum_ne : (e₁ : ℚ) + e₂ ≠ 0 := hsum_pos.ne'
  constructor
  · rintro ⟨hr0, hr1⟩ row
    rcases row with i | ⟨⟨⟩⟩
    · fin_cases i; rw [Fin.sum_univ_three]
      simp only [singleBondRrefMatrix_inl_zero, singleBondRrefMatrix_inl_one,
        singleBondRrefMatrix_inl_two, singleBondRrefMatrix_inl_inr, one_mul, zero_mul, add_zero,
        hr0]
      field_simp [hsum_ne]; ring
    · rw [Fin.sum_univ_three]
      simp only [singleBondRrefMatrix_inr_zero, singleBondRrefMatrix_inr_one,
        singleBondRrefMatrix_inr_two, singleBondRrefMatrix_inr_inr, zero_mul, one_mul, zero_add,
        hr1]
      field_simp [hsum_ne]; ring
  · intro hrow
    have h0 := hrow (.inl 0); have h1 := hrow (.inr ())
    rw [Fin.sum_univ_three] at h0 h1
    simp only [singleBondRrefMatrix_inl_zero, singleBondRrefMatrix_inl_one,
      singleBondRrefMatrix_inl_two, singleBondRrefMatrix_inl_inr,
      singleBondRrefMatrix_inr_zero, singleBondRrefMatrix_inr_one,
      singleBondRrefMatrix_inr_two, singleBondRrefMatrix_inr_inr,
      one_mul, zero_mul, add_zero, zero_add] at h0 h1
    constructor <;> field_simp [hsum_ne] at h0 h1 ⊢ <;> linarith

/-- Rational spectrum parameterization for `singleBondTiles e₁ e₂` (`0 < e₁`, `1 ≤ e₂`):
$\mathcal{S}(P) = \{\frac{1}{k(e_1 + e_2)} \langle k e_2 - (e_2 - 1) z, k e_1 - (e_1 + 1) z,
(e_1 + e_2) z \rangle \mid k \in \mathbb{Z}^+,\;
z \in \mathbb{Q} \cap [0, \frac{k e_1}{e_1 + 1}]\}$. -/
theorem spectrum_singleBondTiles {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 ≤ e₂) :
    spectrum (singleBondTiles e₁ e₂) =
      {r | ∃ k : ℕ, 0 < k ∧ ∃ z : ℚ, 0 ≤ z ∧ z ≤ (k * e₁ : ℚ) / (e₁ + 1) ∧
        r = ![(k * e₂ - (e₂ - 1) * z) / (k * (e₁ + e₂)),
              (k * e₁ - (e₁ + 1) * z) / (k * (e₁ + e₂)),
              ((e₁ + e₂) * z) / (k * (e₁ + e₂))]} := by
  have hbonds : ∀ j : Fin 3, ∀ c ∈ (singleBondTiles e₁ e₂ j).arms,
      c.bondType ∈ Set.range (fun _ : Fin 1 ↦ ()) := fun _ _ _ ↦ ⟨0, rfl⟩
  have hsum_pos : (0 : ℚ) < (e₁ : ℚ) + e₂ := by positivity
  have hsum_ne : (e₁ : ℚ) + e₂ ≠ 0 := hsum_pos.ne'
  have he₁1_pos : (0 : ℚ) < (e₁ : ℚ) + 1 := by positivity
  ext r; rw [Set.mem_ofPred_eq]; constructor
  · intro hr
    obtain ⟨hr01, hrows⟩ := (mem_spectrum_iff_constructionMatrix (fun _ : Fin 1 ↦ ())
      (singleBondTiles e₁ e₂) hbonds r).mp hr
    obtain ⟨hr0_eq, hr1_eq⟩ := (constructionMatrix_singleBondTiles_iff_eqs he₁ he₂ r).mp hrows
    have hr1_nonneg : 0 ≤ r 1 := (hr01 1).1
    have hz_ub : r 2 ≤ ((1 : ℕ) * e₁ : ℚ) / (e₁ + 1) := by
      rw [hr1_eq, div_nonneg_iff] at hr1_nonneg
      rcases hr1_nonneg with ⟨_, _⟩ | ⟨_, _⟩
      · rw [le_div_iff₀ he₁1_pos]; push_cast; linarith
      · linarith
    refine ⟨1, Nat.zero_lt_one, r 2, (hr01 2).1, hz_ub, funext fun j ↦ ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, one_mul, hr0_eq]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one,
        one_mul, hr1_eq]
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Nat.cast_one, one_mul]; field_simp [hsum_ne]
  · rintro ⟨k, hk, z, hz0, hzk, rfl⟩
    refine mem_spectrum_iff_nonneg.mpr ?_
    have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
    have hden_pos : (0 : ℚ) < (k : ℚ) * (e₁ + e₂) := mul_pos hk_pos hsum_pos
    have hden_ne : (k : ℚ) * (e₁ + e₂) ≠ 0 := hden_pos.ne'
    have hze1 : ((e₁ : ℚ) + 1) * z ≤ (k : ℚ) * e₁ := by linarith [(le_div_iff₀ he₁1_pos).mp hzk]
    have hzk_lt : z ≤ k := le_of_mul_le_mul_left (by linarith) he₁1_pos
    have he₂_ge : (1 : ℚ) ≤ e₂ := by exact_mod_cast he₂
    have hz_e2 : ((e₂ : ℚ) - 1) * z ≤ (k : ℚ) * e₂ := by
      calc ((e₂ : ℚ) - 1) * z ≤ ((e₂ : ℚ) - 1) * k :=
            mul_le_mul_of_nonneg_left hzk_lt (sub_nonneg.mpr he₂_ge)
        _ ≤ (k : ℚ) * e₂ := by linarith
    refine ⟨fun j ↦ ?_, ?_, fun ⟨⟩ ↦ ?_⟩
    · fin_cases j
      · exact div_nonneg (sub_nonneg.mpr hz_e2) hden_pos.le
      · exact div_nonneg (sub_nonneg.mpr hze1) hden_pos.le
      · exact div_nonneg (mul_nonneg hsum_pos.le hz0) hden_pos.le
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      field_simp [hden_ne]; ring
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, singleBondTiles_zero, singleBondTiles_one, singleBondTiles_two,
        Tile.netCharge_pureUnhat_self, Tile.netCharge_pureHat_self, Nat.cast_one,
        Int.cast_natCast, Int.cast_neg, Int.cast_one]
      field_simp [hden_ne]; ring

/-! ### Three Universal Realizable Graph Orders and Order-5/10/15 Specialization -/

/-- Euclidean-division spectrum witness (`k = 1`, `z = r / (q + r + 1)` with `q = e₁ / e₂` and
`r = e₁ % e₂`): the proportion vector `![1 / (q + r + 1), q / (q + r + 1), r / (q + r + 1)]`
belongs to `spectrum (singleBondTiles e₁ e₂)` whenever `0 < e₁` and `1 ≤ e₂`. -/
theorem divAlg_mem_spectrum_singleBondTiles {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 ≤ e₂) :
    ![1 / (((e₁ / e₂ : ℕ) : ℚ) + ((e₁ % e₂ : ℕ) : ℚ) + 1),
      ((e₁ / e₂ : ℕ) : ℚ) / (((e₁ / e₂ : ℕ) : ℚ) + ((e₁ % e₂ : ℕ) : ℚ) + 1),
      ((e₁ % e₂ : ℕ) : ℚ) / (((e₁ / e₂ : ℕ) : ℚ) + ((e₁ % e₂ : ℕ) : ℚ) + 1)] ∈
        spectrum (singleBondTiles e₁ e₂) := by
  rw [spectrum_singleBondTiles he₁ he₂, Set.mem_ofPred_eq]
  set q : ℕ := e₁ / e₂; set r : ℕ := e₁ % e₂
  have hdiv : e₂ * q + r = e₁ := Nat.div_add_mod e₁ e₂
  have hdiv_q : (e₂ : ℚ) * q + r = e₁ := by exact_mod_cast hdiv
  have hqr_pos : (0 : ℚ) < (q : ℚ) + r + 1 := by positivity
  have hqr_ne : (q : ℚ) + r + 1 ≠ 0 := hqr_pos.ne'
  have he₁1_pos : (0 : ℚ) < (e₁ : ℚ) + 1 := by positivity
  have hsum_pos : (0 : ℚ) < (e₁ : ℚ) + e₂ := by positivity
  have hsum_ne : (e₁ : ℚ) + e₂ ≠ 0 := hsum_pos.ne'
  have hr_le : (r : ℚ) ≤ e₁ := by exact_mod_cast (show r ≤ e₁ by omega)
  refine ⟨1, Nat.zero_lt_one, (r : ℚ) / ((q : ℚ) + r + 1), by positivity, ?_, funext fun j ↦ ?_⟩
  · rw [div_le_div_iff₀ hqr_pos he₁1_pos]; push_cast
    linarith [show (0 : ℚ) ≤ (e₁ : ℚ) * q by positivity]
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, one_mul]
      field_simp [hqr_ne, hsum_ne]; rw [← hdiv_q]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one,
        one_mul]
      field_simp [hqr_ne, hsum_ne]; rw [← hdiv_q]; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Nat.cast_one, one_mul]
      field_simp [hqr_ne, hsum_ne]

private theorem exists_loopless_realizesWithDist_singleBondTiles {e₁ e₂ : ℕ}
    (he₁ : 0 < e₁) (he₂ : 1 < e₂) {x y z n : ℕ} (hpos : 0 < n) (hn : x + y + z = n)
    (hbal : e₁ * x = e₂ * y + z) :
    ∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = n ∧
        RealizesWithDist (singleBondTiles e₁ e₂) G ![x, y, z] := by
  have hpos' : 0 < (![x, y, z] : Fin 3 → ℕ) 0 + ![x, y, z] 1 + ![x, y, z] 2 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; omega
  have hbal' : e₁ * (![x, y, z] : Fin 3 → ℕ) 0 =
      e₂ * ![x, y, z] 1 + ![x, y, z] 2 := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] using hbal
  obtain ⟨α, β, G, hR⟩ :=
    (exists_realizesWithDist_singleBondTiles_iff he₁ he₂ ![x, y, z]).mpr ⟨hpos', hbal'⟩
  have hreal : Realizes (singleBondPot e₁ e₂) G := singleBondPot_def e₁ e₂ ▸ hR.realizes
  have hs := (hR.order_and_balance_of_singleBondTiles he₁ he₂).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hs
  exact ⟨α, β, G, hreal.loopless_of_singleBondPot, by omega, hR⟩

/-- For `0 < e₁` and `1 < e₂`, `singleBondTiles e₁ e₂` realizes a loopless multigraph of order
`e₁ / e₂ + e₁ % e₂ + 1` with tile distribution `![1, e₁ / e₂, e₁ % e₂]`. -/
theorem exists_realizesWithDist_singleBondTiles_divAlg {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    ∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = e₁ / e₂ + e₁ % e₂ + 1 ∧
        RealizesWithDist (singleBondTiles e₁ e₂) G ![1, e₁ / e₂, e₁ % e₂] :=
  exists_loopless_realizesWithDist_singleBondTiles he₁ he₂ (Nat.succ_pos _) (by omega)
    ((mul_one e₁).trans (Nat.div_add_mod e₁ e₂).symm)

/-- Euclidean-division order realization: for `0 < e₁` and `1 < e₂`, `singleBondPot e₁ e₂` realizes
a multigraph of order `e₁ / e₂ + e₁ % e₂ + 1`. -/
theorem realizesOrder_singleBondPot_div_add_mod {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    RealizesOrder (singleBondPot e₁ e₂) (e₁ / e₂ + e₁ % e₂ + 1) := by
  obtain ⟨_, _, _, _, hcard, hR⟩ := exists_realizesWithDist_singleBondTiles_divAlg he₁ he₂
  exact (singleBondPot_def e₁ e₂ ▸ hR.realizes).realizesOrder_of_eq hcard

/-- Star-graph spectrum witness (`k = 1`, `z = e₁ / (1 + e₁)`): the proportion vector
`![1 / (1 + e₁), 0, e₁ / (1 + e₁)]` belongs to `spectrum (singleBondTiles e₁ e₂)` whenever
`0 < e₁` and `1 ≤ e₂`. -/
theorem star_mem_spectrum_singleBondTiles {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 ≤ e₂) :
    ![1 / (1 + (e₁ : ℚ)), 0, (e₁ : ℚ) / (1 + e₁)] ∈ spectrum (singleBondTiles e₁ e₂) := by
  rw [spectrum_singleBondTiles he₁ he₂, Set.mem_ofPred_eq]
  have he₁1_pos : (0 : ℚ) < 1 + e₁ := by positivity
  have he₁1_ne : (1 : ℚ) + e₁ ≠ 0 := he₁1_pos.ne'
  have hsum_pos : (0 : ℚ) < (e₁ : ℚ) + e₂ := by positivity
  have hsum_ne : (e₁ : ℚ) + e₂ ≠ 0 := hsum_pos.ne'
  refine ⟨1, Nat.zero_lt_one, (e₁ : ℚ) / (1 + e₁), by positivity, ?_, funext fun j ↦ ?_⟩
  · rw [Nat.cast_one, one_mul, show (1 : ℚ) + e₁ = (e₁ : ℚ) + 1 from add_comm _ _]
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, one_mul]
      field_simp [he₁1_ne, hsum_ne]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one,
        one_mul]
      field_simp [he₁1_ne, hsum_ne]; ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Nat.cast_one, one_mul]; field_simp [he₁1_ne, hsum_ne]

/-- For `0 < e₁` and `1 < e₂`, `singleBondTiles e₁ e₂` realizes a loopless multigraph of order
`1 + e₁` with tile distribution `![1, 0, e₁]`. -/
theorem exists_realizesWithDist_singleBondTiles_star {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    ∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = 1 + e₁ ∧
        RealizesWithDist (singleBondTiles e₁ e₂) G ![1, 0, e₁] :=
  exists_loopless_realizesWithDist_singleBondTiles he₁ he₂ (by omega) (by omega) (by omega)

/-- Star-order realization: for `0 < e₁` and `1 < e₂`, `singleBondPot e₁ e₂` realizes a multigraph
of order `1 + e₁`. -/
theorem realizesOrder_singleBondPot_one_add {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    RealizesOrder (singleBondPot e₁ e₂) (1 + e₁) := by
  obtain ⟨_, _, _, _, hcard, hR⟩ := exists_realizesWithDist_singleBondTiles_star he₁ he₂
  exact (singleBondPot_def e₁ e₂ ▸ hR.realizes).realizesOrder_of_eq hcard

/-- Two-tile balance spectrum witness (`k = 1`, `z = 0`): the proportion vector
`![e₂ / (e₁ + e₂), e₁ / (e₁ + e₂), 0]` belongs to `spectrum (singleBondTiles e₁ e₂)` whenever
`0 < e₁` and `1 ≤ e₂`. -/
theorem lcm_mem_spectrum_singleBondTiles {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 ≤ e₂) :
    ![(e₂ : ℚ) / (e₁ + e₂), (e₁ : ℚ) / (e₁ + e₂), 0] ∈ spectrum (singleBondTiles e₁ e₂) := by
  rw [spectrum_singleBondTiles he₁ he₂, Set.mem_ofPred_eq]
  exact ⟨1, Nat.zero_lt_one, 0, le_rfl, by positivity, funext fun j ↦ by fin_cases j <;> simp⟩

/-- For `0 < e₁` and `1 < e₂`, `singleBondTiles e₁ e₂` realizes a loopless multigraph of order
`e₁ + e₂` with tile distribution `![e₂, e₁, 0]`. -/
theorem exists_realizesWithDist_singleBondTiles_lcm {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    ∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = e₁ + e₂ ∧
        RealizesWithDist (singleBondTiles e₁ e₂) G ![e₂, e₁, 0] :=
  exists_loopless_realizesWithDist_singleBondTiles he₁ he₂ (by omega) (by omega) (by ring)

/-- Sum-of-exponents order realization: for `0 < e₁` and `1 < e₂`, `singleBondPot e₁ e₂` realizes a
multigraph of order `e₁ + e₂`. -/
theorem realizesOrder_singleBondPot_add {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    RealizesOrder (singleBondPot e₁ e₂) (e₁ + e₂) := by
  obtain ⟨_, _, _, _, hcard, hR⟩ := exists_realizesWithDist_singleBondTiles_lcm he₁ he₂
  exact (singleBondPot_def e₁ e₂ ▸ hR.realizes).realizesOrder_of_eq hcard

/-- Explicit loopless multigraph realizations of orders `5`, `10`, and `15` for
$P = \{\{a^9\}, \{\hat{a}^6\}, \{\hat{a}\}\}$ (`singleBondPot 9 6`). -/
theorem exists_loopless_realizes_singleBondPot_nine_six :
    (∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = 5 ∧ Realizes (singleBondPot 9 6) G) ∧
    (∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = 10 ∧ Realizes (singleBondPot 9 6) G) ∧
    (∃ (α β : Type) (G : Graph α β),
      G.Loopless ∧ V(G).ncard = 15 ∧ Realizes (singleBondPot 9 6) G) := by
  obtain ⟨α₁, β₁, G₁, hl₁, hc₁, hR₁⟩ :=
    exists_realizesWithDist_singleBondTiles_divAlg (by decide : 0 < 9) (by decide : 1 < 6)
  obtain ⟨α₂, β₂, G₂, hl₂, hc₂, hR₂⟩ :=
    exists_realizesWithDist_singleBondTiles_star (by decide : 0 < 9) (by decide : 1 < 6)
  obtain ⟨α₃, β₃, G₃, hl₃, hc₃, hR₃⟩ :=
    exists_realizesWithDist_singleBondTiles_lcm (by decide : 0 < 9) (by decide : 1 < 6)
  exact ⟨⟨α₁, β₁, G₁, hl₁, hc₁, singleBondPot_def 9 6 ▸ hR₁.realizes⟩,
    ⟨α₂, β₂, G₂, hl₂, hc₂, singleBondPot_def 9 6 ▸ hR₂.realizes⟩,
    ⟨α₃, β₃, G₃, hl₃, hc₃, singleBondPot_def 9 6 ▸ hR₃.realizes⟩⟩

/-- Specialization to $P = \{\{a^9\}, \{\hat{a}^6\}, \{\hat{a}\}\}$: `singleBondPot 9 6` realizes
orders `5`, `10`, and `15`. -/
theorem realizesOrder_singleBondPot_nine_six :
    RealizesOrder (singleBondPot 9 6) 5 ∧
      RealizesOrder (singleBondPot 9 6) 10 ∧ RealizesOrder (singleBondPot 9 6) 15 :=
  ⟨by simpa using realizesOrder_singleBondPot_div_add_mod (by decide : 0 < 9) (by decide : 1 < 6),
    by simpa using realizesOrder_singleBondPot_one_add (by decide : 0 < 9) (by decide : 1 < 6),
    by simpa using realizesOrder_singleBondPot_add (by decide : 0 < 9) (by decide : 1 < 6)⟩

/-- For `0 < e₁` and `1 < e₂`, the set of graph orders realized by `singleBondPot e₁ e₂` is
nonempty. -/
theorem realizesOrder_nonempty_singleBondPot {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    {n : ℕ | RealizesOrder (singleBondPot e₁ e₂) n}.Nonempty :=
  ⟨1 + e₁, realizesOrder_singleBondPot_one_add he₁ he₂⟩

/-- Every multigraph realized by `singleBondPot e₁ e₂` (`0 < e₁`, `1 < e₂`) has at least `2`
vertices; hence `2 ≤ minOrder (singleBondPot e₁ e₂)`. -/
theorem two_le_minOrder_singleBondPot {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    2 ≤ minOrder (singleBondPot e₁ e₂) := by
  have hmem := minOrder_mem (realizesOrder_nonempty_singleBondPot he₁ he₂)
  obtain ⟨hn_pos, x, y, z, hsum, hbal⟩ := (realizesOrder_singleBondPot_iff he₁ he₂ _).mp hmem
  rcases x with _ | x <;> rcases y with _ | y <;> nlinarith

/-! ### Half-Edge Bijection Multigraph Builder for `singleBondTiles` -/

section HalfEdgeEquiv

/-- Target vertex in `Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃` owning an incoming $\hat{a}$-half-edge in
`(Fin R₂ × Fin e₂) ⊕ Fin R₃`: `Sum.inl (j, q)` belongs to the `j`-th copy of $t_2$, and
`Sum.inr l` belongs to the `l`-th copy of $t_3$. -/
def inHalfEdgeVertex {R₁ R₂ R₃ e₂ : ℕ} :
    (Fin R₂ × Fin e₂) ⊕ Fin R₃ → Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃
  | .inl (j, _) => .inr (.inl j)
  | .inr l => .inr (.inr l)

theorem inHalfEdgeVertex_def {R₁ R₂ R₃ e₂ : ℕ} (y : (Fin R₂ × Fin e₂) ⊕ Fin R₃) :
    inHalfEdgeVertex (R₁ := R₁) y =
      match y with | .inl (j, _) => .inr (.inl j) | .inr l => .inr (.inr l) := (rfl)

@[simp, grind =]
theorem inHalfEdgeVertex_inl {R₁ R₂ R₃ e₂ : ℕ} (jq : Fin R₂ × Fin e₂) :
    inHalfEdgeVertex (R₁ := R₁) (.inl jq : (Fin R₂ × Fin e₂) ⊕ Fin R₃) = .inr (.inl jq.1) := (rfl)

@[simp, grind =]
theorem inHalfEdgeVertex_inr {R₁ R₂ R₃ e₂ : ℕ} (l : Fin R₃) :
    inHalfEdgeVertex (R₁ := R₁) (.inr l : (Fin R₂ × Fin e₂) ⊕ Fin R₃) = .inr (.inr l) := (rfl)

@[simp]
theorem inHalfEdgeVertex_ne_inl {R₁ R₂ R₃ e₂ : ℕ} (y : (Fin R₂ × Fin e₂) ⊕ Fin R₃) (i : Fin R₁) :
    inHalfEdgeVertex y ≠ .inl i := by
  rcases y with ⟨j, q⟩ | l <;> simp

/-- Multigraph on `Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃` with edge type `Fin R₁ × Fin e₁` induced by a
half-edge bijection `π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃`: edge `(i, p)` is directed
from the `i`-th copy of $t_1$ (`Sum.inl i`) to `inHalfEdgeVertex (π (i, p))`. -/
def graphOfHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃) :
    Graph (Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) (Fin R₁ × Fin e₁) :=
  ofDirectedEdges (fun e ↦ .inl e.1) (fun e ↦ inHalfEdgeVertex (π e))

theorem graphOfHalfEdgeEquiv_def {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃) :
    graphOfHalfEdgeEquiv π =
      ofDirectedEdges (fun e ↦ .inl e.1) (fun e ↦ inHalfEdgeVertex (π e)) := (rfl)

@[simp, grind =]
theorem vertexSet_graphOfHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃) :
    V(graphOfHalfEdgeEquiv π) = Set.univ :=
  vertexSet_ofDirectedEdges _ _

@[simp, grind =]
theorem edgeSet_graphOfHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃) :
    E(graphOfHalfEdgeEquiv π) = Set.univ :=
  edgeSet_ofDirectedEdges _ _

@[simp, grind =]
theorem graphOfHalfEdgeEquiv_isLink {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃) (e : Fin R₁ × Fin e₁)
    (x y : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃) :
    (graphOfHalfEdgeEquiv π).IsLink e x y ↔
      (x = .inl e.1 ∧ y = inHalfEdgeVertex (π e)) ∨
        (x = inHalfEdgeVertex (π e) ∧ y = .inl e.1) :=
  ofDirectedEdges_isLink _ _ e x y

private def singleBondVertexIdx {R₁ R₂ R₃ : ℕ} : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃ → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private theorem ncard_univ_subtype_eq_card_filter {X : Type*} [Fintype X] {S : Set X}
    (hS : S = Set.univ) (Q : ↥S → Prop) (P : X → Prop) [DecidablePred P]
    (hQP : ∀ x : ↥S, Q x ↔ P x.1) :
    {x : ↥S | Q x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_congr (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQP x).mp hx⟩))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    fun x hx ↦ ⟨⟨x, hS.symm ▸ trivial⟩, (hQP ⟨x, hS.symm ▸ trivial⟩).mpr
      (Finset.mem_filter.mp hx).2, rfl⟩

/-- Master realization lemma: any half-edge bijection
`π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃` induces a loopless multigraph of order
`R₁ + R₂ + R₃` realizing `singleBondTiles e₁ e₂` with tile distribution `![R₁, R₂, R₃]`
(`0 < e₁`, `1 < e₂`, `0 < R₁ + R₂ + R₃`). -/
theorem realizesWithDist_of_halfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (he₁ : 0 < e₁) (he₂ : 1 < e₂) (hpos : 0 < R₁ + R₂ + R₃)
    (π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃) :
    (graphOfHalfEdgeEquiv π).Loopless ∧
      V(graphOfHalfEdgeEquiv π).ncard = R₁ + R₂ + R₃ ∧
      RealizesWithDist (singleBondTiles e₁ e₂) (graphOfHalfEdgeEquiv π) ![R₁, R₂, R₃] ∧
      Realizes (singleBondPot e₁ e₂) (graphOfHalfEdgeEquiv π) := by
  let src : Fin R₁ × Fin e₁ → Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃ := fun e ↦ .inl e.1
  let tgt : Fin R₁ × Fin e₁ → Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃ := fun e ↦ inHalfEdgeVertex (π e)
  have hloop : (graphOfHalfEdgeEquiv π).Loopless := by
    rw [graphOfHalfEdgeEquiv_def, loopless_ofDirectedEdges_iff]
    exact fun e ↦ (inHalfEdgeVertex_ne_inl (π e) e.1).symm
  have hcard : V(graphOfHalfEdgeEquiv π).ncard = R₁ + R₂ + R₃ := by
    rw [vertexSet_graphOfHalfEdgeEquiv, Set.ncard_univ, Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hVne : V(graphOfHalfEdgeEquiv π).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (hcard.symm ▸ hpos)
  let G := graphOfHalfEdgeEquiv π
  let d : AssemblyDesign G Unit := ⟨ofDirectedEdgesOrientation src tgt, fun _ ↦ ()⟩
  have htile : ∀ v : V(G), d.tileAt v = singleBondTiles e₁ e₂ (singleBondVertexIdx v.1) := by
    rintro ⟨v, _⟩
    apply Tile.ext_of_counts <;> intro ⟨⟩
    · rw [d.unhatCount_tileAt (Set.toFinite _),
        ncard_univ_subtype_eq_card_filter (edgeSet_graphOfHalfEdgeEquiv π) _
          (fun e : Fin R₁ × Fin e₁ ↦ src e = v)
          (fun _ ↦ (and_iff_left rfl).trans Subtype.ext_iff)]
      rcases v with i | (j | l)
      · simp only [src, Sum.inl.injEq, singleBondVertexIdx, Fin.isValue, singleBondTiles_zero,
          Tile.unhatCount_pureUnhat_self]
        rw [Finset.card_filter, Fintype.sum_prod_type]
        simp [apply_ite Finset.card]
      · simp [src, singleBondVertexIdx]
      · simp [src, singleBondVertexIdx]
    · rw [d.hatCount_tileAt (Set.toFinite _),
        ncard_univ_subtype_eq_card_filter (edgeSet_graphOfHalfEdgeEquiv π) _
          (fun e : Fin R₁ × Fin e₁ ↦ tgt e = v)
          (fun _ ↦ (and_iff_left rfl).trans Subtype.ext_iff)]
      have hbij : (Finset.univ.filter fun e : Fin R₁ × Fin e₁ ↦ tgt e = v).card =
          (Finset.univ.filter fun y : (Fin R₂ × Fin e₂) ⊕ Fin R₃ ↦
            inHalfEdgeVertex y = v).card := by
        rw [Finset.card_filter, Finset.card_filter]
        exact Fintype.sum_equiv π _ _ fun _ ↦ rfl
      rw [hbij]
      rcases v with i | (j | l)
      · simp [singleBondVertexIdx]
      · simp only [singleBondVertexIdx, Fin.isValue, singleBondTiles_one,
          Tile.hatCount_pureHat_self]
        rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp
      · simp only [singleBondVertexIdx, Fin.isValue, singleBondTiles_two,
          Tile.hatCount_pureHat_self]
        rw [Finset.card_filter, Fintype.sum_sum_type]
        simp
  have hinj := injective_singleBondTiles he₁ he₂
  have hdist : RealizesWithDist (singleBondTiles e₁ e₂) G ![R₁, R₂, R₃] := by
    rw [realizesWithDist_def]
    refine ⟨Set.toFinite _, hVne, Set.toFinite _, d,
      fun v ↦ ⟨singleBondVertexIdx v.1, (htile v).symm⟩, fun m ↦ ?_⟩
    rw [AssemblyDesign.tileCount_def,
      ncard_univ_subtype_eq_card_filter (vertexSet_graphOfHalfEdgeEquiv π) _
        (fun x : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃ ↦ singleBondVertexIdx x = m)
        (fun v ↦ by rw [htile v]; exact hinj.eq_iff)]
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    fin_cases m <;> simp [singleBondVertexIdx]
  exact ⟨hloop, hcard, hdist, singleBondPot_def e₁ e₂ ▸ hdist.realizes⟩

/-- Every $t_3$ vertex `Sum.inr (Sum.inr l)` in `graphOfHalfEdgeEquiv π` is linked to the $t_1$
vertex `Sum.inl (π.symm (Sum.inr l)).1`. -/
theorem isLink_inr_inr_of_halfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃) (l : Fin R₃) :
    (graphOfHalfEdgeEquiv π).IsLink (π.symm (.inr l))
      (.inl (π.symm (.inr l)).1) (.inr (.inr l)) := by
  rw [graphOfHalfEdgeEquiv_isLink]
  exact .inl ⟨rfl, by simp⟩

/-- Connectivity criterion for `graphOfHalfEdgeEquiv π`: if every $t_1$ vertex and every $t_2$
vertex is reachable from a base vertex `v₀`, then the entire multigraph (including all $t_3$
vertices) is connected. -/
theorem connected_graphOfHalfEdgeEquiv {e₁ e₂ R₁ R₂ R₃ : ℕ}
    (π : Fin R₁ × Fin e₁ ≃ (Fin R₂ × Fin e₂) ⊕ Fin R₃)
    (v₀ : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃)
    (ht₁ : ∀ i : Fin R₁, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inl i))
    (ht₂ : ∀ j : Fin R₂, (graphOfHalfEdgeEquiv π).Reachable v₀ (.inr (.inl j))) :
    (graphOfHalfEdgeEquiv π).Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨v₀, trivial⟩, fun x y _ _ ↦ ?_⟩
  have hreach : ∀ z : Fin R₁ ⊕ Fin R₂ ⊕ Fin R₃, (graphOfHalfEdgeEquiv π).Reachable v₀ z := by
    rintro (i | j | l)
    · exact ht₁ i
    · exact ht₂ j
    · exact (ht₁ (π.symm (.inr l)).1).trans (isLink_inr_inr_of_halfEdgeEquiv π l).reachable
  exact (hreach x).symm.trans (hreach y)

end HalfEdgeEquiv

end Papers.arxiv_2310_04398
