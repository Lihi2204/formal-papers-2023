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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Papers.arxiv_2310_04398.Realizes

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Construction Matrices, Rational Spectra, and Canonical Single-Bond Pots

This module formalizes the linear-algebraic and Diophantine pot invariants from Cory Johnson and
Andrew Lavengood-Ryan, *Analysis and Algorithmic Construction of Self-Assembled DNA Complexes*
(`arXiv:2310.04398v1`, Section 2 lines 69--155 and foundational pot definitions of Section 3).

We prove the tile-count conservation and net-charge balance equations, define the augmented
construction matrix $M_P$ (`constructionMatrix`) and rational spectrum $\mathcal{S}(P)$
(`spectrum`), construct realizing multigraphs from rational spectrum solutions, introduce the
minimum realized order $m_P$ (`minOrder`) and lower density bound $\zeta$ (`lowerDensityBound`),
and formalize the canonical three-tile single-bond-type pot
$P = \{\{a^{e_1}\}, \{\hat{a}^{e_2}\}, \{\hat{a}\}\}$ (`singleBondTiles`, `singleBondPot`),
including two explicit nonisomorphic connected order-$4$ realizations for $e_1 = e_2 = 3$.

## Main declarations

* `Papers.«arxiv-2310.04398».constructionMatrix`, `Papers.«arxiv-2310.04398».spectrum`,
  `Papers.«arxiv-2310.04398».mem_spectrum_iff_constructionMatrix`,
  `Papers.«arxiv-2310.04398».exists_realizesWithDist_of_mem_spectrum`: augmented construction
  matrix $M_P$, spectrum $\mathcal{S}(P)$, and multigraph construction from integral spectrum
  multiples.
* `Papers.«arxiv-2310.04398».minOrder`, `Papers.«arxiv-2310.04398».lowerDensitySet`,
  `Papers.«arxiv-2310.04398».lowerDensityBound`: minimum realized graph order $m_P$ and lower
  density threshold $\zeta$.
* `Papers.«arxiv-2310.04398».singleBondTiles`, `Papers.«arxiv-2310.04398».singleBondPot`,
  `Papers.«arxiv-2310.04398».exists_realizesWithDist_singleBondTiles_iff`,
  `Papers.«arxiv-2310.04398».realizesOrder_singleBondPot_iff`: three-tile single-bond-type pot and
  exact Diophantine characterizations.
* `Papers.«arxiv-2310.04398».spectrum_singleBondTiles_three_three`,
  `Papers.«arxiv-2310.04398».ex1StarGraph`, `Papers.«arxiv-2310.04398».ex1MultiGraph`,
  `Papers.«arxiv-2310.04398».not_nonempty_iso_ex1StarGraph_ex1MultiGraph`: spectrum and explicit
  nonisomorphic order-$4$ realizations for $P = \{\{a^3\}, \{\hat{a}^3\}, \{\hat{a}\}\}$.

## Source correspondence

Source files: `DNA_Graphs.tex` (`\label{sec:DNAcomplexes}`) and
`Results.tex` (`\label{sec:Results}`):

* `\label{equ:Rj}`, `\label{equ:sum}`, `\label{defn:spectrum}`, `\label{lem:mintilesprop3}`
  (`DNA_Graphs.tex` lines 69--110):
  `sum_eq_ncard_of_realizesWithDist`, `sum_pos_of_realizesWithDist`,
  `sum_netCharge_eq_zero_of_realizesWithDist`, `constructionMatrix`, `spectrum`,
  `mem_spectrum_iff_constructionMatrix`, `proportion_mem_spectrum_of_realizesWithDist`,
  `exists_realizesWithDist_of_mem_spectrum`, `exists_realizes_of_mem_spectrum`, `minOrder`.
* `\label{ex:canonref}` (`DNA_Graphs.tex` lines 114--154) and `\label{zeta}` (`Results.tex` lines
  1--10, 277--279):
  `lowerDensitySet`, `lowerDensityBound`, `singleBondTiles`, `singleBondPot`,
  `Realizes.loopless_of_singleBondPot`, `Realizes.isBipartite_of_singleBondPot`,
  `exists_realizesWithDist_singleBondTiles_iff`, `realizesOrder_singleBondPot_iff`,
  `spectrum_singleBondTiles_three_three`, `ex1StarGraph`, `ex1MultiGraph`,
  `ex1StarGraph_props`, `ex1MultiGraph_props`, `not_nonempty_iso_ex1StarGraph_ex1MultiGraph`.
-/

public section

namespace Papers.arxiv_2310_04398

open Set Graph
open scoped BigOperators Graph

universe u v w

/-! ### Balance Equations, Construction Matrix, Spectrum, Realization Existence, and Bounds -/

section Spectrum

variable {α : Type u} {β : Type v} {ι : Type w}

private theorem sum_card_filter_eq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (P : X → Prop) [DecidablePred P] :
    (∑ y : Y, (Finset.univ.filter fun x : X ↦ f x = y ∧ P x).card) =
      (Finset.univ.filter P).card := by
  simp only [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hP : P x <;> simp [hP]

private theorem sum_tileCount_nsmul {p : ℕ} {M : Type*} [AddCommMonoid M]
    {tiles : Fin p → Tile ι} (htiles : Function.Injective tiles) {G : Graph α β}
    [Fintype V(G)] (d : AssemblyDesign G ι) (hv : ∀ v : V(G), d.tileAt v ∈ Set.range tiles)
    (g : Tile ι → M) :
    ∑ j : Fin p, d.tileCount (tiles j) • g (tiles j) = ∑ v : V(G), g (d.tileAt v) := by
  classical
  have htc : ∀ j : Fin p,
      d.tileCount (tiles j) = (Finset.univ.filter fun v : V(G) ↦ d.tileAt v = tiles j).card :=
    fun j ↦ by rw [AssemblyDesign.tileCount_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp
  simp_rw [htc, ← Finset.sum_const]
  have hcongr : ∀ j : Fin p,
      (∑ _v ∈ Finset.univ.filter (fun v : V(G) ↦ d.tileAt v = tiles j), g (tiles j)) =
        ∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ d.tileAt v = tiles j), g (d.tileAt v) :=
    fun j ↦ Finset.sum_congr rfl fun v hvj ↦ ((Finset.mem_filter.mp hvj).2).symm ▸ rfl
  simp_rw [hcongr, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  obtain ⟨j₀, hj₀⟩ := hv v
  have hunique : ∀ j : Fin p, (d.tileAt v = tiles j) ↔ j = j₀ :=
    fun j ↦ ⟨fun h ↦ htiles (h.symm.trans hj₀.symm), fun h ↦ h ▸ hj₀.symm⟩
  simp [hunique]

private theorem sum_unhatCount_eq_sum_hatCount {G : Graph α β} [Fintype V(G)]
    (d : AssemblyDesign G ι) (hE : E(G).Finite) (i : ι) :
    ∑ v : V(G), (d.tileAt v).unhatCount i = ∑ v : V(G), (d.tileAt v).hatCount i := by
  classical
  let _ : Fintype E(G) := hE.fintype
  have hu : ∀ v : V(G), (d.tileAt v).unhatCount i =
      (Finset.univ.filter fun e : E(G) ↦ d.orientation.tail e = v ∧ d.bondType e = i).card :=
    fun v ↦ by rw [d.unhatCount_tileAt hE, ← Set.ncard_coe_finset]; congr 1; ext e; simp
  have hh : ∀ v : V(G), (d.tileAt v).hatCount i =
      (Finset.univ.filter fun e : E(G) ↦ d.orientation.head e = v ∧ d.bondType e = i).card :=
    fun v ↦ by rw [d.hatCount_tileAt hE, ← Set.ncard_coe_finset]; congr 1; ext e; simp
  simp_rw [hu, hh]
  rw [sum_card_filter_eq d.orientation.tail (fun e ↦ d.bondType e = i),
    sum_card_filter_eq d.orientation.head (fun e ↦ d.bondType e = i)]

/-- Tile-count conservation: for an injective tile family `tiles`, any realizing tile distribution
`R` sums to `V(G).ncard`. -/
theorem sum_eq_ncard_of_realizesWithDist {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) {G : Graph α β} {R : Fin p → ℕ}
    (hR : RealizesWithDist tiles G R) : ∑ j : Fin p, R j = V(G).ncard := by
  classical
  obtain ⟨hVf, _, _, d, hv, hcount⟩ := (realizesWithDist_def tiles G R).mp hR
  let _ : Fintype V(G) := hVf.fintype
  have hsum := sum_tileCount_nsmul htiles d hv (fun _ ↦ (1 : ℕ))
  simp only [smul_eq_mul, mul_one, hcount, Finset.sum_const, Finset.card_univ] at hsum
  rw [hsum, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Any realizing tile distribution `R` for an injective tile family satisfies `0 < ∑ j, R j`. -/
theorem sum_pos_of_realizesWithDist {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) {G : Graph α β} {R : Fin p → ℕ}
    (hR : RealizesWithDist tiles G R) : 0 < ∑ j : Fin p, R j := by
  obtain ⟨hVf, hVne, _⟩ := (realizesWithDist_def tiles G R).mp hR
  rw [sum_eq_ncard_of_realizesWithDist htiles hR]; exact (Set.ncard_pos hVf).mpr hVne

/-- Net-charge balance equation: for an injective tile family `tiles`, any realizing tile
distribution `R` satisfies $\sum_j R_j z_{i,j} = 0$ for every bond-edge type `i : ι`. -/
theorem sum_netCharge_eq_zero_of_realizesWithDist {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) {G : Graph α β} {R : Fin p → ℕ}
    (hR : RealizesWithDist tiles G R) (i : ι) :
    ∑ j : Fin p, (R j : ℤ) * (tiles j).netCharge i = 0 := by
  classical
  obtain ⟨hVf, _, hEf, d, hv, hcount⟩ := (realizesWithDist_def tiles G R).mp hR
  let _ : Fintype V(G) := hVf.fintype
  have hu := sum_tileCount_nsmul htiles d hv (fun t ↦ t.unhatCount i)
  have hh := sum_tileCount_nsmul htiles d hv (fun t ↦ t.hatCount i)
  simp only [smul_eq_mul, hcount] at hu hh
  have hcast : (∑ j : Fin p, (R j : ℤ) * ((tiles j).unhatCount i : ℤ)) =
      ∑ j : Fin p, (R j : ℤ) * ((tiles j).hatCount i : ℤ) := by
    exact_mod_cast hu.trans ((sum_unhatCount_eq_sum_hatCount d hEf i).trans hh.symm)
  simp_rw [Tile.netCharge_def, mul_sub, Finset.sum_sub_distrib, hcast, sub_self]

/-- The augmented $(m + 1) \times (p + 1)$ construction matrix $M_P$ of `tiles : Fin p → Tile ι`
with respect to bond-edge types `bonds : Fin m → ι`:
$\begin{bmatrix} z_{i,j} & 0 \\ 1 & 1 \end{bmatrix}$ over $\mathbb{Q}$. -/
noncomputable def constructionMatrix {m p : ℕ} (bonds : Fin m → ι) (tiles : Fin p → Tile ι) :
    Matrix (Fin m ⊕ Unit) (Fin p ⊕ Unit) ℚ :=
  Matrix.of fun | .inl i, .inl j => ((tiles j).netCharge (bonds i) : ℚ) | .inl _, .inr () => 0
                | .inr (), .inl _ => 1 | .inr (), .inr () => 1

theorem constructionMatrix_def {m p : ℕ} (bonds : Fin m → ι) (tiles : Fin p → Tile ι) :
    constructionMatrix bonds tiles = Matrix.of fun
      | .inl i, .inl j => ((tiles j).netCharge (bonds i) : ℚ) | .inl _, .inr () => 0
      | .inr (), .inl _ => 1 | .inr (), .inr () => 1 := (rfl)
@[simp, grind =] theorem constructionMatrix_inl_inl {m p : ℕ} (bonds : Fin m → ι)
    (tiles : Fin p → Tile ι) (i : Fin m) (j : Fin p) :
    constructionMatrix bonds tiles (.inl i) (.inl j) = ((tiles j).netCharge (bonds i) : ℚ) := (rfl)
@[simp, grind =] theorem constructionMatrix_inl_inr {m p : ℕ} (bonds : Fin m → ι)
    (tiles : Fin p → Tile ι) (i : Fin m) :
    constructionMatrix bonds tiles (.inl i) (.inr ()) = 0 := (rfl)
@[simp, grind =] theorem constructionMatrix_inr_inl {m p : ℕ} (bonds : Fin m → ι)
    (tiles : Fin p → Tile ι) (j : Fin p) :
    constructionMatrix bonds tiles (.inr ()) (.inl j) = 1 := (rfl)
@[simp, grind =] theorem constructionMatrix_inr_inr {m p : ℕ} (bonds : Fin m → ι)
    (tiles : Fin p → Tile ι) : constructionMatrix bonds tiles (.inr ()) (.inr ()) = 1 := (rfl)

/-- The spectrum $\mathcal{S}(P) \subseteq (\mathbb{Q} \cap [0, 1])^p$ of `tiles : Fin p → Tile ι`:
rational proportion vectors `r` satisfying `0 ≤ r j ≤ 1`, `∑ j, r j = 1`, and zero total net charge
for every bond-edge type `i : ι`. -/
def spectrum {p : ℕ} (tiles : Fin p → Tile ι) : Set (Fin p → ℚ) :=
  {r | (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧ ∑ j, r j = 1 ∧
    ∀ i : ι, ∑ j, r j * ((tiles j).netCharge i : ℚ) = 0}
theorem spectrum_def {p : ℕ} (tiles : Fin p → Tile ι) :
    spectrum tiles = {r | (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧ ∑ j, r j = 1 ∧
      ∀ i : ι, ∑ j, r j * ((tiles j).netCharge i : ℚ) = 0} := (rfl)
@[simp, grind =] theorem mem_spectrum_iff {p : ℕ} {tiles : Fin p → Tile ι} {r : Fin p → ℚ} :
    r ∈ spectrum tiles ↔ (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧ ∑ j, r j = 1 ∧
      ∀ i : ι, ∑ j, r j * ((tiles j).netCharge i : ℚ) = 0 := Iff.rfl
theorem mem_spectrum_iff_nonneg {p : ℕ} {tiles : Fin p → Tile ι} {r : Fin p → ℚ} :
    r ∈ spectrum tiles ↔
      (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 ∧ ∀ i : ι, ∑ j, r j * ((tiles j).netCharge i : ℚ) = 0 := by
  rw [mem_spectrum_iff]
  exact ⟨fun ⟨h01, hs, hb⟩ ↦ ⟨fun j ↦ (h01 j).1, hs, hb⟩, fun ⟨h0, hs, hb⟩ ↦
    ⟨fun j ↦ ⟨h0 j, hs ▸ Finset.single_le_sum (fun k _ ↦ h0 k) (Finset.mem_univ j)⟩, hs, hb⟩⟩

/-- Equivalence between `r ∈ spectrum tiles` and the linear system encoded by the augmented
construction matrix `constructionMatrix bonds tiles`, whenever `bonds` covers all bond-edge types
appearing on `tiles`. -/
theorem mem_spectrum_iff_constructionMatrix {m p : ℕ} (bonds : Fin m → ι)
    (tiles : Fin p → Tile ι)
    (hbonds : ∀ j : Fin p, ∀ c ∈ (tiles j).arms, c.bondType ∈ Set.range bonds) (r : Fin p → ℚ) :
    r ∈ spectrum tiles ↔ (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧ ∀ row : Fin m ⊕ Unit,
      ∑ j : Fin p, constructionMatrix bonds tiles row (.inl j) * r j =
        constructionMatrix bonds tiles row (.inr ()) := by
  rw [mem_spectrum_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hsum, hbal⟩ row ↦ ?_, fun hrow ↦ ?_⟩
  · rcases row with k | ⟨⟨⟩⟩
    · simpa only [constructionMatrix_inl_inl, constructionMatrix_inl_inr, mul_comm] using
        hbal (bonds k)
    · simpa only [constructionMatrix_inr_inl, constructionMatrix_inr_inr, one_mul] using hsum
  · refine ⟨by simpa using hrow (.inr ()), fun i ↦ ?_⟩
    by_cases hi : i ∈ Set.range bonds
    · obtain ⟨k, rfl⟩ := hi
      simpa only [constructionMatrix_inl_inl, constructionMatrix_inl_inr, mul_comm] using
        hrow (.inl k)
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hu := Tile.unhatCount_eq_zero_iff.mpr fun hmem ↦
        hi (CohesiveEnd.bondType_unhat i ▸ hbonds j _ hmem)
      have hh := Tile.hatCount_eq_zero_iff.mpr fun hmem ↦
        hi (CohesiveEnd.bondType_hat i ▸ hbonds j _ hmem)
      simp [Tile.netCharge_def, hu, hh]

/-- For an injective tile family `tiles`, the rational tile-proportion vector
`j ↦ (R j : ℚ) / (V(G).ncard : ℚ)` of any realized multigraph belongs to `spectrum tiles`. -/
theorem proportion_mem_spectrum_of_realizesWithDist {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) {G : Graph α β} {R : Fin p → ℕ}
    (hR : RealizesWithDist tiles G R) :
    (fun j ↦ (R j : ℚ) / (V(G).ncard : ℚ)) ∈ spectrum tiles := by
  rw [mem_spectrum_iff_nonneg]
  obtain ⟨hVf, hVne, _⟩ := (realizesWithDist_def tiles G R).mp hR
  have hn_eq := sum_eq_ncard_of_realizesWithDist htiles hR
  have hn_ne : (V(G).ncard : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((Set.ncard_pos hVf).mpr hVne))
  refine ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, fun i ↦ ?_⟩
  · rw [← Finset.sum_div, ← Nat.cast_sum, hn_eq, div_self hn_ne]
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    have hbal_q : ∑ j : Fin p, (R j : ℚ) * ((tiles j).netCharge i : ℚ) = 0 := by
      exact_mod_cast sum_netCharge_eq_zero_of_realizesWithDist htiles hR i
    rw [hbal_q, zero_div]

private theorem ncard_set_eq_card_filter {X : Type*} [Fintype X] {S : Set X} (hS : S = Set.univ)
    (Q : ↥S → Prop) (P : X → Prop) [DecidablePred P] (hQP : ∀ x : ↥S, Q x ↔ P x.1) :
    {x : ↥S | Q x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_congr (fun x _ ↦ x.1) (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hQP x).mp hx⟩)) (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦
    ⟨⟨x, hS.symm ▸ trivial⟩, (hQP ⟨x, hS.symm ▸ trivial⟩).mpr (Finset.mem_filter.mp hx).2, rfl⟩

private theorem sigma_fin_sum_ite {B V : Type*} [Fintype B] [Fintype V] [DecidableEq V]
    {ι : Type*} [DecidableEq ι] (valB : B → ι) (hval : Function.Injective valB)
    (k : V → ι → ℕ) (v : V) (i₀ : ι) :
    (∑ b : B, ∑ w : V, ∑ _r : Fin (k w (valB b)), if w = v ∧ valB b = i₀ then 1 else 0) =
      if ∃ b : B, valB b = i₀ then k v i₀ else 0 := by
  classical
  have hinner : ∀ b : B,
      (∑ w : V, ∑ _r : Fin (k w (valB b)), if w = v ∧ valB b = i₀ then 1 else 0) =
        if valB b = i₀ then k v i₀ else 0 := fun b ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases hb : valB b = i₀
    · subst hb; simp
    · simp [hb]
  simp_rw [hinner]
  split_ifs with hex
  · obtain ⟨b₀, rfl⟩ := hex; simp_rw [hval.eq_iff]; simp
  · exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun hb ↦ absurd ⟨b, hb⟩ hex

/-- Combinatorial multigraph construction from nonnegative integer tile counts `R`: if `tiles` is
injective, `0 < ∑ j, R j`, and total unhatted and hatted arm counts agree for every `i : ι`, then
there exists a finite nonempty multigraph `G` on `Σ j : Fin p, Fin (R j)` realized by `tiles` with
distribution `R` (loopless whenever every `tiles j` has pure polarity). -/
theorem exists_realizesWithDist_of_balance {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) {R : Fin p → ℕ}
    (hpos : 0 < ∑ j : Fin p, R j)
    (hbal : ∀ i : ι,
      ∑ j : Fin p, R j * (tiles j).unhatCount i = ∑ j : Fin p, R j * (tiles j).hatCount i) :
    ∃ (m : ℕ) (G : Graph (Σ j : Fin p, Fin (R j)) (Fin m)),
      V(G).ncard = ∑ j : Fin p, R j ∧ RealizesWithDist tiles G R ∧
      ((∀ j : Fin p, (tiles j).IsPurePolarity) → G.Loopless) := by
  classical
  let V := Σ j : Fin p, Fin (R j)
  let B : Finset ι :=
    Finset.univ.biUnion fun j : Fin p ↦ (tiles j).arms.toFinset.image CohesiveEnd.bondType
  let OutAt (b : B) := Σ v : V, Fin ((tiles v.1).unhatCount b.1)
  let InAt (b : B) := Σ v : V, Fin ((tiles v.1).hatCount b.1)
  have hcard : ∀ b : B, Fintype.card (OutAt b) = Fintype.card (InAt b) := fun b ↦ by
    simp only [OutAt, InAt, V, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hbal b.1
  let equivAt (b : B) : OutAt b ≃ InAt b := Fintype.equivOfCardEq (hcard b)
  let E := Σ b : B, OutAt b
  let G₀ : Graph V E := ofDirectedEdges (fun e ↦ e.2.1) (fun e ↦ (equivAt e.1 e.2).1)
  let d₀ : AssemblyDesign G₀ ι := ⟨ofDirectedEdgesOrientation _ _, fun e ↦ e.1.1.1⟩
  have hVcard₀ : V(G₀).ncard = ∑ j : Fin p, R j := by
    change (Set.univ : Set V).ncard = ∑ j : Fin p, R j
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp [V]
  have hVne₀ : V(G₀).Nonempty := (Set.ncard_pos (Set.toFinite V(G₀))).mp (hVcard₀.symm ▸ hpos)
  have htile₀ : ∀ u : V(G₀), d₀.tileAt u = tiles u.1.1 := by
    rintro ⟨v, _⟩
    apply Tile.ext_of_counts <;> intro i₀
    · rw [d₀.unhatCount_tileAt (Set.toFinite E(G₀)),
        ncard_set_eq_card_filter (S := E(G₀)) rfl _ (fun e : E ↦ e.2.1 = v ∧ e.1.1 = i₀)
          (fun _ ↦ and_congr_left fun _ ↦ Subtype.ext_iff),
        Finset.card_filter, Fintype.sum_sigma]
      have hstep : ∀ b : B, (∑ x : OutAt b, if x.1 = v ∧ b.1 = i₀ then 1 else 0) =
          ∑ w : V, ∑ _r : Fin ((tiles w.1).unhatCount b.1), if w = v ∧ b.1 = i₀ then 1 else 0 :=
        fun _ ↦ Fintype.sum_sigma _
      simp_rw [hstep]
      rw [sigma_fin_sum_ite Subtype.val Subtype.val_injective
        (fun (w : V) (i : ι) ↦ (tiles w.1).unhatCount i) v i₀]
      split_ifs with hex
      · rfl
      · symm; rw [Tile.unhatCount_eq_zero_iff]; intro hmem
        exact hex ⟨⟨i₀, Finset.mem_biUnion.mpr ⟨v.1, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨.unhat i₀, Multiset.mem_toFinset.mpr hmem,
            CohesiveEnd.bondType_unhat i₀⟩⟩⟩, rfl⟩
    · rw [d₀.hatCount_tileAt (Set.toFinite E(G₀)),
        ncard_set_eq_card_filter (S := E(G₀)) rfl _
          (fun e : E ↦ (equivAt e.1 e.2).1 = v ∧ e.1.1 = i₀)
          (fun _ ↦ and_congr_left fun _ ↦ Subtype.ext_iff),
        Finset.card_filter, Fintype.sum_sigma]
      have hstep : ∀ b : B, (∑ x : OutAt b, if (equivAt b x).1 = v ∧ b.1 = i₀ then 1 else 0) =
          ∑ w : V, ∑ _r : Fin ((tiles w.1).hatCount b.1), if w = v ∧ b.1 = i₀ then 1 else 0 :=
        fun b ↦ (Fintype.sum_equiv (equivAt b) _
          (fun y : InAt b ↦ if y.1 = v ∧ b.1 = i₀ then 1 else 0) fun _ ↦ rfl).trans
          (Fintype.sum_sigma _)
      simp_rw [hstep]
      rw [sigma_fin_sum_ite Subtype.val Subtype.val_injective
        (fun (w : V) (i : ι) ↦ (tiles w.1).hatCount i) v i₀]
      split_ifs with hex
      · rfl
      · symm; rw [Tile.hatCount_eq_zero_iff]; intro hmem
        exact hex ⟨⟨i₀, Finset.mem_biUnion.mpr ⟨v.1, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨.hat i₀, Multiset.mem_toFinset.mpr hmem,
            CohesiveEnd.bondType_hat i₀⟩⟩⟩, rfl⟩
  have hdist₀ : RealizesWithDist tiles G₀ R := by
    rw [realizesWithDist_def]
    refine ⟨Set.toFinite V(G₀), hVne₀, Set.toFinite E(G₀), d₀,
      fun u ↦ ⟨u.1.1, (htile₀ u).symm⟩, fun j ↦ ?_⟩
    rw [AssemblyDesign.tileCount_def,
      ncard_set_eq_card_filter (S := V(G₀)) rfl _ (fun v : V ↦ v.1 = j)
        (fun u ↦ by rw [htile₀ u]; exact htiles.eq_iff),
      Finset.card_filter, Fintype.sum_sigma]
    simp [apply_ite Finset.card]
  let m := Fintype.card E
  let eE : E ≃ Fin m := Fintype.equivFin E
  let G : Graph V (Fin m) :=
    ofDirectedEdges (fun k ↦ (eE.symm k).2.1) (fun k ↦ (equivAt (eE.symm k).1 (eE.symm k).2).1)
  let φ : G₀.Iso G :=
    { vertexEquiv := Equiv.refl _
      edgeEquiv := (Equiv.Set.univ E).trans (eE.trans (Equiv.Set.univ (Fin m)).symm)
      map_isLink_iff e x y := by
        change (x.1 = (eE.symm (eE e.1)).2.1 ∧ y.1 = (equivAt (eE.symm (eE e.1)).1
            (eE.symm (eE e.1)).2).1) ∨
          (x.1 = (equivAt (eE.symm (eE e.1)).1 (eE.symm (eE e.1)).2).1 ∧
            y.1 = (eE.symm (eE e.1)).2.1) ↔ _
        rw [Equiv.symm_apply_apply]; rfl }
  have hdist : RealizesWithDist tiles G R := (realizesWithDist_iff_of_iso φ).mp hdist₀
  exact ⟨m, G, hVcard₀, hdist, fun hpure ↦
    hdist.realizes.loopless_of_isPurePolarity (by rintro _ ⟨j, rfl⟩; exact hpure j)⟩

/-- Spectrum realization with explicit distribution `R`: if `tiles` is injective,
`r ∈ spectrum tiles`, `0 < n`, and `(n : ℚ) * r j = (R j : ℚ)` for all `j`, then there exists a
finite nonempty multigraph `G` of order `n` realizing `tiles` with tile distribution `R` (loopless
whenever every `tiles j` has pure polarity). -/
theorem exists_realizesWithDist_of_mem_spectrum {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) {r : Fin p → ℚ} (hr : r ∈ spectrum tiles)
    {n : ℕ} (hn : 0 < n) {R : Fin p → ℕ} (hR : ∀ j : Fin p, (n : ℚ) * r j = (R j : ℚ)) :
    ∃ (m : ℕ) (G : Graph (Σ j : Fin p, Fin (R j)) (Fin m)),
      V(G).ncard = n ∧ RealizesWithDist tiles G R ∧ Realizes (Set.range tiles) G ∧
      ((∀ j : Fin p, (tiles j).IsPurePolarity) → G.Loopless) := by
  rw [mem_spectrum_iff] at hr
  obtain ⟨_, hsum, hcharge⟩ := hr
  have hsumR_q : ∑ j : Fin p, (R j : ℚ) = (n : ℚ) := by
    simp_rw [← hR, ← Finset.mul_sum, hsum, mul_one]
  have hsumR : ∑ j : Fin p, R j = n := by exact_mod_cast hsumR_q
  have hbal : ∀ i : ι,
      ∑ j : Fin p, R j * (tiles j).unhatCount i = ∑ j : Fin p, R j * (tiles j).hatCount i := by
    intro i
    have hq : ∑ j : Fin p, (R j : ℚ) * ((tiles j).netCharge i : ℚ) = 0 := by
      simp_rw [← hR, mul_assoc, ← Finset.mul_sum, hcharge i, mul_zero]
    have hz : ∑ j : Fin p, (R j : ℤ) * (tiles j).netCharge i = 0 := by exact_mod_cast hq
    simp only [Tile.netCharge_def, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hz
    exact_mod_cast hz
  obtain ⟨m, G, hVcard, hdist, hloop⟩ :=
    exists_realizesWithDist_of_balance htiles (hsumR.symm ▸ hn) hbal
  exact ⟨m, G, hVcard.trans hsumR, hdist, hdist.realizes, hloop⟩

/-- Existential form of spectrum realization: if `tiles` is injective, `r ∈ spectrum tiles`,
`0 < n`, and `(n : ℚ) * r j` is a nonnegative integer for every `j`, then `Set.range tiles`
realizes a multigraph of order `n`. -/
theorem exists_realizes_of_mem_spectrum {p : ℕ} {tiles : Fin p → Tile ι}
    (htiles : Function.Injective tiles) {r : Fin p → ℚ} (hr : r ∈ spectrum tiles)
    {n : ℕ} (hn : 0 < n) (hint : ∀ j : Fin p, ∃ m : ℕ, (n : ℚ) * r j = (m : ℚ)) :
    ∃ (R : Fin p → ℕ) (m : ℕ) (G : Graph (Σ j : Fin p, Fin (R j)) (Fin m)),
      (∀ j : Fin p, (n : ℚ) * r j = (R j : ℚ)) ∧ V(G).ncard = n ∧
      RealizesWithDist tiles G R ∧ Realizes (Set.range tiles) G ∧
      ((∀ j : Fin p, (tiles j).IsPurePolarity) → G.Loopless) := by
  choose R hR using hint
  obtain ⟨m, G, hcard, hdist, hreal, hloop⟩ :=
    exists_realizesWithDist_of_mem_spectrum htiles hr hn hR
  exact ⟨R, m, G, hR, hcard, hdist, hreal, hloop⟩

/-- Minimum order $m_P$ of a multigraph realized by pot `P` (`0` if `{n | RealizesOrder P n}` is
empty). -/
noncomputable def minOrder (P : Set (Tile ι)) : ℕ := sInf {n : ℕ | RealizesOrder P n}
theorem minOrder_def (P : Set (Tile ι)) : minOrder P = sInf {n : ℕ | RealizesOrder P n} := (rfl)
theorem minOrder_mem {P : Set (Tile ι)} (h : {n : ℕ | RealizesOrder P n}.Nonempty) :
    RealizesOrder P (minOrder P) := Nat.sInf_mem h
theorem minOrder_pos {P : Set (Tile ι)} (h : {n : ℕ | RealizesOrder P n}.Nonempty) :
    0 < minOrder P := (minOrder_mem h).pos
theorem minOrder_le_of_realizesOrder {P : Set (Tile ι)} {n : ℕ} (hn : RealizesOrder P n) :
    minOrder P ≤ n := Nat.sInf_le hn

/-- Lower density set $S_P = \{n \in \mathbb{N} \mid n > 0 \wedge \forall k \in \mathbb{N},\;
n + k \text{ is realized by } P\}$. -/
def lowerDensitySet (P : Set (Tile ι)) : Set ℕ := {n | 0 < n ∧ ∀ k : ℕ, RealizesOrder P (n + k)}
theorem lowerDensitySet_def (P : Set (Tile ι)) :
    lowerDensitySet P = {n | 0 < n ∧ ∀ k : ℕ, RealizesOrder P (n + k)} := (rfl)
@[simp, grind =] theorem mem_lowerDensitySet_iff {P : Set (Tile ι)} {n : ℕ} :
    n ∈ lowerDensitySet P ↔ ∀ k : ℕ, RealizesOrder P (n + k) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa using (h 0).pos, h⟩⟩

/-- Lower density bound $\zeta = \min(S_P)$ of pot `P` (`0` if `lowerDensitySet P` is empty). -/
noncomputable def lowerDensityBound (P : Set (Tile ι)) : ℕ := sInf (lowerDensitySet P)
theorem lowerDensityBound_def (P : Set (Tile ι)) :
    lowerDensityBound P = sInf (lowerDensitySet P) := (rfl)
theorem lowerDensityBound_mem {P : Set (Tile ι)} (h : (lowerDensitySet P).Nonempty) :
    lowerDensityBound P ∈ lowerDensitySet P := Nat.sInf_mem h
theorem lowerDensityBound_pos {P : Set (Tile ι)} (h : (lowerDensitySet P).Nonempty) :
    0 < lowerDensityBound P := (lowerDensityBound_mem h).1
theorem lowerDensityBound_le {P : Set (Tile ι)} {n : ℕ} (hn : n ∈ lowerDensitySet P) :
    lowerDensityBound P ≤ n := Nat.sInf_le hn
theorem realizesOrder_of_lowerDensityBound_le {P : Set (Tile ι)}
    (h : (lowerDensitySet P).Nonempty) {m : ℕ} (hm : lowerDensityBound P ≤ m) :
    RealizesOrder P m :=
  Nat.add_sub_of_le hm ▸ (lowerDensityBound_mem h).2 (m - lowerDensityBound P)
theorem minOrder_le_lowerDensityBound {P : Set (Tile ι)} (h : (lowerDensitySet P).Nonempty) :
    minOrder P ≤ lowerDensityBound P :=
  minOrder_le_of_realizesOrder (realizesOrder_of_lowerDensityBound_le h le_rfl)

end Spectrum

/-! ### Three-Tile Single-Bond-Type Pot and Canonical Order-4 Realizations -/

/-- The three-tile family `(t₁, t₂, t₃) = ({a^{e₁}}, {â^{e₂}}, {â})` over `Unit`. -/
def singleBondTiles (e₁ e₂ : ℕ) : Fin 3 → Tile Unit :=
  ![Tile.pureUnhat () e₁, Tile.pureHat () e₂, Tile.pureHat () 1]
theorem singleBondTiles_def (e₁ e₂ : ℕ) :
    singleBondTiles e₁ e₂ = ![Tile.pureUnhat () e₁, Tile.pureHat () e₂, Tile.pureHat () 1] := (rfl)
/-- The three-tile pot $P = \{\{a^{e_1}\}, \{\hat{a}^{e_2}\}, \{\hat{a}\}\}$ over `Unit`. -/
def singleBondPot (e₁ e₂ : ℕ) : Set (Tile Unit) := Set.range (singleBondTiles e₁ e₂)
theorem singleBondPot_def (e₁ e₂ : ℕ) :
    singleBondPot e₁ e₂ = Set.range (singleBondTiles e₁ e₂) := (rfl)
@[simp, grind =] theorem singleBondTiles_zero (e₁ e₂ : ℕ) :
    singleBondTiles e₁ e₂ 0 = Tile.pureUnhat () e₁ := (rfl)
@[simp, grind =] theorem singleBondTiles_one (e₁ e₂ : ℕ) :
    singleBondTiles e₁ e₂ 1 = Tile.pureHat () e₂ := (rfl)
@[simp, grind =] theorem singleBondTiles_two (e₁ e₂ : ℕ) :
    singleBondTiles e₁ e₂ 2 = Tile.pureHat () 1 := (rfl)

/-- Whenever `0 < e₁`, `singleBondPot e₁ e₂` satisfies the complementary-cohesive-end pot axiom. -/
theorem isPot_singleBondPot {e₁ e₂ : ℕ} (he₁ : 0 < e₁) : IsPot (singleBondPot e₁ e₂) := by
  rw [isPot_def, singleBondPot_def]
  rintro _ ⟨j, rfl⟩ c hc; fin_cases j
  · simp only [Fin.zero_eta, singleBondTiles_zero, Tile.arms_pureUnhat] at hc
    obtain rfl : c = .unhat () := Multiset.eq_of_mem_replicate hc
    exact ⟨singleBondTiles e₁ e₂ 2, ⟨2, rfl⟩, by simp⟩
  · simp only [Fin.mk_one, singleBondTiles_one, Tile.arms_pureHat] at hc
    obtain rfl : c = .hat () := Multiset.eq_of_mem_replicate hc
    exact ⟨singleBondTiles e₁ e₂ 0, ⟨0, rfl⟩, by simp [Multiset.mem_replicate, he₁.ne']⟩
  · simp only [Fin.reduceFinMk, singleBondTiles_two, Tile.arms_pureHat] at hc
    obtain rfl : c = .hat () := Multiset.eq_of_mem_replicate hc
    exact ⟨singleBondTiles e₁ e₂ 0, ⟨0, rfl⟩, by simp [Multiset.mem_replicate, he₁.ne']⟩

/-- When `0 < e₁` and `1 < e₂`, the three tiles of `singleBondTiles e₁ e₂` are pairwise distinct. -/
theorem injective_singleBondTiles {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) :
    Function.Injective (singleBondTiles e₁ e₂) := by
  intro i j hij
  have hu := congrArg (fun t ↦ t.unhatCount ()) hij
  have hh := congrArg (fun t ↦ t.hatCount ()) hij
  fin_cases i <;> fin_cases j <;> simp at hu hh <;> omega

@[simp] theorem isPurePolarity_singleBondTiles (e₁ e₂ : ℕ) (j : Fin 3) :
    (singleBondTiles e₁ e₂ j).IsPurePolarity := by fin_cases j <;> simp
theorem Realizes.loopless_of_singleBondPot {α : Type u} {β : Type v} {e₁ e₂ : ℕ}
    {G : Graph α β} (hG : Realizes (singleBondPot e₁ e₂) G) : G.Loopless :=
  hG.loopless_of_isPurePolarity
    (by rw [singleBondPot_def]; rintro _ ⟨j, rfl⟩; exact isPurePolarity_singleBondTiles e₁ e₂ j)
theorem Realizes.isBipartite_of_singleBondPot {α : Type u} {β : Type v} {e₁ e₂ : ℕ}
    {G : Graph α β} (hG : Realizes (singleBondPot e₁ e₂) G) : G.IsBipartite :=
  hG.isBipartite_of_isPurePolarity
    (by rw [singleBondPot_def]; rintro _ ⟨j, rfl⟩; exact isPurePolarity_singleBondTiles e₁ e₂ j)

/-- Necessity of the Diophantine balance equations for any multigraph `G` realized by
`singleBondTiles e₁ e₂` with distribution `R` (`0 < e₁`, `1 < e₂`). -/
theorem RealizesWithDist.order_and_balance_of_singleBondTiles {α : Type u} {β : Type v}
    {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) {G : Graph α β} {R : Fin 3 → ℕ}
    (hR : RealizesWithDist (singleBondTiles e₁ e₂) G R) :
    R 0 + R 1 + R 2 = V(G).ncard ∧ 0 < R 0 + R 1 + R 2 ∧ e₁ * R 0 = e₂ * R 1 + R 2 := by
  have hinj := injective_singleBondTiles he₁ he₂
  have hsum := sum_eq_ncard_of_realizesWithDist hinj hR
  have hpos := sum_pos_of_realizesWithDist hinj hR
  have hbal := sum_netCharge_eq_zero_of_realizesWithDist hinj hR ()
  rw [Fin.sum_univ_three] at hsum hpos hbal
  simp only [singleBondTiles_zero, singleBondTiles_one, singleBondTiles_two,
    Tile.netCharge_pureUnhat_self, Tile.netCharge_pureHat_self, Nat.cast_one] at hbal
  have hbal_nat : e₁ * R 0 = e₂ * R 1 + R 2 := by
    have hz : (e₁ : ℤ) * (R 0 : ℤ) = (e₂ : ℤ) * (R 1 : ℤ) + (R 2 : ℤ) := by
      rw [mul_comm (R 0 : ℤ), mul_comm (R 1 : ℤ)] at hbal; linarith
    exact_mod_cast hz
  exact ⟨hsum, hpos, hbal_nat⟩

/-- Exact Diophantine characterization of realizable tile distributions `R : Fin 3 → ℕ` for
`singleBondTiles e₁ e₂` (`0 < e₁`, `1 < e₂`). -/
theorem exists_realizesWithDist_singleBondTiles_iff {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂)
    (R : Fin 3 → ℕ) :
    (∃ (α β : Type) (G : Graph α β), RealizesWithDist (singleBondTiles e₁ e₂) G R) ↔
      0 < R 0 + R 1 + R 2 ∧ e₁ * R 0 = e₂ * R 1 + R 2 := by
  refine ⟨fun ⟨_, _, _, hR⟩ ↦
    let ⟨_, hpos, hbal⟩ := hR.order_and_balance_of_singleBondTiles he₁ he₂; ⟨hpos, hbal⟩,
    fun ⟨hpos, hbal⟩ ↦ ?_⟩
  have hpos' : 0 < ∑ j : Fin 3, R j := by rwa [Fin.sum_univ_three]
  have hbal' : ∀ i : Unit,
      ∑ j : Fin 3, R j * (singleBondTiles e₁ e₂ j).unhatCount i =
        ∑ j : Fin 3, R j * (singleBondTiles e₁ e₂ j).hatCount i := fun ⟨⟩ ↦ by
    simp only [Fin.sum_univ_three, singleBondTiles_zero, singleBondTiles_one, singleBondTiles_two,
      Tile.unhatCount_pureUnhat_self, Tile.unhatCount_pureHat, Tile.hatCount_pureUnhat,
      Tile.hatCount_pureHat_self]; linarith
  obtain ⟨m, G, _, hdist, _⟩ :=
    exists_realizesWithDist_of_balance (injective_singleBondTiles he₁ he₂) hpos' hbal'
  exact ⟨_, _, G, hdist⟩

/-- Exact Diophantine characterization of orders `n` realized by `singleBondPot e₁ e₂`
(`0 < e₁`, `1 < e₂`). -/
theorem realizesOrder_singleBondPot_iff {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 1 < e₂) (n : ℕ) :
    RealizesOrder (singleBondPot e₁ e₂) n ↔
      0 < n ∧ ∃ x y z : ℕ, x + y + z = n ∧ e₁ * x = e₂ * y + z := by
  constructor
  · rw [realizesOrder_def]
    rintro ⟨α, β, G, hG, rfl⟩
    rw [singleBondPot_def] at hG
    obtain ⟨R, hR⟩ := hG.exists_realizesWithDist
    obtain ⟨hsum, hpos, hbal⟩ := hR.order_and_balance_of_singleBondTiles he₁ he₂
    exact ⟨hsum ▸ hpos, R 0, R 1, R 2, hsum, hbal⟩
  · rintro ⟨_, x, y, z, hsum, hbal⟩
    have hpos : 0 < (![x, y, z] : Fin 3 → ℕ) 0 + ![x, y, z] 1 + ![x, y, z] 2 := by
      change 0 < x + y + z; omega
    obtain ⟨α, β, G, hR⟩ := (exists_realizesWithDist_singleBondTiles_iff he₁ he₂ ![x, y, z]).mpr
      ⟨hpos, hbal⟩
    exact (singleBondPot_def e₁ e₂ ▸ hR.realizes).realizesOrder_of_eq
      ((hR.order_and_balance_of_singleBondTiles he₁ he₂).1.symm.trans hsum)

/-- Rational spectrum parameterization for `singleBondTiles 3 3`
($P = \{\{a^3\}, \{\hat{a}^3\}, \{\hat{a}\}\}$). -/
theorem spectrum_singleBondTiles_three_three :
    spectrum (singleBondTiles 3 3) =
      {r | ∃ k : ℕ, 0 < k ∧ ∃ z : ℚ, 0 ≤ z ∧ z ≤ (3 * k : ℚ) / 4 ∧
        r = ![(3 * k - 2 * z) / (6 * k), (3 * k - 4 * z) / (6 * k), (6 * z) / (6 * k)]} := by
  ext r; rw [mem_spectrum_iff_nonneg, Set.mem_ofPred_eq]; constructor
  · rintro ⟨h0, hsum, hbal⟩
    have hbal0 := hbal ()
    rw [Fin.sum_univ_three] at hsum hbal0
    simp only [singleBondTiles_zero, singleBondTiles_one, singleBondTiles_two,
      Tile.netCharge_pureUnhat_self, Tile.netCharge_pureHat_self, Nat.cast_ofNat, Nat.cast_one,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one] at hbal0
    have hr0 := h0 0; have hr1 := h0 1; have hr2 := h0 2
    refine ⟨1, Nat.zero_lt_one, r 2, hr2, by push_cast; linarith, ?_⟩
    funext j; fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; push_cast; linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast; linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; push_cast; linarith
  · rintro ⟨k, hk, z, hz0, hzk, rfl⟩
    have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
    have h6k_pos : (0 : ℚ) < 6 * k := by linarith
    have h6k_ne : (6 * (k : ℚ)) ≠ 0 := ne_of_gt h6k_pos
    refine ⟨fun j ↦ ?_, ?_, fun ⟨⟩ ↦ ?_⟩
    · fin_cases j <;> exact div_nonneg (by linarith) (le_of_lt h6k_pos)
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [h6k_ne]; ring
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, singleBondTiles_zero, singleBondTiles_one, singleBondTiles_two,
        Tile.netCharge_pureUnhat_self, Tile.netCharge_pureHat_self, Nat.cast_ofNat, Nat.cast_one,
        Int.cast_ofNat, Int.cast_neg, Int.cast_one]; field_simp [h6k_ne]; ring

/-- Order-$4$ star multigraph for $P = \{\{a^3\}, \{\hat{a}^3\}, \{\hat{a}\}\}$ ($k = 1$,
$z = 3 / 4$, distribution `(1, 0, 3)`): vertex `0` has three outgoing edges to leaves `1, 2, 3`. -/
def ex1StarGraph : Graph (Fin 4) (Fin 3) := ofDirectedEdges (fun _ ↦ 0) Fin.succ
/-- Source endpoint map for `ex1MultiGraph` ($k = 1$, $z = 0$, distribution `(2, 2, 0)`). -/
def ex1MultiSrc : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 1]
/-- Target endpoint map for `ex1MultiGraph`, joining `{0, 1}` to `{2, 3}` with multiplicities
`2, 1, 1, 2`. -/
def ex1MultiTgt : Fin 6 → Fin 4 := ![2, 2, 3, 2, 3, 3]
/-- Order-$4$ connected multigraph with parallel edges realized by `singleBondPot 3 3` ($k = 1$,
$z = 0$, distribution `(2, 2, 0)`). -/
def ex1MultiGraph : Graph (Fin 4) (Fin 6) := ofDirectedEdges ex1MultiSrc ex1MultiTgt

private theorem realizesWithDist_ofDirectedEdges_unit {n m : ℕ} (hn : 0 < n)
    (src tgt : Fin m → Fin n) (idx : Fin n → Fin 3) (R : Fin 3 → ℕ)
    (hu : ∀ x : Fin n, (Finset.univ.filter fun e : Fin m ↦ src e = x).card = ![3, 0, 0] (idx x))
    (hh : ∀ x : Fin n, (Finset.univ.filter fun e : Fin m ↦ tgt e = x).card = ![0, 3, 1] (idx x))
    (hR : ∀ j : Fin 3, (Finset.univ.filter fun x : Fin n ↦ idx x = j).card = R j) :
    RealizesWithDist (singleBondTiles 3 3) (ofDirectedEdges src tgt) R := by
  let G := ofDirectedEdges src tgt
  let d : AssemblyDesign G Unit := ⟨ofDirectedEdgesOrientation src tgt, fun _ ↦ ()⟩
  have hu3 : ∀ j : Fin 3, (singleBondTiles 3 3 j).unhatCount () = (![3, 0, 0] : Fin 3 → ℕ) j := by
    intro j; fin_cases j <;> simp
  have hh3 : ∀ j : Fin 3, (singleBondTiles 3 3 j).hatCount () = (![0, 3, 1] : Fin 3 → ℕ) j := by
    intro j; fin_cases j <;> simp
  have htile : ∀ v : V(G), d.tileAt v = singleBondTiles 3 3 (idx v.1) := by
    rintro ⟨x, _⟩; apply Tile.ext_of_counts <;> intro ⟨⟩
    · rw [d.unhatCount_tileAt (Set.toFinite _), hu3, ← hu x]
      exact ncard_set_eq_card_filter rfl _ (fun e : Fin m ↦ src e = x)
        (fun _ ↦ and_iff_left rfl |>.trans Subtype.ext_iff)
    · rw [d.hatCount_tileAt (Set.toFinite _), hh3, ← hh x]
      exact ncard_set_eq_card_filter rfl _ (fun e : Fin m ↦ tgt e = x)
        (fun _ ↦ and_iff_left rfl |>.trans Subtype.ext_iff)
  have hinj := injective_singleBondTiles (by decide : 0 < 3) (by decide : 1 < 3)
  rw [realizesWithDist_def]
  refine ⟨Set.toFinite _, ⟨⟨0, hn⟩, trivial⟩, Set.toFinite _, d, fun v ↦ ⟨idx v.1, (htile v).symm⟩,
    fun j ↦ ?_⟩
  rw [AssemblyDesign.tileCount_def, ← hR j]
  exact ncard_set_eq_card_filter rfl _ (fun x : Fin n ↦ idx x = j)
    (fun v ↦ by rw [htile v]; exact hinj.eq_iff)

/-- `ex1StarGraph` is loopless, connected, of order `4`, and realized by `singleBondTiles 3 3` with
tile distribution `![1, 0, 3]` (hence realized by `singleBondPot 3 3`). -/
theorem ex1StarGraph_props :
    ex1StarGraph.Loopless ∧ ex1StarGraph.Connected ∧ V(ex1StarGraph).ncard = 4 ∧
      RealizesWithDist (singleBondTiles 3 3) ex1StarGraph ![1, 0, 3] ∧
      Realizes (singleBondPot 3 3) ex1StarGraph := by
  have hloop : ex1StarGraph.Loopless := by rw [ex1StarGraph, loopless_ofDirectedEdges_iff]; decide
  have hconn : ex1StarGraph.Connected := by
    rw [connected_iff_forall_reachable]; refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
    have h0 : ∀ z : Fin 4, ex1StarGraph.Reachable 0 z := fun z ↦ by
      fin_cases z
      exacts [Reachable.refl (x := (0 : Fin 4)) trivial,
        (show ex1StarGraph.IsLink 0 0 1 from .inl ⟨rfl, rfl⟩).reachable,
        (show ex1StarGraph.IsLink 1 0 2 from .inl ⟨rfl, rfl⟩).reachable,
        (show ex1StarGraph.IsLink 2 0 3 from .inl ⟨rfl, rfl⟩).reachable]
    exact (h0 x).symm.trans (h0 y)
  have hcard : V(ex1StarGraph).ncard = 4 := by change (Set.univ : Set (Fin 4)).ncard = 4; simp
  have hdist := realizesWithDist_ofDirectedEdges_unit (by decide) (fun _ ↦ 0) Fin.succ
    ![0, 2, 2, 2] ![1, 0, 3] (by decide) (by decide) (by decide)
  exact ⟨hloop, hconn, hcard, hdist, singleBondPot_def 3 3 ▸ hdist.realizes⟩

/-- `ex1MultiGraph` is loopless, connected, of order `4`, and realized by `singleBondTiles 3 3`
with tile distribution `![2, 2, 0]` (hence realized by `singleBondPot 3 3`). -/
theorem ex1MultiGraph_props :
    ex1MultiGraph.Loopless ∧ ex1MultiGraph.Connected ∧ V(ex1MultiGraph).ncard = 4 ∧
      RealizesWithDist (singleBondTiles 3 3) ex1MultiGraph ![2, 2, 0] ∧
      Realizes (singleBondPot 3 3) ex1MultiGraph := by
  have hloop : ex1MultiGraph.Loopless := by rw [ex1MultiGraph, loopless_ofDirectedEdges_iff]; decide
  have hconn : ex1MultiGraph.Connected := by
    rw [connected_iff_forall_reachable]; refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
    have h02 := (show ex1MultiGraph.IsLink 0 0 2 from .inl ⟨rfl, rfl⟩).reachable
    have h03 := (show ex1MultiGraph.IsLink 2 0 3 from .inl ⟨rfl, rfl⟩).reachable
    have h12 := (show ex1MultiGraph.IsLink 3 1 2 from .inl ⟨rfl, rfl⟩).reachable
    have h0 : ∀ z : Fin 4, ex1MultiGraph.Reachable 0 z := fun z ↦ by
      fin_cases z; exacts [Reachable.refl (x := (0 : Fin 4)) trivial, h02.trans h12.symm, h02, h03]
    exact (h0 x).symm.trans (h0 y)
  have hcard : V(ex1MultiGraph).ncard = 4 := by change (Set.univ : Set (Fin 4)).ncard = 4; simp
  have hdist := realizesWithDist_ofDirectedEdges_unit (by decide) ex1MultiSrc ex1MultiTgt
    ![0, 0, 1, 1] ![2, 2, 0] (by decide) (by decide) (by decide)
  exact ⟨hloop, hconn, hcard, hdist, singleBondPot_def 3 3 ▸ hdist.realizes⟩

/-- The two connected order-$4$ multigraphs `ex1StarGraph` and `ex1MultiGraph` realized by
`singleBondPot 3 3` are nonisomorphic (they have $3$ and $6$ edges respectively). -/
theorem not_nonempty_iso_ex1StarGraph_ex1MultiGraph :
    ¬ Nonempty (ex1StarGraph.Iso ex1MultiGraph) := by
  rintro ⟨φ⟩; have hcard := Nat.card_congr φ.edgeEquiv
  have h3 : Nat.card E(ex1StarGraph) = 3 := by simp [ex1StarGraph]
  have h6 : Nat.card E(ex1MultiGraph) = 6 := by simp [ex1MultiGraph]
  omega

end Papers.arxiv_2310_04398
