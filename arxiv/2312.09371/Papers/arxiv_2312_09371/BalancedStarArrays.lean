module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09371.PartIFactors
public import Papers.arxiv_2312_09371.AlmostFactorsOdd
public import Papers.arxiv_2312_09371.AlmostFactorsEven

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Section 5: Part II $5$-Star Factors and Balanced Star Arrays

This module formalizes Section 5 (Lemma 5.1 and Lemmas 5.2–5.7) of Jehyun Lee and Melissa
Keranen, *Uniformly resolvable decompositions of $K_v - I$ into $5$-stars* (`arXiv:2312.09371v1`),
under standard Lean axioms.

Given a Part I cyclic base `5`-star factor `B : PartIBaseFactor g` on `v = 6 * g` vertices and a
family of balanced star arrays `T : ∀ i : Fin 6, BalancedStarArray B i` partitioning the
non-`0 (mod 6)` forward differences on each residue class `V_i`, each row of `T_i^2` generates a
uniform `5`-star factor by `+ 6s (mod 6g)` shifts, completing the Part I factors into a `5`-star
factor decomposition of `K_{6g} - I`. Whenever `(6 * g) % 30 = 12`, any structured almost
`5`-star factor blueprint `bp : AlmostFactorBlueprint g t` canonically induces balanced star
arrays for all `i : Fin 6`, yielding all six residue classes `v = 180m + 42, 102, 162, 72, 12,
132`.

## Main declarations

- `Papers.arxiv_2312_09371.BalancedStarArray.partIIBaseStar`,
  `Papers.arxiv_2312_09371.BalancedStarArray.partIIShiftedStar`,
  `Papers.arxiv_2312_09371.BalancedStarArray.partIIFactor`,
  `Papers.arxiv_2312_09371.BalancedStarArray.isUniformFactor_partIIFactor`:
  Part II `5`-star blocks and uniform `5`-star factors from rows of `T_i^2`.
- `Papers.arxiv_2312_09371.partII_starFactorDecomp`,
  `Papers.arxiv_2312_09371.partII_decomp_of_balancedStarArrays`:
  Part II `5`-star factor decomposition of `K_{6g} - I`.
- `Papers.arxiv_2312_09371.AlmostFactorBlueprint.balancedStarArray`,
  `Papers.arxiv_2312_09371.AlmostFactorBlueprint.exists_balancedStarArrays`,
  `Papers.arxiv_2312_09371.AlmostFactorBlueprint.hasKvMinusIDecomp`:
  master balanced star array builder for `(6 * g) % 30 = 12`.
- `Papers.arxiv_2312_09371.balancedStarArrays_t1`,
  `Papers.arxiv_2312_09371.balancedStarArrays_t5`,
  `Papers.arxiv_2312_09371.balancedStarArrays_t3`,
  `Papers.arxiv_2312_09371.balancedStarArrays_t0`,
  `Papers.arxiv_2312_09371.balancedStarArrays_t2`,
  `Papers.arxiv_2312_09371.balancedStarArrays_t4`, and existential counterparts
  `exists_balancedStarArrays_t1` through `exists_balancedStarArrays_t4`.

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Section 5, lines 862–1054:
  Lemma 5.1 (`\label{Part II}`, lines 884–891) and Lemmas 5.2–5.7 (`\label{1}`, lines 897–1054).

## Formalization Notes

Lemma 5.7 (`\label{4}`, `v = 180m + 132`) is proved here for all `m ≥ 0`, generalizing `m ≥ 1` on
`main.tex:1036` so that the `m = 0` instance (`v = 132`) needed in Theorem 6.4 is supplied; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_09371

open SimpleGraph

/-! ### Part II `5`-star factors and decomposition of `K_{6g} - I` (Lemma 5.1) -/

section PartIIFactors

private theorem add_mod_of_lt_two_mul {a b m : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Uniqueness of the forward cyclic-difference representation `s(u, (u + d) mod 6g)` when
`1 ≤ d < 3 * g`. -/
private theorem cycEdge_inj {g : ℕ} (hg : 0 < g) {u₁ u₂ : Fin (6 * g)} {d₁ d₂ : ℕ}
    (hd₁_lo : 1 ≤ d₁) (hd₁_hi : d₁ < 3 * g) (hd₂_lo : 1 ≤ d₂) (hd₂_hi : d₂ < 3 * g)
    (heq :
      s(u₁, ⟨(u₁.val + d₁) % (6 * g), Nat.mod_lt _ (Nat.mul_pos (by decide) hg)⟩) =
        s(u₂, ⟨(u₂.val + d₂) % (6 * g), Nat.mod_lt _ (Nat.mul_pos (by decide) hg)⟩)) :
    u₁ = u₂ ∧ d₁ = d₂ := by
  have hu₁ := u₁.isLt; have hu₂ := u₂.isLt
  rcases Sym2.eq_iff.mp heq with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · refine ⟨rfl, ?_⟩
    have hv : (u₁.val + d₁) % (6 * g) = (u₁.val + d₂) % (6 * g) := congrArg Fin.val h2
    rw [add_mod_of_lt_two_mul hu₁ (by omega), add_mod_of_lt_two_mul hu₁ (by omega)] at hv
    split_ifs at hv <;> omega
  · exfalso
    have hv1 : u₁.val = (u₂.val + d₂) % (6 * g) := congrArg Fin.val h1
    have hv2 : (u₁.val + d₁) % (6 * g) = u₂.val := congrArg Fin.val h2
    rw [add_mod_of_lt_two_mul hu₂ (by omega)] at hv1
    rw [add_mod_of_lt_two_mul hu₁ (by omega)] at hv2
    split_ifs at hv1 hv2 <;> omega

/-- Every entry of the Part II subarray `T²` lies strictly between `1` and `3 * g`. -/
theorem BalancedStarArray.t2_bounds {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (k : Fin 5) :
    1 ≤ Ti.T2 b k ∧ Ti.T2 b k < 3 * g := by
  have hmem := (Ti.union_iff_mem_dPrime (Ti.T2 b k)).mp (Or.inr ⟨b, k, rfl⟩)
  have hmod := Ti.t2_mod_six b k
  have hg := B.g_pos
  omega

/-- The base Part II `5`-star `(i; (i + d₁) mod 6g, ..., (i + d₅) mod 6g)` on `Fin (6 * g)`
associated with row `b` of `T²` on residue class `V_i`. -/
def BalancedStarArray.partIIBaseStar {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) : RawStar (Fin (6 * g)) 5 where
  center := ⟨i.val, by have := i.isLt; have := B.g_pos; omega⟩
  leaves k := ⟨(i.val + Ti.T2 b k) % (6 * g), Nat.mod_lt _ (Nat.mul_pos (by decide) B.g_pos)⟩

theorem BalancedStarArray.partIIBaseStar_def {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) :
    Ti.partIIBaseStar b =
      { center := ⟨i.val, by have := i.isLt; have := B.g_pos; omega⟩
        leaves := fun k ↦
          ⟨(i.val + Ti.T2 b k) % (6 * g), Nat.mod_lt _ (Nat.mul_pos (by decide) B.g_pos)⟩ } := by
  rfl

/-- The `s`-th shifted Part II `5`-star (`s : Fin g`) obtained by translating
`Ti.partIIBaseStar b` by `+ 6 * s (mod 6 * g)`. -/
def BalancedStarArray.partIIShiftedStar {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (s : Fin g) : RawStar (Fin (6 * g)) 5 where
  center := PartIBaseFactor.shiftVert s (Ti.partIIBaseStar b).center
  leaves k := PartIBaseFactor.shiftVert s ((Ti.partIIBaseStar b).leaves k)

theorem BalancedStarArray.partIIShiftedStar_def {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (s : Fin g) :
    Ti.partIIShiftedStar b s =
      { center := PartIBaseFactor.shiftVert s (Ti.partIIBaseStar b).center
        leaves := fun k ↦ PartIBaseFactor.shiftVert s ((Ti.partIIBaseStar b).leaves k) } := by
  rfl

@[simp]
theorem BalancedStarArray.val_center_partIIShiftedStar {g : ℕ} {B : PartIBaseFactor g}
    {i : Fin 6} (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (s : Fin g) :
    ((Ti.partIIShiftedStar b s).center).val = i.val + 6 * s.val := by
  rw [partIIShiftedStar_def, PartIBaseFactor.val_shiftVert, partIIBaseStar_def]
  dsimp only
  exact Nat.mod_eq_of_lt (by have := i.isLt; have := s.isLt; omega)

@[simp]
theorem BalancedStarArray.val_leaves_partIIShiftedStar {g : ℕ} {B : PartIBaseFactor g}
    {i : Fin 6} (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (s : Fin g) (k : Fin 5) :
    ((Ti.partIIShiftedStar b s).leaves k).val =
      (((Ti.partIIShiftedStar b s).center).val + Ti.T2 b k) % (6 * g) := by
  rw [val_center_partIIShiftedStar, partIIShiftedStar_def, PartIBaseFactor.val_shiftVert,
    partIIBaseStar_def]
  dsimp only
  rw [Nat.mod_add_mod]
  congr 1; omega

private theorem partIIShiftedStar_leaves_eq {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (s : Fin g) (k : Fin 5) :
    (Ti.partIIShiftedStar b s).leaves k =
      ⟨(((Ti.partIIShiftedStar b s).center).val + Ti.T2 b k) % (6 * g),
        Nat.mod_lt _ (Nat.mul_pos (by decide) B.g_pos)⟩ :=
  Fin.ext (Ti.val_leaves_partIIShiftedStar b s k)

private theorem partIIShiftedStar_vertex_eq {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (s : Fin g) (x : Unit ⊕ Fin 5) :
    (Ti.partIIShiftedStar b s).vertex x =
      PartIBaseFactor.shiftVert s ((Ti.partIIBaseStar b).vertex x) := by
  rcases x with ⟨⟩ | k <;> simp [BalancedStarArray.partIIShiftedStar_def]

private theorem partIIShiftedStar_bijective_vertex {g : ℕ} {B : PartIBaseFactor g}
    {i : Fin 6} (Ti : BalancedStarArray B i) (b : Fin Ti.r2) :
    Function.Bijective
      (fun p : Fin g × (Unit ⊕ Fin 5) ↦ (Ti.partIIShiftedStar b p.1).vertex p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Nat.mul_comm]⟩
  rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ heq
  dsimp only at heq
  have hv := congrArg Fin.val heq
  have hmod6 : ∀ (s : Fin g) (x : Unit ⊕ Fin 5),
      ((Ti.partIIShiftedStar b s).vertex x).val % 6 =
        match x with
        | .inl _ => i.val
        | .inr k => (i.val + k.val + 1) % 6 := by
    intro s x; rcases x with ⟨⟩ | k
    · simp only [RawStar.vertex_inl, Ti.val_center_partIIShiftedStar]; omega
    · simp only [RawStar.vertex_inr, Ti.val_leaves_partIIShiftedStar,
        Ti.val_center_partIIShiftedStar]
      rw [Nat.mod_mod_of_dvd _ ⟨g, rfl⟩]
      have := Ti.t2_mod_six b k; omega
  have hx : x₁ = x₂ := by
    have hm := congrArg (· % 6) hv
    rw [hmod6 s₁ x₁, hmod6 s₂ x₂] at hm
    have hi := i.isLt
    rcases x₁ with ⟨⟩ | k₁ <;> rcases x₂ with ⟨⟩ | k₂
    · rfl
    · dsimp only at hm; have := k₂.isLt; omega
    · dsimp only at hm; have := k₁.isLt; omega
    · dsimp only at hm
      exact congrArg Sum.inr (Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
  subst hx
  refine Prod.ext (Fin.ext ?_) rfl
  dsimp only
  rw [partIIShiftedStar_vertex_eq, partIIShiftedStar_vertex_eq,
    PartIBaseFactor.val_shiftVert, PartIBaseFactor.val_shiftVert] at hv
  have hv₀ := ((Ti.partIIBaseStar b).vertex x₁).isLt
  have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
  rw [add_mod_of_lt_two_mul hv₀ (by omega), add_mod_of_lt_two_mul hv₀ (by omega)] at hv
  split_ifs at hv <;> omega

/-- Every shifted Part II `5`-star embeds into `K_{6g} - I`. -/
theorem BalancedStarArray.partIIShiftedStar_isEmbedded {g : ℕ} {B : PartIBaseFactor g}
    {i : Fin 6} (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (s : Fin g) :
    (Ti.partIIShiftedStar b s).IsEmbeddedIn
      (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe) := by
  rw [RawStar.isEmbeddedIn_iff]
  refine ⟨fun x y hxy ↦ congrArg Prod.snd
    ((partIIShiftedStar_bijective_vertex Ti b).1 (a₁ := (s, x)) (a₂ := (s, y)) hxy), fun k ↦ ?_⟩
  rw [← mem_edgeSet, partIIShiftedStar_leaves_eq, mem_kvMinusAntipodal_edgeSet_iff B.g_pos]
  obtain ⟨hlo, hhi⟩ := Ti.t2_bounds b k
  exact ⟨_, Ti.T2 b k, hlo, hhi, rfl⟩

/-- The uniform `5`-star factor of `K_{6g} - I` generated by row `b` of `T²` on `V_i`. -/
def BalancedStarArray.partIIFactor {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) :
    Fin g → (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe).Subgraph :=
  fun s ↦ (Ti.partIIShiftedStar b s).toSubgraph _ (Ti.partIIShiftedStar_isEmbedded b s)

theorem BalancedStarArray.partIIFactor_def {g : ℕ} {B : PartIBaseFactor g} {i : Fin 6}
    (Ti : BalancedStarArray B i) (b : Fin Ti.r2) (s : Fin g) :
    Ti.partIIFactor b s =
      (Ti.partIIShiftedStar b s).toSubgraph _ (Ti.partIIShiftedStar_isEmbedded b s) := by
  rfl

/-- For each residue class `i : Fin 6` and row `b : Fin (T i).r2`, `partIIFactor b` is a uniform
`5`-star factor of `K_{6g} - I`. -/
theorem BalancedStarArray.isUniformFactor_partIIFactor {g : ℕ} {B : PartIBaseFactor g}
    {i : Fin 6} (Ti : BalancedStarArray B i) (b : Fin Ti.r2) :
    IsUniformFactor (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe)
      (starModel 5) (Ti.partIIFactor b) :=
  (isUniformFactor_of_bijective_stars _ (Ti.partIIShiftedStar b)
    (partIIShiftedStar_bijective_vertex Ti b)
    (fun s k ↦ (RawStar.isEmbeddedIn_iff.mp (Ti.partIIShiftedStar_isEmbedded b s)).2 k)).2

private abbrev AllFactorIdx {g : ℕ} {B : PartIBaseFactor g}
    (T : ∀ i : Fin 6, BalancedStarArray B i) : Type :=
  Fin g ⊕ (Σ i : Fin 6, Fin (T i).r2)

private def allStarFactor {g : ℕ} (B : PartIBaseFactor g)
    (T : ∀ i : Fin 6, BalancedStarArray B i) :
    AllFactorIdx T → Fin g →
      (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe).Subgraph
  | .inl s, a => B.shiftedFactor s a
  | .inr ⟨i, b⟩, s => (T i).partIIFactor b s

private theorem disjoint_partI_partII {g : ℕ} (B : PartIBaseFactor g)
    (T : ∀ i : Fin 6, BalancedStarArray B i) (s₁ a₁ : Fin g) (i : Fin 6)
    (b : Fin (T i).r2) (s₂ : Fin g) :
    Disjoint (B.shiftedFactor s₁ a₁).edgeSet ((T i).partIIFactor b s₂).edgeSet := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  have hu₁ : e ∈ ⋃ (s : Fin g) (a : Fin g), (B.shiftedFactor s a).edgeSet :=
    Set.mem_iUnion₂.mpr ⟨s₁, a₁, he₁⟩
  rw [B.iUnion_edgeSet_shiftedFactor] at hu₁
  obtain ⟨-, u, p, hres_u, he_eq₁⟩ := hu₁
  rw [BalancedStarArray.partIIFactor_def, RawStar.edgeSet_toSubgraph] at he₂
  obtain ⟨k, hk⟩ := he₂
  dsimp only at hk
  rw [partIIShiftedStar_leaves_eq] at hk
  obtain ⟨hlo, hhi⟩ := (T i).t2_bounds b k
  obtain ⟨hu_eq, hd_eq⟩ := cycEdge_inj B.g_pos (B.one_le_cycDiff p.1 p.2) (B.cycDiff_lt p.1 p.2)
    hlo hhi (he_eq₁.symm.trans hk.symm)
  have hi_eq : B.resClass p.1 p.2 = i := by
    ext
    rw [← hres_u, hu_eq, BalancedStarArray.val_center_partIIShiftedStar]
    omega
  have hmod_nz : (T i).T2 b k % 6 ≠ 0 := by have := (T i).t2_mod_six b k; omega
  obtain ⟨a, j, hT1⟩ := ((T i).t1_iff_partI ((T i).T2 b k)).mpr
    ⟨hmod_nz, p, hi_eq, hd_eq⟩
  exact (T i).disjoint_t1_t2 a j b k hT1

private theorem pairwise_disjoint_allStarFactor {g : ℕ} (B : PartIBaseFactor g)
    (T : ∀ i : Fin 6, BalancedStarArray B i) :
    Pairwise (fun p q : AllFactorIdx T × Fin g ↦
      Disjoint (allStarFactor B T p.1 p.2).edgeSet (allStarFactor B T q.1 q.2).edgeSet) := by
  rintro ⟨idx₁, x₁⟩ ⟨idx₂, x₂⟩ hne
  rcases idx₁ with s₁ | ⟨i₁, b₁⟩ <;> rcases idx₂ with s₂ | ⟨i₂, b₂⟩
  · exact @PartIBaseFactor.pairwise_disjoint_shiftedFactor g B (s₁, x₁) (s₂, x₂)
      (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne rfl)
  · exact disjoint_partI_partII B T s₁ x₁ i₂ b₂ x₂
  · exact (disjoint_partI_partII B T s₂ x₂ i₁ b₁ x₁).symm
  · rw [Set.disjoint_left]
    intro e he₁ he₂
    dsimp only [allStarFactor] at he₁ he₂
    rw [BalancedStarArray.partIIFactor_def, RawStar.edgeSet_toSubgraph] at he₁ he₂
    obtain ⟨k₁, hk₁⟩ := he₁; obtain ⟨k₂, hk₂⟩ := he₂
    dsimp only at hk₁ hk₂
    rw [partIIShiftedStar_leaves_eq] at hk₁ hk₂
    obtain ⟨hlo₁, hhi₁⟩ := (T i₁).t2_bounds b₁ k₁
    obtain ⟨hlo₂, hhi₂⟩ := (T i₂).t2_bounds b₂ k₂
    obtain ⟨hc_eq, hd_eq⟩ := cycEdge_inj B.g_pos hlo₁ hhi₁ hlo₂ hhi₂ (hk₁.trans hk₂.symm)
    have hval := congrArg Fin.val hc_eq
    rw [BalancedStarArray.val_center_partIIShiftedStar,
      BalancedStarArray.val_center_partIIShiftedStar] at hval
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
    obtain rfl : i₁ = i₂ := Fin.ext (by omega)
    obtain rfl : x₁ = x₂ := Fin.ext (by omega)
    obtain rfl : b₁ = b₂ := congrArg Prod.fst
      ((T i₁).t2_injective (a₁ := (b₁, k₁)) (a₂ := (b₂, k₂)) hd_eq)
    exact hne rfl

private theorem iUnion_allStarFactor_edgeSet {g : ℕ} (B : PartIBaseFactor g)
    (T : ∀ i : Fin 6, BalancedStarArray B i) :
    (⋃ p : AllFactorIdx T × Fin g, (allStarFactor B T p.1 p.2).edgeSet) =
      (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe).edgeSet := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun p ↦ Subgraph.edgeSet_subset _) ?_
  intro e he
  obtain ⟨u, d, hd_lo, hd_hi, he_eq⟩ := (mem_kvMinusAntipodal_edgeSet_iff B.g_pos e).mp he
  let i : Fin 6 := ⟨u.val % 6, Nat.mod_lt _ (by decide)⟩
  by_cases hd6 : d % 6 = 0
  · obtain ⟨p, hres, rfl⟩ := B.covers_mul_six i d hd_lo hd_hi hd6
    have hmem : e ∈ ⋃ (s : Fin g) (a : Fin g), (B.shiftedFactor s a).edgeSet := by
      rw [B.iUnion_edgeSet_shiftedFactor]
      refine ⟨he, u, p, ?_, he_eq⟩
      rw [PartIBaseFactor.val_resClass]; exact hres.symm
    obtain ⟨s, a, hsa⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion.mpr ⟨(.inl s, a), hsa⟩
  · have hd_le : d ≤ (6 * g - 2) / 2 := by have := B.g_pos; omega
    rcases ((T i).union_iff_mem_dPrime d).mpr ⟨hd_le, hd6⟩ with ⟨a, j, hT1⟩ | ⟨b, k, hT2⟩
    · obtain ⟨-, p, hres, rfl⟩ := ((T i).t1_iff_partI d).mp ⟨a, j, hT1⟩
      have hmem : e ∈ ⋃ (s : Fin g) (a : Fin g), (B.shiftedFactor s a).edgeSet := by
        rw [B.iUnion_edgeSet_shiftedFactor]
        exact ⟨he, u, p, (congrArg Fin.val hres).symm, he_eq⟩
      obtain ⟨s, a', hsa⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion.mpr ⟨(.inl s, a'), hsa⟩
    · let s : Fin g := ⟨u.val / 6, by have := u.isLt; omega⟩
      refine Set.mem_iUnion.mpr ⟨(.inr ⟨i, b⟩, s), ?_⟩
      dsimp only [allStarFactor]
      rw [BalancedStarArray.partIIFactor_def, RawStar.edgeSet_toSubgraph]
      refine ⟨k, ?_⟩
      dsimp only
      rw [partIIShiftedStar_leaves_eq]
      have hc : ((T i).partIIShiftedStar b s).center = u := by
        ext
        rw [BalancedStarArray.val_center_partIIShiftedStar]
        dsimp only [i, s]; omega
      simp only [hc, hT2, he_eq]

/-- Given a Part I cyclic base `5`-star factor `B : PartIBaseFactor g` and balanced star arrays
`T i` for all six residue classes `i : Fin 6`, the Part I and Part II `5`-star factors form a
resolvable `5`-star factor decomposition of `K_{6g} - I`. -/
theorem partII_starFactorDecomp {g : ℕ} (B : PartIBaseFactor g)
    (T : ∀ i : Fin 6, BalancedStarArray B i) :
    IsStarFactorDecomposition 5
      (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe) := by
  rw [isStarFactorDecomposition_iff]
  let eIdx : Fin (Fintype.card (AllFactorIdx T)) ≃ AllFactorIdx T :=
    (Fintype.equivFin (AllFactorIdx T)).symm
  refine ⟨Fintype.card (AllFactorIdx T), fun _ ↦ Fin g,
    fun j a ↦ allStarFactor B T (eIdx j) a, ?_, isSubgraphDecomposition_iff.mpr ⟨?_, ?_⟩⟩
  · intro j
    rcases h : eIdx j with s | ⟨i, b⟩
    · simpa [allStarFactor, h] using B.isUniformFactor_shift s
    · simpa [allStarFactor, h] using (T i).isUniformFactor_partIIFactor b
  · rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ hne
    exact @pairwise_disjoint_allStarFactor g B T (eIdx j₁, a₁) (eIdx j₂, a₂) (fun h ↦
      hne (Sigma.ext (eIdx.injective (congrArg Prod.fst h)) (heq_of_eq (congrArg Prod.snd h))))
  · rw [← iUnion_allStarFactor_edgeSet B T]
    ext e
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨⟨j, a⟩, he⟩ ↦ ⟨(eIdx j, a), he⟩,
      fun ⟨⟨idx, a⟩, he⟩ ↦ ⟨⟨eIdx.symm idx, a⟩, by simpa using he⟩⟩

/-- Existence of a `5`-star factor decomposition of `K_{6g} - I` whenever a Part I base factor `B`
admits balanced star arrays on all six residue classes `V_0, ..., V_5`. -/
theorem partII_decomp_of_balancedStarArrays {g : ℕ} (B : PartIBaseFactor g)
    (T : ∀ i : Fin 6, BalancedStarArray B i) : HasKvMinusIDecomp 5 (6 * g) := by
  rw [hasKvMinusIDecomp_iff]
  exact ⟨antipodalSubgraph (6 * g), isPerfectMatching_antipodalSubgraph ⟨3 * g, by omega⟩,
    partII_starFactorDecomp B T⟩

end PartIIFactors

/-! ### Master balanced star array builder for `6 * g ≡ 12 (mod 30)` -/

section MasterBuilder

private def colAll (g : ℕ) (j : Fin 5) : Finset ℕ :=
  (Finset.range ((6 * g - 2) / 2 + 1)).filter (fun d ↦ d % 6 = j.val + 1)

private theorem mem_colAll_iff {g : ℕ} {j : Fin 5} {d : ℕ} :
    d ∈ colAll g j ↔ d ≤ (6 * g - 2) / 2 ∧ d % 6 = j.val + 1 := by
  simp only [colAll, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private theorem card_colAll (g : ℕ) (j : Fin 5) :
    (colAll g j).card = ((6 * g - 2) / 2 + 5 - j.val) / 6 := by
  let M := (6 * g - 2) / 2
  have hj := j.isLt
  refine (Finset.card_bij
    (fun (q : Fin ((M + 5 - j.val) / 6)) _ ↦ 6 * q.val + (j.val + 1))
    (fun q _ ↦ mem_colAll_iff.mpr ⟨by have := q.isLt; omega, by omega⟩)
    (fun q₁ _ q₂ _ h ↦ Fin.ext (by omega))
    (fun d hd ↦ ?_)).symm.trans (Finset.card_fin _)
  obtain ⟨hle, hmod⟩ := mem_colAll_iff.mp hd
  exact ⟨⟨d / 6, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

private def colT1 {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6) (j : Fin 5) :
    Finset ℕ :=
  (Finset.univ.filter (fun a : Fin (bp.t1RowCount i) ↦
    (bp.partI_t1Rows i a j).isSome = true)).image (fun a ↦ (bp.partI_t1Rows i a j).getD 0)

private theorem mem_colT1_iff {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6)
    (j : Fin 5) (d : ℕ) :
    d ∈ colT1 bp i j ↔ ∃ a : Fin (bp.t1RowCount i), bp.partI_t1Rows i a j = some d := by
  simp only [colT1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, hsome, rfl⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨a, by simp [hx]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by simp [ha], by simp [ha]⟩

private theorem colT1_subset_colAll {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6)
    (j : Fin 5) : colT1 bp i j ⊆ colAll g j := by
  intro d hd
  obtain ⟨a, ha⟩ := (mem_colT1_iff bp i j d).mp hd
  exact mem_colAll_iff.mpr
    ⟨(bp.partI_t1Rows_bounds i a j d ha).2, bp.partI_t1Rows_mod_six i a j d ha⟩

private theorem card_colT1 {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6) (j : Fin 5) :
    (colT1 bp i j).card =
      bp.nPrime + (if i.val < t then 1 else 0) + (if t % 2 = 1 ∧ j.val < 2 then 1 else 0) := by
  rw [colT1, Finset.card_image_of_injOn, bp.card_partI_t1Rows_col i j]
  intro a₁ ha₁ a₂ ha₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
  obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp ha₁
  obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp ha₂
  simp only [hd₁, hd₂, Option.getD_some] at heq
  subst heq
  exact (bp.partI_t1Rows_injective i a₁ j a₂ j d₁ hd₁ hd₂).1

private theorem g_mod_thirty_cases {g : ℕ} (hmod : (6 * g) % 30 = 12) :
    let m := g / 30
    g = 30 * m + 2 ∨ g = 30 * m + 7 ∨ g = 30 * m + 12 ∨
      g = 30 * m + 17 ∨ g = 30 * m + 22 ∨ g = 30 * m + 27 := by
  omega

private theorem t1RowCount_le_totalRows {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (hmod : (6 * g) % 30 = 12) (i : Fin 6) :
    bp.t1RowCount i ≤ (6 * g - 2 + 11) / 12 := by
  rw [bp.t1RowCount_def]
  have := bp.twelve_le_g; have := bp.t_lt_six; have := bp.g_mod_six
  have := bp.card_eq; have := bp.pure_edges_eq; have := i.isLt
  rcases g_mod_thirty_cases hmod with hg | hg | hg | hg | hg | hg <;>
    (split_ifs <;> omega)

private theorem card_colRem {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (hmod : (6 * g) % 30 = 12) (i : Fin 6) (j : Fin 5) :
    (colAll g j \ colT1 bp i j).card = (6 * g - 2 + 11) / 12 - bp.t1RowCount i := by
  rw [Finset.card_sdiff_of_subset (colT1_subset_colAll bp i j), card_colAll, card_colT1,
    bp.t1RowCount_def]
  have := bp.twelve_le_g; have := bp.t_lt_six; have := bp.g_mod_six
  have := bp.card_eq; have := bp.pure_edges_eq; have := i.isLt; have := j.isLt
  rcases g_mod_thirty_cases hmod with hg | hg | hg | hg | hg | hg <;>
    (split_ifs <;> omega)

/-- Canonical balanced star array on residue class `V_i` (`i : Fin 6`) constructed from any
structured almost `5`-star factor blueprint `bp : AlmostFactorBlueprint g t` when
`(6 * g) % 30 = 12`. -/
def AlmostFactorBlueprint.balancedStarArray {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (hmod : (6 * g) % 30 = 12) (i : Fin 6) : BalancedStarArray bp.toPartIBaseFactor i where
  r1 := bp.t1RowCount i
  r2 := (6 * g - 2 + 11) / 12 - bp.t1RowCount i
  rows_eq := by have := t1RowCount_le_totalRows bp hmod i; omega
  T1 := bp.partI_t1Rows i
  T2 b j := (colAll g j \ colT1 bp i j).orderEmbOfFin (card_colRem bp hmod i j) b
  t1_mod_six a j d hd := bp.partI_t1Rows_mod_six i a j d hd
  t2_mod_six b j := by
    have hmem := Finset.orderEmbOfFin_mem (colAll g j \ colT1 bp i j) (card_colRem bp hmod i j) b
    exact (mem_colAll_iff.mp (Finset.sdiff_subset hmem)).2
  t1_shape := bp.partI_t1Rows_shape i
  t1_injective := bp.partI_t1Rows_injective i
  t2_injective := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq
    dsimp only at heq
    have hm₁ := (mem_colAll_iff.mp (Finset.sdiff_subset
      (Finset.orderEmbOfFin_mem (colAll g j₁ \ colT1 bp i j₁) (card_colRem bp hmod i j₁) b₁))).2
    have hm₂ := (mem_colAll_iff.mp (Finset.sdiff_subset
      (Finset.orderEmbOfFin_mem (colAll g j₂ \ colT1 bp i j₂) (card_colRem bp hmod i j₂) b₂))).2
    obtain rfl : j₁ = j₂ := Fin.ext (by omega)
    exact Prod.ext (((colAll g j₁ \ colT1 bp i j₁).orderEmbOfFin _).injective heq) rfl
  disjoint_t1_t2 a j₁ b j₂ h := by
    have hm₁ := bp.partI_t1Rows_mod_six i a j₁ _ h
    have hmem₂ := Finset.orderEmbOfFin_mem (colAll g j₂ \ colT1 bp i j₂)
      (card_colRem bp hmod i j₂) b
    have hm₂ := (mem_colAll_iff.mp (Finset.sdiff_subset hmem₂)).2
    obtain rfl : j₁ = j₂ := Fin.ext (by omega)
    exact (Finset.mem_sdiff.mp hmem₂).2 ((mem_colT1_iff bp i j₁ _).mpr ⟨a, h⟩)
  t1_iff_partI := bp.partI_t1Rows_iff i
  union_iff_mem_dPrime d := by
    constructor
    · rintro (⟨a, j, ha⟩ | ⟨b, j, rfl⟩)
      · exact ⟨(bp.partI_t1Rows_bounds i a j d ha).2, by
          have := bp.partI_t1Rows_mod_six i a j d ha; omega⟩
      · have hmem := Finset.sdiff_subset (Finset.orderEmbOfFin_mem
          (colAll g j \ colT1 bp i j) (card_colRem bp hmod i j) b)
        obtain ⟨hle, hmod6⟩ := mem_colAll_iff.mp hmem
        exact ⟨hle, by omega⟩
    · rintro ⟨hle, hnz⟩
      let j : Fin 5 := ⟨d % 6 - 1, by omega⟩
      have hd_all : d ∈ colAll g j := mem_colAll_iff.mpr ⟨hle, by dsimp [j]; omega⟩
      by_cases hd_t1 : d ∈ colT1 bp i j
      · obtain ⟨a, ha⟩ := (mem_colT1_iff bp i j d).mp hd_t1
        exact Or.inl ⟨a, j, ha⟩
      · have hd_rem : d ∈ ((colAll g j \ colT1 bp i j : Finset ℕ) : Set ℕ) :=
          Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hd_all, hd_t1⟩)
        rw [← Finset.range_orderEmbOfFin (colAll g j \ colT1 bp i j)
          (card_colRem bp hmod i j)] at hd_rem
        obtain ⟨b, hb⟩ := hd_rem
        exact Or.inr ⟨b, j, hb⟩

@[simp]
theorem AlmostFactorBlueprint.r1_balancedStarArray {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (hmod : (6 * g) % 30 = 12) (i : Fin 6) :
    (bp.balancedStarArray hmod i).r1 = bp.t1RowCount i := by
  rfl

@[simp]
theorem AlmostFactorBlueprint.r2_balancedStarArray {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (hmod : (6 * g) % 30 = 12) (i : Fin 6) :
    (bp.balancedStarArray hmod i).r2 = (6 * g - 2 + 11) / 12 - bp.t1RowCount i := by
  rfl

/-- Every structured almost `5`-star factor blueprint `bp : AlmostFactorBlueprint g t` with
`(6 * g) % 30 = 12` admits balanced star arrays for all six residue classes `i : Fin 6`. -/
theorem AlmostFactorBlueprint.exists_balancedStarArrays {g t : ℕ}
    (bp : AlmostFactorBlueprint g t) (hmod : (6 * g) % 30 = 12) :
    ∀ i : Fin 6, Nonempty (BalancedStarArray bp.toPartIBaseFactor i) :=
  fun i ↦ ⟨bp.balancedStarArray hmod i⟩

/-- Direct decomposition bridge: any `bp : AlmostFactorBlueprint g t` with `(6 * g) % 30 = 12`
induces a `5`-star factor decomposition of `K_{6g} - I`. -/
theorem AlmostFactorBlueprint.hasKvMinusIDecomp {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (hmod : (6 * g) % 30 = 12) : HasKvMinusIDecomp 5 (6 * g) :=
  partII_decomp_of_balancedStarArrays bp.toPartIBaseFactor (bp.balancedStarArray hmod)

end MasterBuilder

/-! ### Balanced star arrays for each residue modulo `180` (Lemmas 5.2–5.7) -/

section ResidueFamilies

/-- Balanced star arrays on `v = 180 * m + 42` (`g = 30 * m + 7`, `t = 1`, `1 ≤ m`). -/
def balancedStarArrays_t1 (m : ℕ) (hm : 1 ≤ m) (i : Fin 6) :
    BalancedStarArray (blueprint_t1 m hm).toPartIBaseFactor i :=
  (blueprint_t1 m hm).balancedStarArray (by omega) i

/-- Existence of a Part I base factor and balanced star arrays for every `i : Fin 6` when
`v = 180 * m + 42` (`g = 30 * m + 7`, `1 ≤ m`). -/
theorem exists_balancedStarArrays_t1 (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : PartIBaseFactor (30 * m + 7), ∀ i : Fin 6, Nonempty (BalancedStarArray B i) :=
  ⟨(blueprint_t1 m hm).toPartIBaseFactor, fun i ↦ ⟨balancedStarArrays_t1 m hm i⟩⟩

/-- Balanced star arrays on `v = 180 * m + 102` (`g = 30 * m + 17`, `t = 5`, `1 ≤ m`). -/
def balancedStarArrays_t5 (m : ℕ) (hm : 1 ≤ m) (i : Fin 6) :
    BalancedStarArray (blueprint_t5 m hm).toPartIBaseFactor i :=
  (blueprint_t5 m hm).balancedStarArray (by omega) i

/-- Existence of a Part I base factor and balanced star arrays for every `i : Fin 6` when
`v = 180 * m + 102` (`g = 30 * m + 17`, `1 ≤ m`). -/
theorem exists_balancedStarArrays_t5 (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : PartIBaseFactor (30 * m + 17), ∀ i : Fin 6, Nonempty (BalancedStarArray B i) :=
  ⟨(blueprint_t5 m hm).toPartIBaseFactor, fun i ↦ ⟨balancedStarArrays_t5 m hm i⟩⟩

/-- Balanced star arrays on `v = 180 * m + 162` (`g = 30 * m + 27`, `t = 3`, `m ≥ 0`). -/
def balancedStarArrays_t3 (m : ℕ) (i : Fin 6) :
    BalancedStarArray (blueprint_t3 m).toPartIBaseFactor i :=
  (blueprint_t3 m).balancedStarArray (by omega) i

/-- Existence of a Part I base factor and balanced star arrays for every `i : Fin 6` when
`v = 180 * m + 162` (`g = 30 * m + 27`, `m ≥ 0`). -/
theorem exists_balancedStarArrays_t3 (m : ℕ) :
    ∃ B : PartIBaseFactor (30 * m + 27), ∀ i : Fin 6, Nonempty (BalancedStarArray B i) :=
  ⟨(blueprint_t3 m).toPartIBaseFactor, fun i ↦ ⟨balancedStarArrays_t3 m i⟩⟩

/-- Balanced star arrays on `v = 180 * m + 72` (`g = 30 * m + 12`, `t = 0`, `m ≥ 0`). -/
def balancedStarArrays_t0 (m : ℕ) (i : Fin 6) :
    BalancedStarArray (blueprint_t0 m).toPartIBaseFactor i :=
  (blueprint_t0 m).balancedStarArray (by omega) i

/-- Existence of a Part I base factor and balanced star arrays for every `i : Fin 6` when
`v = 180 * m + 72` (`g = 30 * m + 12`, `m ≥ 0`). -/
theorem exists_balancedStarArrays_t0 (m : ℕ) :
    ∃ B : PartIBaseFactor (30 * m + 12), ∀ i : Fin 6, Nonempty (BalancedStarArray B i) :=
  ⟨(blueprint_t0 m).toPartIBaseFactor, fun i ↦ ⟨balancedStarArrays_t0 m i⟩⟩

/-- Balanced star arrays on `v = 180 * m + 12` (`g = 30 * m + 2`, `t = 2`, `1 ≤ m`). -/
def balancedStarArrays_t2 (m : ℕ) (hm : 1 ≤ m) (i : Fin 6) :
    BalancedStarArray (blueprint_t2 m hm).toPartIBaseFactor i :=
  (blueprint_t2 m hm).balancedStarArray (by omega) i

/-- Existence of a Part I base factor and balanced star arrays for every `i : Fin 6` when
`v = 180 * m + 12` (`g = 30 * m + 2`, `1 ≤ m`). -/
theorem exists_balancedStarArrays_t2 (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : PartIBaseFactor (30 * m + 2), ∀ i : Fin 6, Nonempty (BalancedStarArray B i) :=
  ⟨(blueprint_t2 m hm).toPartIBaseFactor, fun i ↦ ⟨balancedStarArrays_t2 m hm i⟩⟩

/-- Balanced star arrays on `v = 180 * m + 132` (`g = 30 * m + 22`, `t = 4`, generalized to all
`m ≥ 0`). -/
def balancedStarArrays_t4 (m : ℕ) (i : Fin 6) :
    BalancedStarArray (blueprint_t4 m).toPartIBaseFactor i :=
  (blueprint_t4 m).balancedStarArray (by omega) i

/-- Existence of a Part I base factor and balanced star arrays for every `i : Fin 6` when
`v = 180 * m + 132` (`g = 30 * m + 22`, generalized to all `m ≥ 0`). -/
theorem exists_balancedStarArrays_t4 (m : ℕ) :
    ∃ B : PartIBaseFactor (30 * m + 22), ∀ i : Fin 6, Nonempty (BalancedStarArray B i) :=
  ⟨(blueprint_t4 m).toPartIBaseFactor, fun i ↦ ⟨balancedStarArrays_t4 m i⟩⟩

end ResidueFamilies

end Papers.arxiv_2312_09371
