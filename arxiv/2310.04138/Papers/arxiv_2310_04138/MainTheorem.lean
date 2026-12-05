module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PatternHamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Papers.arxiv_2310_04138.AbsorbingPath
import Papers.arxiv_2310_04138.DegreePartition
import Papers.arxiv_2310_04138.LongPath
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Pattern Universality and Main Asymptotic Dirac Hamilton Cycle Theorems

This module formalizes the pattern-universality problem, the canonical ordered Hamilton cycle
theorem, and the general pattern-universal Hamilton cycle theorem from *Universality for
transversal Hamilton cycles* under standard Lean axioms:

1. **Pattern universality (`IsPatternUniversal`)**: formalizes the edge-coloring universality
   property for a graph collection `G : ι → SimpleGraph V` and a pattern graph `J : SimpleGraph W`,
   bridging constant collections to `J ⊑ H` (`isPatternUniversal_const_iff`) and spanning cycle
   universality `IsPatternUniversal G (cycleGraph (Fintype.card V))` to arbitrary cyclic step
   colorings `SimpleGraph.IsPatternHamiltonCycle` (`isPatternUniversal_cycleGraph_iff`).
2. **Canonical ordered Hamilton cycle theorem (`exists_canonical_patternHamiltonCycle`,
   `exists_canonical_patternHamiltonCycle_fin`)**: combines the degree-balanced reservoir
   (`exists_degree_balanced_subset_of_card_bounds`), the distributive absorbing path
   (`exists_absorbingPath_two_floors`), the complementary almost-spanning and reservoir path
   (`exists_complement_patternPath`), and two-path cycle gluing
   (`SimpleGraph.IsPatternHamiltonCycle.of_two_paths`) for all `α > 0`.
3. **General pattern-universal Hamilton cycle theorem (`exists_patternHamiltonCycle`,
   `exists_patternHamiltonCycle_fin`, `isPatternUniversal_cycleGraph_of_collectionMinDegree`)**:
   deduces arbitrary `m`-color Hamilton cycle patterns from the canonical ordered case by color
   replication `i ↦ G (χ i)`.
4. **Intended-domain non-vacuity witnesses (`oneFactorComplFinSix`,
   `iInf_oneFactorComplFinSix_eq_bot`, `exists_rainbow_hamiltonCycle_oneFactorComplFinSix`,
   `exists_main_theorem_nonvacuous`)**: exhibits both a concrete `5`-color `4`-regular collection
   on `Fin 6` with empty common intersection admitting a rainbow Hamilton cycle and an asymptotic
   non-complete, pairwise-distinct multi-graph witness satisfying all hypotheses of the main
   theorems at `α = 1 / 6`.

## Main declarations

- `Papers.arxiv_2310_04138.IsPatternUniversal`,
  `Papers.arxiv_2310_04138.isPatternUniversal_const_iff`,
  `Papers.arxiv_2310_04138.isPatternUniversal_cycleGraph_iff`
- `Papers.arxiv_2310_04138.exists_canonical_patternHamiltonCycle`,
  `Papers.arxiv_2310_04138.exists_canonical_patternHamiltonCycle_fin`
- `Papers.arxiv_2310_04138.exists_patternHamiltonCycle`,
  `Papers.arxiv_2310_04138.exists_patternHamiltonCycle_fin`,
  `Papers.arxiv_2310_04138.isPatternUniversal_cycleGraph_of_collectionMinDegree`
- `Papers.arxiv_2310_04138.oneFactorComplFinSix`,
  `Papers.arxiv_2310_04138.iInf_oneFactorComplFinSix_eq_bot`,
  `Papers.arxiv_2310_04138.exists_rainbow_hamiltonCycle_oneFactorComplFinSix`,
  `Papers.arxiv_2310_04138.exists_main_theorem_nonvacuous`

## Source correspondence

Corresponds to `colour_patterns_arxiv.tex` (`arXiv:2310.04138`):

- `\label{prob:1}` (lines 235–240): `IsPatternUniversal`, `isPatternUniversal_def`,
  `isPatternUniversal_iff`, `IsPatternUniversal.mono`, `isPatternUniversal_const_iff`,
  `isPatternUniversal_cycleGraph_iff`.
- `\label{thm:main}` & Section 4 (`\label{sec:mainproof}`, lines 262–264, 385–413):
  `exists_canonical_patternHamiltonCycle`, `exists_canonical_patternHamiltonCycle_fin`.
- `\label{thm:general}` (lines 253–255, 266–270): `exists_patternHamiltonCycle`,
  `exists_patternHamiltonCycle_fin`, `isPatternUniversal_cycleGraph_of_collectionMinDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph

universe u v

/-! ### 1. Pattern Universality and Cycle Pattern Equivalence -/

section PatternUniversality

/-- A graph collection `G : ι → SimpleGraph V` is pattern-universal for a graph `J : SimpleGraph W`
if every edge-coloring `χ : J.edgeSet → ι` admits an injective pattern embedding `f : W ↪ V`
mapping each edge `e` of `J` into `G (χ e)`. -/
def IsPatternUniversal {V W ι : Type*} (G : ι → SimpleGraph V) (J : SimpleGraph W) : Prop :=
  ∀ χ : J.edgeSet → ι, ∃ f : W ↪ V, IsPatternEmbedding G J χ f

/-- Definitional unfolding of `IsPatternUniversal`. -/
lemma isPatternUniversal_def {V W ι : Type*} (G : ι → SimpleGraph V) (J : SimpleGraph W) :
    IsPatternUniversal G J ↔ ∀ χ : J.edgeSet → ι, ∃ f : W ↪ V, IsPatternEmbedding G J χ f :=
  Iff.rfl

/-- Characterization of `IsPatternUniversal`. -/
@[simp, grind =]
lemma isPatternUniversal_iff {V W ι : Type*} (G : ι → SimpleGraph V) (J : SimpleGraph W) :
    IsPatternUniversal G J ↔ ∀ χ : J.edgeSet → ι, ∃ f : W ↪ V, IsPatternEmbedding G J χ f :=
  Iff.rfl

/-- Pattern universality is monotone under pointwise subgraph inclusion of graph collections. -/
lemma IsPatternUniversal.mono {V W ι : Type*} {G H : ι → SimpleGraph V} {J : SimpleGraph W}
    (hG : IsPatternUniversal G J) (hle : ∀ i, G i ≤ H i) :
    IsPatternUniversal H J :=
  fun χ ↦ let ⟨f, hf⟩ := hG χ; ⟨f, hf.mono hle⟩

/-- When all graphs in a nonempty collection equal a single host graph `H`, pattern universality
for `J` is equivalent to `J` being a copy-subgraph of `H` (`J ⊑ H`). -/
theorem isPatternUniversal_const_iff {V W ι : Type*} [Nonempty ι]
    (H : SimpleGraph V) (J : SimpleGraph W) :
    IsPatternUniversal (fun _ : ι ↦ H) J ↔ J ⊑ H := by
  rw [isPatternUniversal_iff, SimpleGraph.isContained_iff_exists_le_comap]
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨f, hf⟩ := h (fun _ ↦ i₀)
    exact ⟨f, fun u v huv ↦ hf.adj huv⟩
  · rintro ⟨f, hf⟩ χ
    exact ⟨f, (isPatternEmbedding_iff _ J χ f).mpr fun u v huv ↦ hf huv⟩

private def cycleStepEdge {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).edgeSet :=
  have : NeZero n := ⟨by omega⟩
  ⟨s(i, i + 1), (mem_edgeSet (cycleGraph n)).mpr (TauCeti.cycleGraph_adj_add_one hn i)⟩

private lemma cycleStepEdge_bijective {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (cycleStepEdge hn) := by
  have : NeZero n := ⟨by omega⟩
  have hval1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hsym : (s(i, i + 1) : Sym2 (Fin n)) = s(j, j + 1) := congrArg Subtype.val hij
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, -⟩ | ⟨hij1, hji1⟩
    · rfl
    · exfalso
      have h2 : i = i + 1 + 1 := by rw [← hji1] at hij1; exact hij1
      have h02 : (0 : Fin n) = 1 + 1 := by
        have hsub := congrArg (· - i) h2
        simpa only [sub_self, add_assoc, add_sub_cancel_left] using hsub
      have hv := congrArg Fin.val h02
      rw [Fin.val_zero, Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  · revert he
    refine Sym2.ind (fun u v he ↦ ?_) e
    have hadj : (cycleGraph n).Adj u v := (mem_edgeSet (cycleGraph n)).mp he
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, Subtype.ext Sym2.eq_swap⟩

/-- On any finite vertex set `V` with `3 ≤ Fintype.card V`, pattern universality for the spanning
cycle `cycleGraph (Fintype.card V)` is equivalent to the existence of a pattern Hamilton cycle for
every cyclic color sequence `χ : Fin (Fintype.card V) → ι`. -/
theorem isPatternUniversal_cycleGraph_iff {V ι : Type*} [Fintype V]
    (G : ι → SimpleGraph V) (hn : 3 ≤ Fintype.card V) :
    IsPatternUniversal G (cycleGraph (Fintype.card V)) ↔
      ∀ χ : Fin (Fintype.card V) → ι,
        ∃ c : Fin (Fintype.card V) ≃ V, IsPatternHamiltonCycle G χ c := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let e_edge : Fin (Fintype.card V) ≃ (cycleGraph (Fintype.card V)).edgeSet :=
    Equiv.ofBijective (cycleStepEdge hn) (cycleStepEdge_bijective hn)
  have he_apply : ∀ i, e_edge i = cycleStepEdge hn i := fun _ ↦ rfl
  constructor
  · intro huniv χ
    obtain ⟨f, hf⟩ := huniv (χ ∘ e_edge.symm)
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective f hf_bij, (isPatternHamiltonCycle_iff G χ _).mpr fun i ↦ ?_⟩
    have hstep := hf.adj (TauCeti.cycleGraph_adj_add_one hn i)
    have hsym : e_edge.symm ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩ = i :=
      e_edge.symm_apply_eq.mpr (he_apply i).symm
    simpa only [Equiv.ofBijective_apply, Function.comp_apply, hsym] using hstep
  · intro hcyc χ_edge
    obtain ⟨c, hc⟩ := hcyc (χ_edge ∘ e_edge)
    refine ⟨c.toEmbedding, (isPatternEmbedding_iff G _ χ_edge c.toEmbedding).mpr fun u v huv ↦ ?_⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
    · have heq : (⟨s(u, u + 1), huv⟩ : (cycleGraph (Fintype.card V)).edgeSet) = e_edge u := rfl
      rw [heq]
      exact hc.adj u
    · have heq : (⟨s(v + 1, v), huv⟩ : (cycleGraph (Fintype.card V)).edgeSet) = e_edge v :=
        Subtype.ext Sym2.eq_swap
      rw [heq]
      exact (hc.adj v).symm

end PatternUniversality

/-! ### 2. Canonical Ordered Hamilton Cycle Theorem -/

section CanonicalMainTheorem

private lemma disjoint_absorbing_and_complement_internals {V : Type*} [Fintype V] [DecidableEq V]
    {A Z Z' : Finset V} {z₁ z₂ : V}
    (hAZ : Disjoint A Z) (hZ' : Z' ⊆ Z \ {z₁, z₂}) :
    Disjoint (A ∪ Z') ((Finset.univ \ (A ∪ Z)) ∪ ((Z \ {z₁, z₂}) \ Z')) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases Finset.mem_union.mp hv₁ with hvA | hvZ'
  · rcases Finset.mem_union.mp hv₂ with hvV' | hvZrem
    · exact (Finset.mem_sdiff.mp hvV').2 (Finset.mem_union_left _ hvA)
    · exact Finset.disjoint_left.mp hAZ hvA
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvZrem).1).1
  · have hvZ : v ∈ Z := (Finset.mem_sdiff.mp (hZ' hvZ')).1
    rcases Finset.mem_union.mp hv₂ with hvV' | hvZrem
    · exact (Finset.mem_sdiff.mp hvV').2 (Finset.mem_union_right _ hvZ)
    · exact (Finset.mem_sdiff.mp hvZrem).2 hvZ'

private lemma union_absorbing_and_complement_verts {V : Type*} [Fintype V] [DecidableEq V]
    (A Z Z' : Finset V) (z₁ z₂ : V) :
    ({z₁, z₂} ∪ A ∪ Z') ∪ ({z₁, z₂} ∪ (Finset.univ \ (A ∪ Z)) ∪ ((Z \ {z₁, z₂}) \ Z')) =
      Finset.univ := by
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
    Finset.mem_univ, true_and, iff_true]
  by_cases hvA : v ∈ A
  · exact Or.inl (Or.inl (Or.inr hvA))
  · by_cases hvZ : v ∈ Z
    · by_cases hv1 : v = z₁
      · exact Or.inl (Or.inl (Or.inl (Or.inl hv1)))
      · by_cases hv2 : v = z₂
        · exact Or.inl (Or.inl (Or.inl (Or.inr hv2)))
        · by_cases hvZ' : v ∈ Z'
          · exact Or.inl (Or.inr hvZ')
          · exact Or.inr (Or.inr ⟨⟨hvZ, not_or.mpr ⟨hv1, hv2⟩⟩, hvZ'⟩)
    · exact Or.inr (Or.inl (Or.inr (not_or.mpr ⟨hvA, hvZ⟩)))

private lemma append_prefix_suffix_colors_eq_id {n t : ℕ} (ht : t ≤ n) :
    Fin.append (fun i : Fin t ↦ (⟨i.val, by omega⟩ : Fin n))
        (fun j : Fin (n - t) ↦ (⟨t + j.val, by omega⟩ : Fin n)) ∘
      finCongr (Nat.add_sub_of_le ht).symm = id := by
  funext i
  have hval : (finCongr (Nat.add_sub_of_le ht).symm i).val = i.val := rfl
  by_cases hi : i.val < t
  · have hcast : finCongr (Nat.add_sub_of_le ht).symm i = Fin.castAdd (n - t) ⟨i.val, hi⟩ :=
      Fin.ext hval
    simp only [Function.comp_apply, hcast, Fin.append_left, id_eq]
  · have hjlt : i.val - t < n - t := by omega
    have hnat : finCongr (Nat.add_sub_of_le ht).symm i = Fin.natAdd t ⟨i.val - t, hjlt⟩ := by
      ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
    simp only [Function.comp_apply, hnat, Fin.append_right, id_eq]
    ext; simp; omega

private lemma reservoir_card_bounds {α₁ β γ : ℝ} {n : ℕ}
    (hα₁_le_q : α₁ ≤ 1 / 4)
    (hβ_pos : 0 < β) (hβ_le_α : β ≤ α₁ / 4000)
    (hγ_pos : 0 < γ) (hγ_le_αβ : γ ≤ α₁ * β / 8)
    (h8β : 8 < β * (n : ℝ)) :
    1 ≤ ⌊β * (n : ℝ)⌋₊ ∧
      (β / 2) * (n : ℝ) ≤ ((⌊β * (n : ℝ)⌋₊ + ⌊γ * (n : ℝ)⌋₊ + 2 : ℕ) : ℝ) ∧
      ((⌊β * (n : ℝ)⌋₊ + ⌊γ * (n : ℝ)⌋₊ + 2 : ℕ) : ℝ) ≤ (1 - β / 2) * (n : ℝ) := by
  have hs_gt : β * (n : ℝ) - 1 < (⌊β * (n : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hs_le : (⌊β * (n : ℝ)⌋₊ : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (by positivity)
  have hr_le : (⌊γ * (n : ℝ)⌋₊ : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
  have hγ_le_β : γ ≤ β := by nlinarith [hγ_le_αβ, hα₁_le_q, hβ_pos]
  have hγn_le : γ * (n : ℝ) ≤ β * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hγ_le_β (Nat.cast_nonneg n)
  have hβ_small : β ≤ 1 / 16000 := by linarith
  have hβn_le : β * (n : ℝ) ≤ (1 / 16000) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hβ_small (Nat.cast_nonneg n)
  refine ⟨(Nat.one_le_floor_iff _).mpr (by linarith), ?_, ?_⟩ <;> push_cast <;> linarith

private lemma absorbing_prefix_bounds {α₁ β γ : ℝ} {n a Zcard : ℕ}
    (hα₁_le_q : α₁ ≤ 1 / 4)
    (hβ_pos : 0 < β) (hβ_le_α : β ≤ α₁ / 4000)
    (hγ_pos : 0 < γ) (hγ_le_αβ : γ ≤ α₁ * β / 8)
    (h8β : 8 < β * (n : ℝ))
    (ha_le : (a : ℝ) ≤ 500 * β * (n : ℝ))
    (hZcard : Zcard = ⌊β * (n : ℝ)⌋₊ + ⌊γ * (n : ℝ)⌋₊ + 2) :
    a + Zcard ≤ n ∧
      ((a + Zcard : ℕ) : ℝ) ≤ (α₁ / 2) * (n : ℝ) ∧
      2 ≤ a + ⌊β * (n : ℝ)⌋₊ + 1 ∧
      (a + ⌊β * (n : ℝ)⌋₊ + 1) + 2 ≤ n := by
  let s_β : ℕ := ⌊β * (n : ℝ)⌋₊
  let r_γ : ℕ := ⌊γ * (n : ℝ)⌋₊
  have hs_β_le : (s_β : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (by positivity)
  have hr_γ_le : (r_γ : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
  have hγ_le_β : γ ≤ β := by nlinarith [hγ_le_αβ, hα₁_le_q, hβ_pos]
  have hγn_le : γ * (n : ℝ) ≤ β * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hγ_le_β (Nat.cast_nonneg n)
  have hβn_le : β * (n : ℝ) ≤ (α₁ / 4000) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hβ_le_α (Nat.cast_nonneg n)
  have hα₁n_le : α₁ * (n : ℝ) ≤ (1 / 4) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hα₁_le_q (Nat.cast_nonneg n)
  have hAZ_small : ((a + Zcard : ℕ) : ℝ) ≤ (α₁ / 2) * (n : ℝ) := by
    rw [hZcard]; push_cast; linarith
  have hs_β_ge1 : 1 ≤ s_β := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hAZ_le8 : 8 * (a + Zcard) ≤ n := by
    have h1 : ((8 * (a + Zcard) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast at hAZ_small ⊢; linarith
    exact Nat.cast_le.mp h1
  exact ⟨by omega, hAZ_small, by omega, by omega⟩

private lemma complement_hierarchy_bounds {α₁ β γ ε : ℝ} {K n_long n a Zcard nV' : ℕ}
    (hα₁_pos : 0 < α₁) (hα₁_le_q : α₁ ≤ 1 / 4)
    (hγ_pos : 0 < γ) (hγ_le_αβ : γ ≤ α₁ * β / 8)
    (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1 / 2) (hε_le_γ : ε ≤ γ / 4)
    (hK : 2 ≤ K) (h4γK : 4 / γ < (K : ℝ))
    (hγn : 8 * (K : ℝ) + 16 < γ * (n : ℝ))
    (hn_long_r : 4 * (n_long : ℝ) + 8 * (K : ℝ) < (n : ℝ))
    (hAZ_small : ((a + Zcard : ℕ) : ℝ) ≤ (α₁ / 2) * (n : ℝ))
    (hZcard : Zcard = ⌊β * (n : ℝ)⌋₊ + ⌊γ * (n : ℝ)⌋₊ + 2)
    (hnV' : nV' + (a + Zcard) = n) :
    n_long ≤ K * (nV' / K) ∧
      1 ≤ ⌊(1 - ε) * ((nV' / K : ℕ) : ℝ)⌋₊ ∧
      ⌊(1 - ε) * ((nV' / K : ℕ) : ℝ)⌋₊ +
          (nV' - ⌊(1 - ε) * ((nV' / K : ℕ) : ℝ)⌋₊ * K) + 1 ≤ ⌊γ * (n : ℝ)⌋₊ ∧
      ((⌊γ * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) < α₁ * (Zcard : ℝ) := by
  let s_β : ℕ := ⌊β * (n : ℝ)⌋₊
  let r_γ : ℕ := ⌊γ * (n : ℝ)⌋₊
  let q : ℕ := nV' / K
  let s : ℕ := ⌊(1 - ε) * (q : ℝ)⌋₊
  have hs_β_gt : β * (n : ℝ) - 1 < (s_β : ℝ) := Nat.sub_one_lt_floor _
  have hr_γ_gt : γ * (n : ℝ) - 1 < (r_γ : ℝ) := Nat.sub_one_lt_floor _
  have hr_γ_le : (r_γ : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
  have hα₁n_le : α₁ * (n : ℝ) ≤ (1 / 4) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hα₁_le_q (Nat.cast_nonneg n)
  have hnV'_ge_half : (n : ℝ) / 2 ≤ (nV' : ℝ) := by
    have hsum_r : (nV' : ℝ) + ((a + Zcard : ℕ) : ℝ) = (n : ℝ) := by
      rw [← Nat.cast_add, hnV']
    linarith
  have hK_rpos : (0 : ℝ) < K := by positivity
  have hKq_gt : (nV' : ℝ) - K < (K : ℝ) * (q : ℝ) := by
    have hdiv : K * q + nV' % K = nV' := Nat.div_add_mod nV' K
    have hmod : nV' % K < K := Nat.mod_lt nV' (by omega)
    have hlt_nat : nV' < K * q + K := by omega
    have hlt_r : (nV' : ℝ) < ((K * q + K : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_nat
    push_cast at hlt_r
    linarith
  have hn_long_Kq : n_long ≤ K * q := by
    have hlt_r : (n_long : ℝ) < ((K * q : ℕ) : ℝ) := by push_cast; linarith
    exact (Nat.cast_lt.mp hlt_r).le
  have hq_gt3 : (3 : ℝ) < (q : ℝ) :=
    lt_of_mul_lt_mul_left (by linarith : (K : ℝ) * 3 < (K : ℝ) * (q : ℝ)) hK_rpos.le
  have hs_pos : 1 ≤ s := by
    have hhalf_q : (1 / 2 : ℝ) * (q : ℝ) ≤ (1 - ε) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg q)
    exact (Nat.one_le_floor_iff _).mpr (by linarith)
  have hs_le_q : s ≤ q := by
    have h1 : 0 ≤ 1 - ε := by linarith
    have hfl : (s : ℝ) ≤ 1 * (q : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg q))
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hr_γ_ge : s + (nV' - s * K) + 1 ≤ r_γ := by
    have hsK_le : s * K ≤ nV' :=
      (Nat.mul_le_mul_right K hs_le_q).trans (Nat.div_mul_le_self _ _)
    have hc_r : ((nV' - s * K : ℕ) : ℝ) = (nV' : ℝ) - (s : ℝ) * K := by
      rw [Nat.cast_sub hsK_le, Nat.cast_mul]
    have hsK_gt : ((1 - ε) * (q : ℝ) - 1) * K < (s : ℝ) * K :=
      mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor _) hK_rpos
    have hqK_le_n : (q : ℝ) * K ≤ (n : ℝ) := by
      have h1 : q * K ≤ n := (Nat.div_mul_le_self nV' K).trans (by omega)
      have h2 : ((q * K : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
      rwa [Nat.cast_mul] at h2
    have hεqK : ε * ((q : ℝ) * K) ≤ (γ / 4) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hqK_le_n hε_pos.le).trans
        (mul_le_mul_of_nonneg_right hε_le_γ (Nat.cast_nonneg n))
    have hc_lt : ((nV' - s * K : ℕ) : ℝ) < (γ / 4) * (n : ℝ) + 2 * K := by
      have hexp : ((1 - ε) * (q : ℝ) - 1) * K = (q : ℝ) * K - ε * ((q : ℝ) * K) - K := by ring
      linarith
    have hs_le_γ4 : (s : ℝ) ≤ (γ / 4) * (n : ℝ) := by
      have h4 : 4 < γ * (K : ℝ) := by
        have := (div_lt_iff₀ hγ_pos).mp h4γK; linarith
      have hs_q : (s : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hs_le_q
      have hmul : (4 * (q : ℝ)) * K ≤ (γ * (n : ℝ)) * K := by
        calc (4 * (q : ℝ)) * K = 4 * ((q : ℝ) * K) := by ring
          _ ≤ 4 * (n : ℝ) := by linarith
          _ ≤ (γ * K) * (n : ℝ) := mul_le_mul_of_nonneg_right h4.le (Nat.cast_nonneg n)
          _ = (γ * (n : ℝ)) * K := by ring
      have h4qn : 4 * (q : ℝ) ≤ γ * (n : ℝ) := le_of_mul_le_mul_right hmul hK_rpos
      linarith
    have hlt_r : ((s + (nV' - s * K) + 1 : ℕ) : ℝ) < (r_γ : ℝ) := by push_cast; linarith
    exact (Nat.cast_lt.mp hlt_r).le
  have hr_γ_lt_Z : ((r_γ + 1 : ℕ) : ℝ) < α₁ * (Zcard : ℝ) := by
    have hZ_ge : (s_β : ℝ) ≤ (Zcard : ℝ) := Nat.cast_le.mpr (by omega)
    have hαZ : α₁ * (β * (n : ℝ) - 1) < α₁ * (Zcard : ℝ) :=
      mul_lt_mul_of_pos_left (hs_β_gt.trans_le hZ_ge) hα₁_pos
    have hγn_αβ : γ * (n : ℝ) ≤ (α₁ * β / 8) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hγ_le_αβ (Nat.cast_nonneg n)
    push_cast; linarith
  exact ⟨hn_long_Kq, hs_pos, hr_γ_ge, hr_γ_lt_Z⟩

/-- **Canonical Ordered Pattern Hamilton Cycle Theorem**: for every `α > 0`,
there exists `n₀ ≥ 3` such that for every finite vertex set `V` of size `n := Fintype.card V ≥ n₀`
and every ordered collection `G : Fin n → SimpleGraph V` of `n` simple graphs on `V` satisfying
`(1 / 2 + α) * n ≤ collectionMinDegree G`, `G` contains a Hamilton cycle realizing the canonical
identity color pattern `id : Fin n → Fin n` (both as a cyclic bijection `IsPatternHamiltonCycle`
and as a `Walk.IsHamiltonianCycle` in `⨆ i, G i`). -/
theorem exists_canonical_patternHamiltonCycle {α : ℝ} (hα : 0 < α) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∀ (G : Fin (Fintype.card V) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj],
          (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
          (∃ c : Fin (Fintype.card V) ≃ V, IsPatternHamiltonCycle G id c) ∧
            ∃ (u : V) (w : (⨆ i, G i).Walk u u),
              w.IsHamiltonianCycle ∧
                ∀ i : Fin (Fintype.card V),
                  (G i).Adj (w.getVert i.val) (w.getVert (i.val + 1)) := by
  let α₁ : ℝ := min α (1 / 4)
  have hα₁_pos : 0 < α₁ := lt_min hα (by norm_num)
  have hα₁_le_q : α₁ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨β₀, hβ₀_pos, h_abs_β⟩ :=
    exists_absorbingPath_two_floors.{u} hα₁_pos (by linarith : α₁ ≤ 1)
  let β : ℝ := min β₀ (α₁ / 4000)
  have hβ_pos : 0 < β := lt_min hβ₀_pos (by positivity)
  have hβ_le_α : β ≤ α₁ / 4000 := min_le_right _ _
  obtain ⟨γ₀, hγ₀_pos, h_abs_γ⟩ := h_abs_β hβ_pos (min_le_left _ _)
  let γ : ℝ := min γ₀ (α₁ * β / 8)
  have hγ_pos : 0 < γ := lt_min hγ₀_pos (by positivity)
  have hγ_le_αβ : γ ≤ α₁ * β / 8 := min_le_right _ _
  obtain ⟨n_abs, _, h_abs⟩ := h_abs_γ hγ_pos (min_le_left _ _)
  obtain ⟨n_Z, h_Z⟩ := exists_degree_balanced_subset_of_card_bounds.{u, 0}
    hα₁_pos (by positivity : 0 < β / 2)
  let K : ℕ := max 2 (⌈4 / γ⌉₊ + 1)
  have hK : 2 ≤ K := le_max_left _ _
  have h4γK : 4 / γ < (K : ℝ) := by
    have hceil : 4 / γ ≤ (⌈4 / γ⌉₊ : ℝ) := Nat.le_ceil _
    have hK_r : ((⌈4 / γ⌉₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (le_max_right 2 (⌈4 / γ⌉₊ + 1))
    push_cast at hK_r
    linarith
  let ε : ℝ := min (1 / 2) (γ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨n_long, _, h_long⟩ :=
    exists_complement_patternPath.{u} hα₁_pos (by linarith : α₁ < 1 / 2) hε_pos hK
  let B_arch : ℝ := max (8 / β) (max ((8 * K + 16) / γ) (4 * n_long + 8 * K))
  obtain ⟨n_arch, hn_arch⟩ := exists_nat_gt B_arch
  let n₀ : ℕ := max (max 3 n_abs) (max n_Z n_arch)
  refine ⟨n₀, (le_max_left 3 n_abs).trans (le_max_left _ _), fun {V} _ _ hnV G _ hdeg_raw ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn3 : 3 ≤ n := ((le_max_left 3 n_abs).trans (le_max_left _ _)).trans hnV
  have hn_B : B_arch < (n : ℝ) :=
    hn_arch.trans_le (Nat.cast_le.mpr
      (((le_max_right n_Z n_arch).trans (le_max_right _ _)).trans hnV))
  have hdeg : (1 / 2 + α₁) * (n : ℝ) ≤ collectionMinDegree G :=
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left α (1 / 4)])
      (Nat.cast_nonneg n)).trans hdeg_raw
  have h8β : 8 < β * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hβ_pos).mp ((le_max_left _ _).trans_lt hn_B)
  have hγn : 8 * (K : ℝ) + 16 < γ * (n : ℝ) := by
    rw [mul_comm γ]
    exact (div_lt_iff₀ hγ_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn_B)
  have hn_long_r : 4 * (n_long : ℝ) + 8 * (K : ℝ) < (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn_B
  obtain ⟨hs_β_ge1, hkZ_lo, hkZ_hi⟩ := reservoir_card_bounds
    hα₁_le_q hβ_pos hβ_le_α hγ_pos hγ_le_αβ h8β
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨Z, hZ_card, hZ_deg⟩ := h_Z
    (((le_max_left n_Z n_arch).trans (le_max_right _ _)).trans hnV)
    (by rw [Fintype.card_fin]; omega) G hdeg
    (⌊β * (n : ℝ)⌋₊ + ⌊γ * (n : ℝ)⌋₊ + 2) hkZ_lo hkZ_hi
  obtain ⟨z₁, hz₁, z₂, hz₂, hz_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
  obtain ⟨a, ha_le, habs_prop⟩ :=
    h_abs (((le_max_right 3 n_abs).trans (le_max_left _ _)).trans hnV)
  let t : ℕ := a + ⌊β * (n : ℝ)⌋₊ + 1
  obtain ⟨_, hAZ_small, ht_ge2, ht2_le_n⟩ := absorbing_prefix_bounds
    hα₁_le_q hβ_pos hβ_le_α hγ_pos hγ_le_αβ h8β ha_le hZ_card
  let G_abs : Fin t → SimpleGraph V := fun i ↦ G ⟨i.val, by omega⟩
  have hdeg_abs : (1 / 2 + α₁) * (n : ℝ) ≤ collectionMinDegree G_abs := by
    have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp (by omega)
    rw [le_collectionMinDegree_real_iff] at hdeg ⊢
    exact fun i ↦ hdeg ⟨i.val, by omega⟩
  obtain ⟨A, hAZ, hA_card, hA_abs⟩ := habs_prop G_abs hdeg_abs Z hZ_card hz₁ hz₂ hz_ne
  have hnV'_eq : (Finset.univ \ (A ∪ Z)).card + (a + Z.card) = n := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ Z))
    rwa [Finset.card_univ, Finset.card_union_of_disjoint hAZ, hA_card] at hadd
  obtain ⟨hn_long_Kq, hs_pos, hr_γ_ge, hr_γ_lt_Z⟩ :=
    complement_hierarchy_bounds
      hα₁_pos hα₁_le_q hγ_pos hγ_le_αβ
      hε_pos (min_le_left _ _) (min_le_right _ _) hK h4γK
      hγn hn_long_r hAZ_small hZ_card hnV'_eq
  obtain ⟨Z', p_L, hZ'_sub, hZ'_card, hp_L, hp_L0, hp_Llast, hp_Lint, hp_Lverts⟩ :=
    h_long G hAZ hz₁ hz₂ hz_ne hA_card hZ_card hdeg (hZ_card ▸ hAZ_small)
      (fun i v ↦ (hZ_deg i v).1) hn_long_Kq hs_pos hr_γ_ge hr_γ_lt_Z
  obtain ⟨p_abs, hp_abs_raw, hp_abs0, hp_abslast, hp_absint, hp_absverts⟩ :=
    hA_abs Z' hZ'_sub hZ'_card
  have hp_abs : IsPatternPath G (fun i : Fin t ↦ ⟨i.val, by omega⟩) p_abs :=
    (isPatternPath_iff G _ p_abs).mpr ((isPatternPath_iff G_abs id p_abs).mp hp_abs_raw)
  have hdisj_int : Disjoint (patternPathInternals p_abs) (patternPathInternals p_L) := by
    rw [hp_absint, hp_Lint]
    exact disjoint_absorbing_and_complement_internals hAZ hZ'_sub
  have hcov_verts : patternPathVerts p_abs ∪ patternPathVerts p_L = Finset.univ := by
    rw [hp_absverts, hp_Lverts]
    exact union_absorbing_and_complement_verts A Z Z' z₁ z₂
  obtain ⟨cyc, hcyc⟩ := IsPatternHamiltonCycle.of_two_paths ht_ge2 ht2_le_n
    hp_abs hp_L hp_abs0 hp_abslast hp_L0 hp_Llast hdisj_int hcov_verts
  rw [append_prefix_suffix_colors_eq_id (by omega)] at hcyc
  have hex_cyc : ∃ c : Fin (Fintype.card V) ≃ V, IsPatternHamiltonCycle G id c := ⟨cyc, hcyc⟩
  exact ⟨hex_cyc, (exists_isPatternHamiltonCycle_iff_exists_walk G id hn3).mp hex_cyc⟩

/-- **`Fin n` specialization of Theorem 1.3**: for every `α > 0`, there exists
`n₀ ≥ 3` such that for every `n ≥ n₀` and every ordered graph collection
`G : Fin n → SimpleGraph (Fin n)` with `(1 / 2 + α) * n ≤ collectionMinDegree G`, `G` contains a
Hamilton cycle whose `i`-th edge lies in `G i` for every `i : Fin n`. -/
theorem exists_canonical_patternHamiltonCycle_fin {α : ℝ} (hα : 0 < α) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∀ (G : Fin n → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj],
          (1 / 2 + α) * (n : ℝ) ≤ collectionMinDegree G →
          ∃ c : Fin n ≃ Fin n,
            ∀ i : Fin n,
              have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
              (G i).Adj (c i) (c (i + 1)) := by
  obtain ⟨n₀, hn₀3, hmain⟩ := exists_canonical_patternHamiltonCycle.{0} hα
  refine ⟨n₀, hn₀3, fun {n} hn G _ hdeg ↦ ?_⟩
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let G' : Fin (Fintype.card (Fin n)) → SimpleGraph (Fin n) := fun i ↦ G (e i)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin (Fintype.card (Fin n))) := ⟨⟨0, by rw [Fintype.card_fin]; omega⟩⟩
  have hdeg' : (1 / 2 + α) * (Fintype.card (Fin n) : ℝ) ≤ collectionMinDegree G' := by
    rw [le_collectionMinDegree_real_iff]
    intro i
    calc (1 / 2 + α) * (Fintype.card (Fin n) : ℝ)
        = (1 / 2 + α) * (n : ℝ) := by rw [Fintype.card_fin]
      _ ≤ ((G (e i)).minDegree : ℝ) := ((le_collectionMinDegree_real_iff G).mp hdeg) (e i)
  obtain ⟨⟨c', hc'⟩, -⟩ := hmain (by rwa [Fintype.card_fin]) G' hdeg'
  refine ⟨e.symm.trans c', fun i ↦ ?_⟩
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have : NeZero (Fintype.card (Fin n)) := ⟨by rw [Fintype.card_fin]; omega⟩
  have hstep := hc'.adj (e.symm i)
  have he_add : e.symm (i + 1) = e.symm i + 1 := by
    ext
    simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_add, Fin.val_one']
    rw [Fintype.card_fin]
  simpa only [G', id_eq, Equiv.trans_apply, Equiv.apply_symm_apply, he_add] using hstep

end CanonicalMainTheorem

/-! ### 3. General Pattern-Universal Hamilton Cycle Theorem -/

section GeneralMainTheorem

/-- **General Pattern Hamilton Cycle Theorem**: for every `α > 0`, there
exists `n₀ ≥ 3` such that for every finite vertex set `V` of size `n := Fintype.card V ≥ n₀`,
every finite color index type `ι`, every graph collection `G : ι → SimpleGraph V` satisfying
`(1 / 2 + α) * n ≤ collectionMinDegree G`, and every color pattern `χ : Fin n → ι`, `G` contains a
Hamilton cycle realizing `χ` (both as `IsPatternHamiltonCycle G χ c` and as a
`Walk.IsHamiltonianCycle` in `⨆ j, G j`). -/
theorem exists_patternHamiltonCycle {α : ℝ} (hα : 0 < α) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∀ {ι : Type v} [Fintype ι] (G : ι → SimpleGraph V) [∀ j, DecidableRel (G j).Adj],
          (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
          ∀ (χ : Fin (Fintype.card V) → ι),
            (∃ c : Fin (Fintype.card V) ≃ V, IsPatternHamiltonCycle G χ c) ∧
              ∃ (u : V) (w : (⨆ j, G j).Walk u u),
                w.IsHamiltonianCycle ∧
                  ∀ i : Fin (Fintype.card V),
                    (G (χ i)).Adj (w.getVert i.val) (w.getVert (i.val + 1)) := by
  obtain ⟨n₀, hn₀3, hmain⟩ := exists_canonical_patternHamiltonCycle.{u} hα
  refine ⟨n₀, hn₀3, fun {V} _ _ hnV {ι} _ G _ hdeg χ ↦ ?_⟩
  have hn3 : 3 ≤ Fintype.card V := hn₀3.trans hnV
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have : Nonempty (Fin (Fintype.card V)) := ⟨i₀⟩
  have : Nonempty ι := ⟨χ i₀⟩
  let H : Fin (Fintype.card V) → SimpleGraph V := fun i ↦ G (χ i)
  have hdegH : (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree H := by
    rw [le_collectionMinDegree_real_iff]
    intro i
    exact ((le_collectionMinDegree_real_iff G).mp hdeg) (χ i)
  obtain ⟨⟨c, hc⟩, -⟩ := hmain hnV H hdegH
  have hcG : IsPatternHamiltonCycle G χ c :=
    (isPatternHamiltonCycle_iff G χ c).mpr fun i ↦ hc.adj i
  have hex : ∃ c : Fin (Fintype.card V) ≃ V, IsPatternHamiltonCycle G χ c := ⟨c, hcG⟩
  exact ⟨hex, (exists_isPatternHamiltonCycle_iff_exists_walk G χ hn3).mp hex⟩

/-- **`Fin n` / `Fin m` specialization of Theorem 1.2**: for every `α > 0`,
there exists `n₀ ≥ 3` such that for every `n ≥ n₀`, every `m : ℕ`, every `m`-graph collection
`G : Fin m → SimpleGraph (Fin n)` with `(1 / 2 + α) * n ≤ collectionMinDegree G`, and every pattern
`χ : Fin n → Fin m`, there exists a Hamilton cycle on `Fin n` whose `i`-th edge lies in
`G (χ i)`. -/
theorem exists_patternHamiltonCycle_fin {α : ℝ} (hα : 0 < α) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∀ {m : ℕ} (G : Fin m → SimpleGraph (Fin n)) [∀ j, DecidableRel (G j).Adj],
          (1 / 2 + α) * (n : ℝ) ≤ collectionMinDegree G →
          ∀ (χ : Fin n → Fin m),
            ∃ c : Fin n ≃ Fin n,
              ∀ i : Fin n,
                have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
                (G (χ i)).Adj (c i) (c (i + 1)) := by
  obtain ⟨n₀, hn₀3, hgen⟩ := exists_patternHamiltonCycle.{0, 0} hα
  refine ⟨n₀, hn₀3, fun {n} hn {m} G _ hdeg χ ↦ ?_⟩
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  obtain ⟨⟨c', hc'⟩, -⟩ :=
    hgen (by rwa [Fintype.card_fin]) G (by rwa [Fintype.card_fin]) (χ ∘ e)
  refine ⟨e.symm.trans c', fun i ↦ ?_⟩
  have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have : NeZero (Fintype.card (Fin n)) := ⟨by rw [Fintype.card_fin]; omega⟩
  have hstep := hc'.adj (e.symm i)
  have he_add : e.symm (i + 1) = e.symm i + 1 := by
    ext
    simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_add, Fin.val_one']
    rw [Fintype.card_fin]
  simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply, he_add] using hstep

/-- **Asymptotic Dirac Solution to Problem 1.1 for Spanning Cycles**: for every `α > 0`, there
exists `n₀ ≥ 3` such that every finite graph
collection `G : ι → SimpleGraph V` on `Fintype.card V ≥ n₀` vertices satisfying
`(1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G` is pattern-universal for the spanning cycle
`cycleGraph (Fintype.card V)`. -/
theorem isPatternUniversal_cycleGraph_of_collectionMinDegree {α : ℝ} (hα : 0 < α) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∀ {ι : Type v} [Fintype ι] (G : ι → SimpleGraph V) [∀ j, DecidableRel (G j).Adj],
          (1 / 2 + α) * Fintype.card V ≤ collectionMinDegree G →
          IsPatternUniversal G (cycleGraph (Fintype.card V)) := by
  obtain ⟨n₀, hn₀3, hgen⟩ := exists_patternHamiltonCycle.{u, v} hα
  refine ⟨n₀, hn₀3, fun {V} _ _ hnV {ι} _ G _ hdeg ↦ ?_⟩
  rw [isPatternUniversal_cycleGraph_iff G (hn₀3.trans hnV)]
  exact fun χ ↦ (hgen hnV G hdeg χ).1

end GeneralMainTheorem

/-! ### 4. Intended-Domain Concrete and Asymptotic Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Matching partner of `u : Fin 6` in the `k`-th perfect matching of a `1`-factorization of
`K₆`. -/
def k6FactorMate : Fin 5 → Fin 6 → Fin 6
  | 0 => ![5, 4, 3, 2, 1, 0]
  | 1 => ![2, 5, 0, 4, 3, 1]
  | 2 => ![4, 3, 5, 1, 0, 2]
  | 3 => ![1, 0, 4, 5, 2, 3]
  | 4 => ![3, 2, 1, 0, 5, 4]

private lemma k6FactorMate_symm (k : Fin 5) (u : Fin 6) :
    k6FactorMate k (k6FactorMate k u) = u := by
  fin_cases k <;> fin_cases u <;> rfl

private lemma k6FactorMate_ne (k : Fin 5) (u : Fin 6) :
    k6FactorMate k u ≠ u := by
  fin_cases k <;> fin_cases u <;> decide

/-- Five-color `4`-regular graph collection on `Fin 6` obtained by removing the five pairwise
edge-disjoint perfect matchings of a `1`-factorization of `K₆`. -/
def oneFactorComplFinSix (k : Fin 5) : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ v ≠ k6FactorMate k u
  symm := ⟨fun u v h ↦ ⟨h.1.symm, fun heq ↦ h.2 (by rw [heq, k6FactorMate_symm])⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `oneFactorComplFinSix`. -/
@[simp]
lemma oneFactorComplFinSix_adj (k : Fin 5) (u v : Fin 6) :
    (oneFactorComplFinSix k).Adj u v ↔ u ≠ v ∧ v ≠ k6FactorMate k u := Iff.rfl

/-- Decidability of adjacency in `oneFactorComplFinSix k`. -/
instance instDecidableRelOneFactorComplFinSix (k : Fin 5) :
    DecidableRel (oneFactorComplFinSix k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ v ≠ k6FactorMate k u))

/-- Every edge of `K₆` is absent from one of the five graphs in `oneFactorComplFinSix`, so the
common intersection `⨅ k, oneFactorComplFinSix k` is the empty graph `⊥`. -/
theorem iInf_oneFactorComplFinSix_eq_bot :
    (⨅ k : Fin 5, oneFactorComplFinSix k) = ⊥ := by
  ext u v
  simp only [SimpleGraph.iInf_adj, SimpleGraph.bot_adj, iff_false, oneFactorComplFinSix_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Despite having empty common intersection across its five non-complete `4`-regular graphs,
`oneFactorComplFinSix` satisfies `4 ≤ collectionMinDegree oneFactorComplFinSix`
(`4 = (1 / 2 + 1 / 6) * 6`) and admits a pattern Hamilton cycle using all five colors. -/
theorem exists_rainbow_hamiltonCycle_oneFactorComplFinSix :
    4 ≤ collectionMinDegree oneFactorComplFinSix ∧
      (∀ k : Fin 5, oneFactorComplFinSix k ≠ ⊤) ∧
      ∃ (χ : Fin (Fintype.card (Fin 6)) → Fin 5) (c : Fin (Fintype.card (Fin 6)) ≃ Fin 6),
        Function.Surjective χ ∧ IsPatternHamiltonCycle oneFactorComplFinSix χ c := by
  refine ⟨?_, fun k hk ↦ ?_, ?_⟩
  · rw [le_collectionMinDegree_iff]; intro k
    obtain ⟨v, hv⟩ := (oneFactorComplFinSix k).exists_minimal_degree_vertex
    rw [hv]; fin_cases k <;> fin_cases v <;> decide
  · have hadj : (oneFactorComplFinSix k).Adj 0 (k6FactorMate k 0) :=
      hk ▸ (SimpleGraph.top_adj 0 (k6FactorMate k 0)).mpr (k6FactorMate_ne k 0).symm
    exact hadj.2 rfl
  · refine ⟨fun i ↦ ![0, 1, 2, 3, 0, 4] (finCongr (Fintype.card_fin 6) i),
      finCongr (Fintype.card_fin 6), fun k ↦ ?_, ?_⟩
    · fin_cases k
      exacts [⟨⟨0, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, rfl⟩,
        ⟨⟨3, by decide⟩, rfl⟩, ⟨⟨5, by decide⟩, rfl⟩]
    · rw [isPatternHamiltonCycle_iff]; intro i; fin_cases i <;> decide

private def missingCycleEdgeGraph {n : ℕ} [NeZero n] (i : Fin n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬ (u = i ∧ v = i + 1) ∧ ¬ (v = i ∧ u = i + 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelMissingCycleEdgeGraph {n : ℕ} [NeZero n] (i : Fin n) :
    DecidableRel (missingCycleEdgeGraph i).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ ¬ (u = i ∧ v = i + 1) ∧ ¬ (v = i ∧ u = i + 1)))

/-- **Asymptotic Intended-Domain Joint Non-Vacuity Witness (`α = 1 / 6`)**: exhibits a finite
order `n ≥ 6` and an `n`-graph collection `G : Fin n → SimpleGraph (Fin n)` of pairwise-distinct,
non-complete graphs (`∀ i, G i ≠ ⊤` and `Function.Injective G`) meeting the asymptotic Dirac
hypothesis `(1 / 2 + 1 / 6) * n ≤ collectionMinDegree G` and simultaneously satisfying both the
canonical identity-pattern Hamilton cycle conclusion and full `cycleGraph n` pattern
universality. -/
theorem exists_main_theorem_nonvacuous :
    ∃ (n : ℕ) (G : Fin n → SimpleGraph (Fin n)) (_ : ∀ i, DecidableRel (G i).Adj),
      6 ≤ n ∧
      (∀ i : Fin n, G i ≠ ⊤) ∧
      Function.Injective G ∧
      (1 / 2 + (1 / 6 : ℝ)) * (n : ℝ) ≤ collectionMinDegree G ∧
      IsPatternUniversal G (cycleGraph (Fintype.card (Fin n))) ∧
      ∃ c : Fin (Fintype.card (Fin n)) ≃ Fin n,
        IsPatternHamiltonCycle (fun j ↦ G (finCongr (Fintype.card_fin n) j)) id c := by
  obtain ⟨n₁, _, hcan⟩ := exists_canonical_patternHamiltonCycle.{0} (α := 1 / 6) (by norm_num)
  obtain ⟨n₂, _, huniv⟩ :=
    isPatternUniversal_cycleGraph_of_collectionMinDegree.{0, 0} (α := 1 / 6) (by norm_num)
  let n : ℕ := max (max n₁ n₂) 6
  have hn6 : 6 ≤ n := le_max_right _ 6
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let G : Fin n → SimpleGraph (Fin n) := missingCycleEdgeGraph
  have hval1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hne_succ : ∀ i : Fin n, i ≠ i + 1 := fun i heq ↦ by
    have hv := congrArg Fin.val (show (0 : Fin n) = 1 by
      simpa only [sub_self, add_sub_cancel_left] using congrArg (· - i) heq)
    rw [Fin.val_zero, hval1] at hv; omega
  have hnot_adj : ∀ i : Fin n, ¬ (G i).Adj i (i + 1) := fun i hadj ↦ hadj.2.1 ⟨rfl, rfl⟩
  have hne_top : ∀ i : Fin n, G i ≠ ⊤ := fun i htop ↦
    hnot_adj i (htop ▸ (SimpleGraph.top_adj i (i + 1)).mpr (hne_succ i))
  have hinj : Function.Injective G := fun i j hij ↦ by
    have hnotj : ¬ (G j).Adj i (i + 1) := hij ▸ hnot_adj i
    by_cases h1 : i = j
    · exact h1
    · exfalso
      have h2 : i + 1 = j ∧ i = j + 1 := by
        by_contra h2; exact hnotj ⟨hne_succ i, fun hc ↦ h1 hc.1, h2⟩
      have hstep : i = i + 1 + 1 := by rw [← h2.1] at h2; exact h2.2
      have hv := congrArg Fin.val (show (0 : Fin n) = 1 + 1 by
        simpa only [sub_self, add_assoc, add_sub_cancel_left] using congrArg (· - i) hstep)
      rw [Fin.val_zero, Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hdeg : (1 / 2 + (1 / 6 : ℝ)) * (n : ℝ) ≤ collectionMinDegree G := by
    rw [le_collectionMinDegree_real_iff]; intro i
    obtain ⟨v, hv⟩ := (G i).exists_minimal_degree_vertex
    rw [hv]
    let mate : Fin n := if v = i then i + 1 else i
    have hsub : Finset.univ \ {v, mate} ⊆ (G i).neighborFinset v := fun w hw ↦ by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      rw [mem_neighborFinset]
      refine ⟨fun hvw ↦ hw.2.1 hvw.symm, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact hw.2.2 (by simp [mate])
      · rintro ⟨rfl, rfl⟩; exact hw.2.2 (by simp [mate, (hne_succ w).symm])
    have hcard_ge : n - 2 ≤ (G i).degree v := by
      have hle2 : ({v, mate} : Finset (Fin n)).card ≤ 2 := Finset.card_insert_le v {mate}
      have hsdiff := Finset.le_card_sdiff ({v, mate} : Finset (Fin n)) Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hsdiff
      have hsub_card := Finset.card_le_card hsub
      rw [(G i).card_neighborFinset_eq_degree v] at hsub_card; omega
    have hdeg_r : ((n - 2 : ℕ) : ℝ) ≤ ((G i).degree v : ℝ) := Nat.cast_le.mpr hcard_ge
    rw [Nat.cast_sub (by omega : 2 ≤ n)] at hdeg_r
    push_cast at hdeg_r
    have hn6_r : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn6
    linarith
  have hn1 : n₁ ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (le_max_left n₁ n₂).trans (le_max_left _ 6)
  have hn2 : n₂ ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (le_max_right n₁ n₂).trans (le_max_left _ 6)
  have hdeg_card : (1 / 2 + (1 / 6 : ℝ)) * Fintype.card (Fin n) ≤ collectionMinDegree G := by
    rwa [Fintype.card_fin]
  let G' : Fin (Fintype.card (Fin n)) → SimpleGraph (Fin n) :=
    fun j ↦ G (finCongr (Fintype.card_fin n) j)
  have hdeg_comp : (1 / 2 + (1 / 6 : ℝ)) * Fintype.card (Fin n) ≤ collectionMinDegree G' := by
    have : Nonempty (Fin (Fintype.card (Fin n))) := ⟨⟨0, by rw [Fintype.card_fin]; omega⟩⟩
    rw [le_collectionMinDegree_real_iff]; intro j
    calc (1 / 2 + (1 / 6 : ℝ)) * (Fintype.card (Fin n) : ℝ)
        = (1 / 2 + (1 / 6 : ℝ)) * (n : ℝ) := by rw [Fintype.card_fin]
      _ ≤ ((G (finCongr (Fintype.card_fin n) j)).minDegree : ℝ) :=
        ((le_collectionMinDegree_real_iff G).mp hdeg) (finCongr (Fintype.card_fin n) j)
  exact ⟨n, G, inferInstance, hn6, hne_top, hinj, hdeg,
    huniv hn2 G hdeg_card, (hcan hn1 G' hdeg_comp).1⟩

end NonVacuityWitnesses

end Papers.arxiv_2310_04138
