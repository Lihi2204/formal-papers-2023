module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiao Ju, Shenwei Huang, "Near Optimal
   Colourability on Hereditary Graph Families", arXiv:2303.18003,
   https://arxiv.org/abs/2303.18003, DOI: https://doi.org/10.1016/j.tcs.2024.114465. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Split

import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Holes, Antiholes, `P₄ ∨ Kₙ`, and the Large-Antihole Clique Bound (`arXiv:2303.18003`)

This module formalizes under standard Lean axioms the hole, antihole, and `P₄ ∨ Kₙ` foundations
and the complete proof of the large-antihole clique-number bound (`\label{thm:big_antihole}`) from
Yiao Ju and Shenwei Huang, *Near Optimal Colourability on Hereditary Graph Families*
(`arXiv:2303.18003`):

1. **Holes and antiholes (`\label{sec:intro}`)**:
   - `HasHole`, `HasHoleFrom`, `HasAntihole`, and `HasAntiholeGe` on canonical `SimpleGraph V`
     carriers over arbitrary vertex types, with `_def` and `_iff` characterizations, threshold
     simplifications for `4 ≤ k`, complement dualities (`hasAntihole_iff_compl_hasHole`,
     `hasAntiholeGe_iff_compl_hasHoleFrom`), induced embedding pushforwards and pullbacks,
     isomorphism invariance, and `⊥`/`⊤` base exclusions.
2. **The forbidden join graph `P₄ ∨ Kₙ` (`\label{sec:intro}`, `\label{sec:2k2p4kp}`)**:
   - `p4JoinClique n` defined as `(pathGraph 4).join (⊤ : SimpleGraph (Fin n))` on `Fin 4 ⊕ Fin n`,
     together with decidability, `@[simp]` adjacency characterizations, the `n = 0` isomorphism
     `p4JoinCliqueZeroIso : p4JoinClique 0 ≃g pathGraph 4`, parameter monotonicity
     `p4JoinCliqueEmbeddingOfLE`, complement duality
     `p4JoinCliqueComplIso : (p4JoinClique n)ᶜ ≃g (pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin n))`,
     exact clique number `(p4JoinClique n).cliqueNum = n + 2`, and induced-embedding constructors
     from an induced `P₄` complete to an `n`-clique.
3. **Antihole embeddings, antihole clique numbers, and `\label{thm:big_antihole}`**:
   - `p4JoinCliqueEmbeddingComplCycleGraph` and `p4JoinClique_isIndContained_compl_cycleGraph`:
     `p4JoinClique n ⊴ (cycleGraph r)ᶜ` whenever `2 * n + 5 ≤ r`, forcing `r ≤ 2 * n + 4` in
     any `(p4JoinClique n)`-free graph.
   - `cliqueNum_compl_cycleGraph_eq_div_two`: `(cycleGraph r)ᶜ.cliqueNum = r / 2` for every
     `4 ≤ r`.
   - Neighborhood-fiber (`N_S`) partition of `V \ Q` around an induced `(cycleGraph r)ᶜ` (`6 ≤ r`),
     yielding `cliqueNum_le_of_compl_cycleGraph_embedding`, `bigAntiholeCliqueBound`,
     `cliqueNum_le_bigAntiholeCliqueBound`, and the existential clique bound
     `exists_cliqueNum_bound_of_hasAntiholeGe_six`.
4. **Joint non-vacuity and hypothesis-sharpness witnesses**:
   - `compl_cycleGraph_six_big_antihole_witness`: for every `1 ≤ n`, `(cycleGraph 6)ᶜ` is
     simultaneously `twoK2Graph`-free, `(p4JoinClique n)`-free, and contains an antihole on `6` or
     more vertices, with `((cycleGraph 6)ᶜ).cliqueNum = 3`.
   - `not_exists_cliqueNum_bound_of_hasAntiholeGe_six_without_p4JoinClique` and
     `not_exists_cliqueNum_bound_of_hasAntiholeGe_six_without_twoK2Graph`: independent necessity of
     both forbidden induced subgraphs `P₄ ∨ Kₙ` and `2K₂`.

## Main declarations

- `HasHole`, `HasHoleFrom`, `HasAntihole`, `HasAntiholeGe`, `hasAntihole_iff_compl_hasHole`,
  `hasAntiholeGe_iff_compl_hasHoleFrom`
- `p4JoinClique`, `p4JoinCliqueZeroIso`, `p4JoinCliqueEmbeddingOfLE`, `p4JoinCliqueComplIso`,
  `p4JoinCliqueEmbedding`, `cliqueNum_p4JoinClique`
- `pathSumBotEmbeddingCycleGraph`, `p4JoinCliqueEmbeddingComplCycleGraph`,
  `p4JoinClique_isIndContained_compl_cycleGraph`,
  `le_two_mul_add_four_of_compl_cycleGraph_embedding`
- `cliqueNum_compl_cycleGraph_eq_div_two`, `cliqueNum_compl_cycleGraph_le`
- `bigAntiholeCliqueBound`, `cliqueNum_le_of_compl_cycleGraph_embedding`,
  `cliqueNum_le_bigAntiholeCliqueBound`, `exists_cliqueNum_bound_of_hasAntiholeGe_six`
- `isInducedSubgraphFree_compl_cycleGraph_twoK2Graph`,
  `isInducedSubgraphFree_compl_cycleGraph_six_p4JoinClique`,
  `compl_cycleGraph_six_big_antihole_witness`,
  `not_exists_cliqueNum_bound_of_hasAntiholeGe_six_without_p4JoinClique`,
  `not_exists_cliqueNum_bound_of_hasAntiholeGe_six_without_twoK2Graph`

## Source correspondence

All references are to `main.tex` (`arXiv:2303.18003v2`):
- `\label{sec:intro}` (lines 86–90): `HasHole`, `HasHoleFrom`, `HasAntihole`, `HasAntiholeGe`,
  `p4JoinClique`, and their complement/embedding/isomorphism APIs.
- Lemma 3 (`\label{thm:big_antihole}`, `\label{sec:2k2p4kp}`, lines 336–350):
  `p4JoinClique_isIndContained_compl_cycleGraph`,
  `le_two_mul_add_four_of_compl_cycleGraph_embedding`,
  `cliqueNum_compl_cycleGraph_eq_div_two`, `bigAntiholeCliqueBound`,
  `cliqueNum_le_of_compl_cycleGraph_embedding`, `cliqueNum_le_bigAntiholeCliqueBound`, and
  `exists_cliqueNum_bound_of_hasAntiholeGe_six`, accompanied by non-vacuity and sharpness witnesses
  (`compl_cycleGraph_six_big_antihole_witness`,
  `not_exists_cliqueNum_bound_of_hasAntiholeGe_six_without_p4JoinClique`,
  `not_exists_cliqueNum_bound_of_hasAntiholeGe_six_without_twoK2Graph`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_18003

open SimpleGraph

/-! ### 1. Holes and Antiholes -/

section HolesAndAntiholes

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Equivalence between induced embeddings `Hᶜ ↪g G` and induced embeddings `H ↪g Gᶜ`, sharing the
same underlying vertex injection. -/
def complLeftEmbeddingEquiv (G : SimpleGraph V) (H : SimpleGraph W) :
    (Hᶜ ↪g G) ≃ (H ↪g Gᶜ) where
  toFun f :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := fun {a b} ↦ by
        rcases eq_or_ne a b with rfl | hab
        · simp
        · have h := f.map_rel_iff' (a := a) (b := b)
          simp only [compl_adj, ne_eq, f.toEmbedding.injective.eq_iff, hab, not_false_eq_true,
            true_and] at h ⊢
          exact not_iff_comm.mp h.symm }
  invFun f :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := fun {a b} ↦ by
        rcases eq_or_ne a b with rfl | hab
        · simp
        · have h := f.map_rel_iff' (a := a) (b := b)
          simp only [compl_adj, ne_eq, f.toEmbedding.injective.eq_iff, hab, not_false_eq_true,
            true_and] at h ⊢
          exact (not_iff_comm.mp h).symm }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem complLeftEmbeddingEquiv_apply (f : Hᶜ ↪g G) (x : W) :
    complLeftEmbeddingEquiv G H f x = f x := rfl
@[simp] theorem complLeftEmbeddingEquiv_symm_apply (f : H ↪g Gᶜ) (x : W) :
    (complLeftEmbeddingEquiv G H).symm f x = f x := rfl

/-- Complemented induced containment `(cycleGraph r)ᶜ ⊴ G` is equivalent to `cycleGraph r ⊴ Gᶜ`. -/
@[simp, grind =]
theorem compl_cycleGraph_isIndContained_iff (G : SimpleGraph V) (r : ℕ) :
    (cycleGraph r)ᶜ ⊴ G ↔ cycleGraph r ⊴ Gᶜ :=
  (complLeftEmbeddingEquiv G (cycleGraph r)).nonempty_congr

/-- A simple graph `G` has a **hole** if it contains an induced cycle `cycleGraph r` on `r ≥ 4`
vertices. -/
def HasHole (G : SimpleGraph V) : Prop := ∃ r : ℕ, 4 ≤ r ∧ cycleGraph r ⊴ G

lemma hasHole_def (G : SimpleGraph V) : HasHole G = (∃ r : ℕ, 4 ≤ r ∧ cycleGraph r ⊴ G) := rfl
@[grind =] theorem hasHole_iff : HasHole G ↔ ∃ r : ℕ, 4 ≤ r ∧ cycleGraph r ⊴ G := Iff.rfl

/-- A simple graph `G` has a **hole on at least `k` vertices** if it contains an induced cycle
`cycleGraph r` with `4 ≤ r` and `k ≤ r`. -/
def HasHoleFrom (G : SimpleGraph V) (k : ℕ) : Prop := ∃ r : ℕ, 4 ≤ r ∧ k ≤ r ∧ cycleGraph r ⊴ G

lemma hasHoleFrom_def (G : SimpleGraph V) (k : ℕ) :
    HasHoleFrom G k = (∃ r : ℕ, 4 ≤ r ∧ k ≤ r ∧ cycleGraph r ⊴ G) := rfl

@[grind =] theorem hasHoleFrom_iff {k : ℕ} :
    HasHoleFrom G k ↔ ∃ r : ℕ, 4 ≤ r ∧ k ≤ r ∧ cycleGraph r ⊴ G := Iff.rfl

theorem hasHoleFrom_iff_max {k : ℕ} :
    HasHoleFrom G k ↔ ∃ r : ℕ, max 4 k ≤ r ∧ cycleGraph r ⊴ G := by
  simp only [hasHoleFrom_iff, max_le_iff, and_assoc]

@[simp, grind =] theorem hasHoleFrom_iff_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    HasHoleFrom G k ↔ ∃ r : ℕ, k ≤ r ∧ cycleGraph r ⊴ G :=
  exists_congr fun _ ↦ ⟨fun ⟨_, hkr, hc⟩ ↦ ⟨hkr, hc⟩, fun ⟨hkr, hc⟩ ↦ ⟨hk.trans hkr, hkr, hc⟩⟩

theorem hasHoleFrom_four_iff : HasHoleFrom G 4 ↔ HasHole G := by
  rw [hasHoleFrom_iff_of_four_le le_rfl, hasHole_iff]

/-- A simple graph `G` has an **antihole** if it contains the complement `(cycleGraph r)ᶜ` of an
induced cycle on `r ≥ 4` vertices. -/
def HasAntihole (G : SimpleGraph V) : Prop := ∃ r : ℕ, 4 ≤ r ∧ (cycleGraph r)ᶜ ⊴ G

lemma hasAntihole_def (G : SimpleGraph V) :
    HasAntihole G = (∃ r : ℕ, 4 ≤ r ∧ (cycleGraph r)ᶜ ⊴ G) := rfl

@[grind =] theorem hasAntihole_iff : HasAntihole G ↔ ∃ r : ℕ, 4 ≤ r ∧ (cycleGraph r)ᶜ ⊴ G :=
  Iff.rfl

/-- A simple graph `G` has an **antihole on at least `k` vertices** if it contains the complement
`(cycleGraph r)ᶜ` of a cycle with `4 ≤ r` and `k ≤ r`. -/
def HasAntiholeGe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ r : ℕ, 4 ≤ r ∧ k ≤ r ∧ (cycleGraph r)ᶜ ⊴ G

lemma hasAntiholeGe_def (G : SimpleGraph V) (k : ℕ) :
    HasAntiholeGe G k = (∃ r : ℕ, 4 ≤ r ∧ k ≤ r ∧ (cycleGraph r)ᶜ ⊴ G) := rfl

@[grind =] theorem hasAntiholeGe_iff {k : ℕ} :
    HasAntiholeGe G k ↔ ∃ r : ℕ, 4 ≤ r ∧ k ≤ r ∧ (cycleGraph r)ᶜ ⊴ G := Iff.rfl

theorem hasAntiholeGe_iff_max {k : ℕ} :
    HasAntiholeGe G k ↔ ∃ r : ℕ, max 4 k ≤ r ∧ (cycleGraph r)ᶜ ⊴ G := by
  simp only [hasAntiholeGe_iff, max_le_iff, and_assoc]

@[simp, grind =] theorem hasAntiholeGe_iff_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    HasAntiholeGe G k ↔ ∃ r : ℕ, k ≤ r ∧ (cycleGraph r)ᶜ ⊴ G :=
  exists_congr fun _ ↦ ⟨fun ⟨_, hkr, hc⟩ ↦ ⟨hkr, hc⟩, fun ⟨hkr, hc⟩ ↦ ⟨hk.trans hkr, hkr, hc⟩⟩

theorem hasAntiholeGe_four_iff : HasAntiholeGe G 4 ↔ HasAntihole G := by
  rw [hasAntiholeGe_iff_of_four_le le_rfl, hasAntihole_iff]

@[grind =] theorem hasAntiholeGe_six_iff :
    HasAntiholeGe G 6 ↔ ∃ r : ℕ, 6 ≤ r ∧ (cycleGraph r)ᶜ ⊴ G :=
  hasAntiholeGe_iff_of_four_le (by omega)

/-- A graph `G` has an antihole if and only if its complement `Gᶜ` has a hole. -/
theorem hasAntihole_iff_compl_hasHole : HasAntihole G ↔ HasHole Gᶜ := by
  simp only [hasAntihole_iff, hasHole_iff, compl_cycleGraph_isIndContained_iff]
@[simp, grind =] theorem hasHole_compl_iff : HasHole Gᶜ ↔ HasAntihole G :=
  hasAntihole_iff_compl_hasHole.symm
@[simp, grind =] theorem hasAntihole_compl_iff : HasAntihole Gᶜ ↔ HasHole G := by
  rw [hasAntihole_iff_compl_hasHole, compl_compl]

/-- A graph `G` has an antihole on at least `k` vertices if and only if `Gᶜ` has a hole on at least
`k` vertices. -/
theorem hasAntiholeGe_iff_compl_hasHoleFrom {k : ℕ} :
    HasAntiholeGe G k ↔ HasHoleFrom Gᶜ k := by
  simp only [hasAntiholeGe_iff, hasHoleFrom_iff, compl_cycleGraph_isIndContained_iff]

@[simp, grind =] theorem hasHoleFrom_compl_iff {k : ℕ} : HasHoleFrom Gᶜ k ↔ HasAntiholeGe G k :=
  hasAntiholeGe_iff_compl_hasHoleFrom.symm
@[simp, grind =] theorem hasAntiholeGe_compl_iff {k : ℕ} :
    HasAntiholeGe Gᶜ k ↔ HasHoleFrom G k := by
  rw [hasAntiholeGe_iff_compl_hasHoleFrom, compl_compl]

theorem hasHoleFrom_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasHoleFrom G k₂) : HasHoleFrom G k₁ :=
  let ⟨r, hr4, hrk, hc⟩ := h; ⟨r, hr4, hk.trans hrk, hc⟩
theorem hasHole_of_hasHoleFrom {k : ℕ} (h : HasHoleFrom G k) : HasHole G :=
  let ⟨r, hr4, _, hc⟩ := h; ⟨r, hr4, hc⟩
theorem hasAntiholeGe_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasAntiholeGe G k₂) :
    HasAntiholeGe G k₁ :=
  let ⟨r, hr4, hrk, hc⟩ := h; ⟨r, hr4, hk.trans hrk, hc⟩
theorem hasAntihole_of_hasAntiholeGe {k : ℕ} (h : HasAntiholeGe G k) : HasAntihole G :=
  let ⟨r, hr4, _, hc⟩ := h; ⟨r, hr4, hc⟩

theorem hasHoleFrom_of_cycleGraph_embedding {r k : ℕ} (hr4 : 4 ≤ r) (hrk : k ≤ r)
    (f : cycleGraph r ↪g G) : HasHoleFrom G k := ⟨r, hr4, hrk, ⟨f⟩⟩

theorem hasAntiholeGe_of_compl_cycleGraph_embedding {r k : ℕ} (hr4 : 4 ≤ r) (hrk : k ≤ r)
    (f : (cycleGraph r)ᶜ ↪g G) : HasAntiholeGe G k := ⟨r, hr4, hrk, ⟨f⟩⟩

theorem hasAntiholeGe_of_cycleGraph_compl_embedding {r k : ℕ} (hr4 : 4 ≤ r) (hrk : k ≤ r)
    (f : cycleGraph r ↪g Gᶜ) : HasAntiholeGe G k :=
  ⟨r, hr4, hrk, ⟨(complLeftEmbeddingEquiv G (cycleGraph r)).symm f⟩⟩

/-- An induced graph embedding pushes holes forward. -/
theorem hasHole_of_embedding (f : G ↪g H) (hG : HasHole G) : HasHole H :=
  let ⟨r, hr, ⟨e⟩⟩ := hG; ⟨r, hr, ⟨f.comp e⟩⟩

/-- An induced graph embedding pushes lower-bounded holes forward. -/
theorem hasHoleFrom_of_embedding (f : G ↪g H) {k : ℕ} (hG : HasHoleFrom G k) : HasHoleFrom H k :=
  let ⟨r, hr4, hrk, ⟨e⟩⟩ := hG; ⟨r, hr4, hrk, ⟨f.comp e⟩⟩

/-- An induced graph embedding pushes antiholes forward. -/
theorem hasAntihole_of_embedding (f : G ↪g H) (hG : HasAntihole G) : HasAntihole H :=
  let ⟨r, hr, ⟨e⟩⟩ := hG; ⟨r, hr, ⟨f.comp e⟩⟩

/-- An induced graph embedding pushes lower-bounded antiholes forward. -/
theorem hasAntiholeGe_of_embedding (f : G ↪g H) {k : ℕ} (hG : HasAntiholeGe G k) :
    HasAntiholeGe H k :=
  let ⟨r, hr4, hrk, ⟨e⟩⟩ := hG; ⟨r, hr4, hrk, ⟨f.comp e⟩⟩

/-- Exclusion of antiholes of order at least `k` pulls back along induced graph embeddings. -/
theorem not_hasAntiholeGe_of_embedding (f : G ↪g H) {k : ℕ} (hH : ¬ HasAntiholeGe H k) :
    ¬ HasAntiholeGe G k := fun hG ↦ hH (hasAntiholeGe_of_embedding f hG)

/-- Exclusion of antiholes of order at least `k` is inherited by induced subgraphs. -/
theorem not_hasAntiholeGe_induce {k : ℕ} (hG : ¬ HasAntiholeGe G k) (S : Set V) :
    ¬ HasAntiholeGe (G.induce S) k :=
  not_hasAntiholeGe_of_embedding (Embedding.induce S) hG

theorem iso_hasHole_iff (e : G ≃g H) : HasHole G ↔ HasHole H :=
  ⟨hasHole_of_embedding e.toEmbedding, hasHole_of_embedding e.symm.toEmbedding⟩
theorem iso_hasHoleFrom_iff (e : G ≃g H) {k : ℕ} : HasHoleFrom G k ↔ HasHoleFrom H k :=
  ⟨hasHoleFrom_of_embedding e.toEmbedding, hasHoleFrom_of_embedding e.symm.toEmbedding⟩
theorem iso_hasAntihole_iff (e : G ≃g H) : HasAntihole G ↔ HasAntihole H :=
  ⟨hasAntihole_of_embedding e.toEmbedding, hasAntihole_of_embedding e.symm.toEmbedding⟩
theorem iso_hasAntiholeGe_iff (e : G ≃g H) {k : ℕ} : HasAntiholeGe G k ↔ HasAntiholeGe H k :=
  ⟨hasAntiholeGe_of_embedding e.toEmbedding, hasAntiholeGe_of_embedding e.symm.toEmbedding⟩

@[simp] theorem not_hasHole_bot : ¬ HasHole (⊥ : SimpleGraph V) := by
  rintro ⟨r, hr, ⟨f⟩⟩
  have : NeZero r := ⟨by omega⟩
  exact f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (m := r) (by omega) 0)

@[simp] theorem not_hasHole_top : ¬ HasHole (⊤ : SimpleGraph V) := by
  rintro ⟨r, hr, ⟨f⟩⟩
  let u : Fin r := ⟨0, by omega⟩
  let v : Fin r := ⟨2, by omega⟩
  have huv : u ≠ v := by simp [u, v]
  have hadj : (cycleGraph r).Adj u v := f.map_adj_iff.mp ((top_adj _ _).mpr (f.injective.ne huv))
  rcases cycleGraph_adj'.mp hadj with h1 | h2
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by simp [u, v]))] at h1
    simp only [u, v] at h1; omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp [u, v]))] at h2
    simp only [u, v] at h2; omega

@[simp] theorem not_hasHoleFrom_bot {k : ℕ} : ¬ HasHoleFrom (⊥ : SimpleGraph V) k :=
  fun h ↦ not_hasHole_bot (hasHole_of_hasHoleFrom h)
@[simp] theorem not_hasHoleFrom_top {k : ℕ} : ¬ HasHoleFrom (⊤ : SimpleGraph V) k :=
  fun h ↦ not_hasHole_top (hasHole_of_hasHoleFrom h)

@[simp] theorem not_hasAntihole_bot : ¬ HasAntihole (⊥ : SimpleGraph V) := by
  rw [hasAntihole_iff_compl_hasHole, compl_bot]; exact not_hasHole_top
@[simp] theorem not_hasAntihole_top : ¬ HasAntihole (⊤ : SimpleGraph V) := by
  rw [hasAntihole_iff_compl_hasHole, compl_top]; exact not_hasHole_bot

@[simp] theorem not_hasAntiholeGe_bot {k : ℕ} : ¬ HasAntiholeGe (⊥ : SimpleGraph V) k :=
  fun h ↦ not_hasAntihole_bot (hasAntihole_of_hasAntiholeGe h)
@[simp] theorem not_hasAntiholeGe_top {k : ℕ} : ¬ HasAntiholeGe (⊤ : SimpleGraph V) k :=
  fun h ↦ not_hasAntihole_top (hasAntihole_of_hasAntiholeGe h)

end HolesAndAntiholes

/-! ### 2. The Join Graph `P₄ ∨ Kₙ` (`p4JoinClique`) -/

section P4JoinClique

/-- The complete join `P₄ ∨ Kₙ` of the `4`-vertex path `pathGraph 4` and the `n`-vertex complete
graph `⊤ : SimpleGraph (Fin n)` on `Fin 4 ⊕ Fin n`. -/
def p4JoinClique (n : ℕ) : SimpleGraph (Fin 4 ⊕ Fin n) :=
  (pathGraph 4).join (⊤ : SimpleGraph (Fin n))

lemma p4JoinClique_def (n : ℕ) :
    p4JoinClique n = (pathGraph 4).join (⊤ : SimpleGraph (Fin n)) := rfl

/-- Decidable adjacency instance for `p4JoinClique`. -/
scoped instance instDecidableRelP4JoinCliqueAdj (n : ℕ) : DecidableRel (p4JoinClique n).Adj :=
  inferInstanceAs (DecidableRel ((pathGraph 4).join (⊤ : SimpleGraph (Fin n))).Adj)

@[simp, grind =] theorem p4JoinClique_adj_inl {n : ℕ} {i j : Fin 4} :
    (p4JoinClique n).Adj (.inl i) (.inl j) ↔ (pathGraph 4).Adj i j := Iff.rfl
@[simp, grind =] theorem p4JoinClique_adj_inr {n : ℕ} {i j : Fin n} :
    (p4JoinClique n).Adj (.inr i) (.inr j) ↔ i ≠ j := top_adj i j
@[simp, grind .] theorem p4JoinClique_adj_inl_inr (n : ℕ) (i : Fin 4) (j : Fin n) :
    (p4JoinClique n).Adj (.inl i) (.inr j) := trivial
@[simp, grind .] theorem p4JoinClique_adj_inr_inl (n : ℕ) (j : Fin n) (i : Fin 4) :
    (p4JoinClique n).Adj (.inr j) (.inl i) := trivial

/-- At `n = 0`, `p4JoinClique 0` (`P₄ ∨ K₀`) is canonically isomorphic to `pathGraph 4`. -/
def p4JoinCliqueZeroIso : p4JoinClique 0 ≃g pathGraph 4 where
  toFun | .inl i => i | .inr j => j.elim0
  invFun := Sum.inl
  left_inv | .inl _ => rfl | .inr j => j.elim0
  right_inv _ := rfl
  map_rel_iff' := fun {x y} ↦ match x, y with
    | .inl _, .inl _ => Iff.rfl | .inl _, .inr j => j.elim0 | .inr j, _ => j.elim0

@[simp] theorem p4JoinCliqueZeroIso_apply_inl (i : Fin 4) : p4JoinCliqueZeroIso (.inl i) = i := rfl
@[simp] theorem p4JoinCliqueZeroIso_symm_apply (i : Fin 4) :
    p4JoinCliqueZeroIso.symm i = .inl i := rfl

/-- Monotone induced embedding `p4JoinClique m ↪g p4JoinClique n` for `m ≤ n`. -/
def p4JoinCliqueEmbeddingOfLE {m n : ℕ} (h : m ≤ n) : p4JoinClique m ↪g p4JoinClique n :=
  Embedding.join Embedding.refl
    { toEmbedding := ⟨Fin.castLE h, Fin.castLE_injective h⟩
      map_rel_iff' := fun {i j} ↦ by simp [(Fin.castLE_injective h).ne_iff] }

@[simp] theorem p4JoinCliqueEmbeddingOfLE_apply_inl {m n : ℕ} (h : m ≤ n) (i : Fin 4) :
    p4JoinCliqueEmbeddingOfLE h (.inl i) = .inl i := rfl
@[simp] theorem p4JoinCliqueEmbeddingOfLE_apply_inr {m n : ℕ} (h : m ≤ n) (j : Fin m) :
    p4JoinCliqueEmbeddingOfLE h (.inr j) = .inr (Fin.castLE h j) := rfl

/-- Monotonicity of `p4JoinClique` with respect to induced subgraph containment. -/
theorem p4JoinClique_isIndContained_of_le {m n : ℕ} (h : m ≤ n) :
    p4JoinClique m ⊴ p4JoinClique n := ⟨p4JoinCliqueEmbeddingOfLE h⟩

/-- If `G` is `(p4JoinClique m)`-free and `m ≤ n`, then `G` is `(p4JoinClique n)`-free. -/
theorem isInducedSubgraphFree_p4JoinClique_mono {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    (h : m ≤ n) (hG : G.IsInducedSubgraphFree (p4JoinClique m)) :
    G.IsInducedSubgraphFree (p4JoinClique n) :=
  hG.mono_right (p4JoinClique_isIndContained_of_le h)

/-- Canonical isomorphism `(p4JoinClique n)ᶜ ≃g (pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin n))`,
combining De Morgan join/sum duality with self-complementarity of `pathGraph 4`. -/
def p4JoinCliqueComplIso (n : ℕ) :
    (p4JoinClique n)ᶜ ≃g (pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin n)) where
  toEquiv := pathGraphFourComplIso.symm.toEquiv.sumCongr (Equiv.refl (Fin n))
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · change ((pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin n))).Adj
          (.inl (pathGraphFourComplIso.symm i)) (.inl (pathGraphFourComplIso.symm j)) ↔
        (p4JoinClique n)ᶜ.Adj (.inl i) (.inl j)
      rw [sum_adj_inl, pathGraphFourComplIso.symm.map_adj_iff, compl_adj, compl_adj]
      simp
    · simp [compl_adj]
    · simp [compl_adj]
    · simp [compl_adj]

@[simp] theorem p4JoinCliqueComplIso_apply_inl (n : ℕ) (i : Fin 4) :
    p4JoinCliqueComplIso n (.inl i) = .inl (pathGraphFourComplIso.symm i) := rfl
@[simp] theorem p4JoinCliqueComplIso_apply_inr (n : ℕ) (j : Fin n) :
    p4JoinCliqueComplIso n (.inr j) = .inr j := rfl
@[simp] theorem p4JoinCliqueComplIso_symm_apply_inl (n : ℕ) (i : Fin 4) :
    (p4JoinCliqueComplIso n).symm (.inl i) = .inl (pathGraphFourComplIso i) := rfl
@[simp] theorem p4JoinCliqueComplIso_symm_apply_inr (n : ℕ) (j : Fin n) :
    (p4JoinCliqueComplIso n).symm (.inr j) = .inr j := rfl

private lemma cliqueNum_pathGraph_four : (pathGraph 4).cliqueNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (pathGraph 4).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have hadj_ab := hs.isClique (hts (by simp)) (hts (by simp)) hab
    have hadj_ac := hs.isClique (hts (by simp)) (hts (by simp)) hac
    have hadj_bc := hs.isClique (hts (by simp)) (hts (by simp)) hbc
    rw [pathGraph_adj] at hadj_ab hadj_ac hadj_bc; omega
  · have hcl : (pathGraph 4).IsClique (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | decide
    simpa using hcl.card_le_cliqueNum

/-- For every `n : ℕ`, the clique number of `p4JoinClique n` is `n + 2`. -/
@[simp] theorem cliqueNum_p4JoinClique (n : ℕ) : (p4JoinClique n).cliqueNum = n + 2 := by
  rw [p4JoinClique_def, cliqueNum_join, cliqueNum_pathGraph_four, cliqueNum_top, Nat.card_fin,
    add_comm]

/-- Construct an induced embedding `p4JoinClique n ↪g G` from an induced `4`-vertex path
`p : pathGraph 4 ↪g G` and an `n`-clique `q : (⊤ : SimpleGraph (Fin n)) ↪g G` whose vertices are
complete to `Set.range p` (vertex disjointness is automatic by irreflexivity of `G`). -/
def p4JoinCliqueEmbedding {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (p : pathGraph 4 ↪g G) (q : (⊤ : SimpleGraph (Fin n)) ↪g G)
    (hcomp : ∀ (i : Fin 4) (j : Fin n), G.Adj (p i) (q j)) :
    p4JoinClique n ↪g G where
  toFun := Sum.elim p q
  inj' := by
    intro x y heq
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> dsimp at heq
    · exact congrArg Sum.inl (p.injective heq)
    · exact absurd (heq ▸ hcomp i₁ j₂) (G.loopless.irrefl _)
    · exact absurd (heq ▸ (hcomp i₂ j₁).symm) (G.loopless.irrefl _)
    · exact congrArg Sum.inr (q.injective heq)
  map_rel_iff' {x y} := by
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
    · exact p.map_adj_iff
    · simpa using hcomp i₁ j₂
    · simpa using (hcomp i₂ j₁).symm
    · exact q.map_adj_iff

@[simp] theorem p4JoinCliqueEmbedding_apply_inl {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (p : pathGraph 4 ↪g G) (q : (⊤ : SimpleGraph (Fin n)) ↪g G)
    (hcomp : ∀ (i : Fin 4) (j : Fin n), G.Adj (p i) (q j)) (i : Fin 4) :
    p4JoinCliqueEmbedding p q hcomp (.inl i) = p i := rfl

@[simp] theorem p4JoinCliqueEmbedding_apply_inr {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (p : pathGraph 4 ↪g G) (q : (⊤ : SimpleGraph (Fin n)) ↪g G)
    (hcomp : ∀ (i : Fin 4) (j : Fin n), G.Adj (p i) (q j)) (j : Fin n) :
    p4JoinCliqueEmbedding p q hcomp (.inr j) = q j := rfl

/-- In a `(p4JoinClique n)`-free graph `G`, no `n`-clique `K : Finset V` can be complete to an
induced `4`-vertex path `p : pathGraph 4 ↪g G`. -/
theorem not_isNClique_complete_pathGraph_four {V : Type*}
    {G : SimpleGraph V} {n : ℕ} (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (p : pathGraph 4 ↪g G) {K : Finset V} (hK : G.IsNClique n K)
    (hcomp : ∀ i : Fin 4, ∀ u ∈ K, G.Adj (p i) u) : False := by
  let e : Fin n ≃ K := (finCongr hK.card_eq.symm).trans K.equivFin.symm
  let q : (⊤ : SimpleGraph (Fin n)) ↪g G :=
    { toEmbedding := ⟨fun j ↦ (e j).1, fun j₁ j₂ h ↦ e.injective (Subtype.ext h)⟩
      map_rel_iff' := fun {j₁ j₂} ↦ by
        change G.Adj (e j₁).1 (e j₂).1 ↔ (⊤ : SimpleGraph (Fin n)).Adj j₁ j₂
        rcases eq_or_ne j₁ j₂ with rfl | hj
        · simp
        · exact ⟨fun _ ↦ hj,
            fun _ ↦ hK.isClique (e j₁).2 (e j₂).2 fun h ↦ hj (e.injective (Subtype.ext h))⟩ }
  exact hp4k ⟨p4JoinCliqueEmbedding p q fun i j ↦ hcomp i (e j).1 (e j).2⟩

end P4JoinClique

/-! ### 3. Embedding `P₄ ∨ Kₙ` in Large Antiholes and Antihole Clique Numbers -/

section AntiholeEmbeddingsAndCliqueNum

private lemma cycleGraph_adj_iff_of_add_one_lt {r : ℕ} (hr : 3 ≤ r) {a b : Fin r}
    (ha : a.val + 1 < r) (hb : b.val + 1 < r) :
    (cycleGraph r).Adj a b ↔ b.val = a.val + 1 ∨ a.val = b.val + 1 := by
  have : NeZero r := ⟨by omega⟩
  have h1r : (1 : Fin r).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hval_add_one {x : Fin r} (hx : x.val + 1 < r) : (x + 1).val = x.val + 1 := by
    rw [Fin.val_add, h1r, Nat.mod_eq_of_lt hx]
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact Or.inl (hval_add_one ha)
    · exact Or.inr (hval_add_one hb)
  · rcases h with hba | hab
    · exact Fin.ext (hba.trans (hval_add_one ha).symm) ▸ TauCeti.cycleGraph_adj_add_one hr a
    · exact Fin.ext (hab.trans (hval_add_one hb).symm) ▸
        (TauCeti.cycleGraph_adj_add_one hr b).symm

/-- Explicit induced graph embedding `(pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin n)) ↪g cycleGraph r`
for `2 * n + 5 ≤ r`, mapping `.inl i ↦ i` (`0, 1, 2, 3`) and `.inr j ↦ 5 + 2 * j`. -/
def pathSumBotEmbeddingCycleGraph (n : ℕ) {r : ℕ} (hr : 2 * n + 5 ≤ r) :
    (pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin n)) ↪g cycleGraph r :=
  let fn : Fin 4 ⊕ Fin n → Fin r := fun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨5 + 2 * j.val, by omega⟩
  { toEmbedding := ⟨fn, fun x y heq ↦ by
      rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> dsimp [fn] at heq
      · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj heq))
      · have hval := Fin.mk.inj heq; omega
      · have hval := Fin.mk.inj heq; omega
      · have hval := Fin.mk.inj heq; exact congrArg Sum.inr (Fin.ext (by omega))⟩
    map_rel_iff' := fun {x y} ↦ by
      change (cycleGraph r).Adj (fn x) (fn y) ↔ _
      have hlt (z : Fin 4 ⊕ Fin n) : (fn z).val + 1 < r := by
        rcases z with i | j <;> { dsimp [fn]; omega }
      rw [cycleGraph_adj_iff_of_add_one_lt (by omega) (hlt x) (hlt y)]
      rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> dsimp [fn]
      · rw [sum_adj_inl, pathGraph_adj]; omega
      · simp only [not_adj_sum_inl_inr, iff_false]; omega
      · have hnadj : ¬ ((pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin n))).Adj (.inr j₁) (.inl i₂) :=
          fun h ↦ not_adj_sum_inl_inr i₂ j₁ h.symm
        simp only [hnadj, iff_false]; omega
      · rw [sum_adj_inr, bot_adj]; simp only [iff_false]; omega }

/-- Explicit induced graph embedding `p4JoinClique n ↪g (cycleGraph r)ᶜ` whenever
`2 * n + 5 ≤ r`. -/
def p4JoinCliqueEmbeddingComplCycleGraph (n : ℕ) {r : ℕ} (hr : 2 * n + 5 ≤ r) :
    p4JoinClique n ↪g (cycleGraph r)ᶜ :=
  complLeftEmbeddingEquiv (cycleGraph r) (p4JoinClique n)
    ((pathSumBotEmbeddingCycleGraph n hr).comp (p4JoinCliqueComplIso n).toEmbedding)

/-- For every `n : ℕ` and every `r ≥ 2 * n + 5`, `p4JoinClique n` is an induced subgraph of the
antihole `(cycleGraph r)ᶜ`. -/
theorem p4JoinClique_isIndContained_compl_cycleGraph (n : ℕ) {r : ℕ} (hr : 2 * n + 5 ≤ r) :
    p4JoinClique n ⊴ (cycleGraph r)ᶜ :=
  ⟨p4JoinCliqueEmbeddingComplCycleGraph n hr⟩

/-- Any antihole `(cycleGraph r)ᶜ` embedded as an induced subgraph in a `(p4JoinClique n)`-free
graph `G` has order `r ≤ 2 * n + 4`. -/
theorem le_two_mul_add_four_of_compl_cycleGraph_embedding {V : Type*} {G : SimpleGraph V}
    {n r : ℕ} (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (f : (cycleGraph r)ᶜ ↪g G) :
    r ≤ 2 * n + 4 := by
  by_contra! hgt
  exact hp4k ⟨f.comp (p4JoinCliqueEmbeddingComplCycleGraph n (by omega))⟩

/-- For every `r ≥ 4`, the antihole `(cycleGraph r)ᶜ` has clique number `r / 2` (equivalently, the
independence number of `cycleGraph r` is `⌊r / 2⌋`). -/
theorem cliqueNum_compl_cycleGraph_eq_div_two {r : ℕ} (hr : 4 ≤ r) :
    (cycleGraph r)ᶜ.cliqueNum = r / 2 := by
  have : NeZero r := ⟨by omega⟩
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph r)ᶜ.exists_isNClique_cliqueNum
    have hindep : (cycleGraph r).IsIndepSet (s : Set (Fin r)) :=
      (cycleGraph r).isClique_compl.mp hs.isClique
    let shift : Fin r → Fin r := fun v ↦ v + 1
    have hshift_inj : Function.Injective shift := fun _ _ h ↦ add_right_cancel h
    have hdisj : Disjoint s (s.image shift) := Finset.disjoint_left.mpr fun v hv hv_img ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv_img
      have hadj := TauCeti.cycleGraph_adj_add_one (m := r) (by omega) u
      exact hindep hu hv hadj.ne hadj
    have hsum : s.card + (s.image shift).card ≤ Fintype.card (Fin r) :=
      Finset.card_union_of_disjoint hdisj ▸ Finset.card_le_univ _
    rw [Finset.card_image_of_injective s hshift_inj, Fintype.card_fin, hs.card_eq] at hsum; omega
  · let k : ℕ := r / 2
    let emb : Fin k → Fin r := fun i ↦ ⟨2 * i.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun i j hij ↦ by
      have hval : 2 * i.val = 2 * j.val := Fin.mk.inj hij
      exact Fin.ext (by omega)
    let s : Finset (Fin r) := Finset.univ.image emb
    have hcl : (cycleGraph r)ᶜ.IsClique (s : Set (Fin r)) := by
      rw [isClique_compl]
      rintro _ hu _ hv _ hadj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      have hi_lt : (emb i).val + 1 < r := by dsimp [emb]; omega
      have hj_lt : (emb j).val + 1 < r := by dsimp [emb]; omega
      rw [cycleGraph_adj_iff_of_add_one_lt (by omega) hi_lt hj_lt] at hadj
      dsimp [emb] at hadj; omega
    have hcard : s.card = k := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    simpa [hcard, k] using hcl.card_le_cliqueNum

/-- Upper bound `(cycleGraph r)ᶜ.cliqueNum ≤ r / 2` for `4 ≤ r`. -/
theorem cliqueNum_compl_cycleGraph_le {r : ℕ} (hr : 4 ≤ r) :
    (cycleGraph r)ᶜ.cliqueNum ≤ r / 2 :=
  (cliqueNum_compl_cycleGraph_eq_div_two hr).le

end AntiholeEmbeddingsAndCliqueNum

/-! ### 4. Proof of `\label{thm:big_antihole}` -/

section BigAntiholeBound

/-- Explicit upper bound `2 ^ (2 * n + 4) * n + n + 2` on `G.cliqueNum` established in the proof of
`\label{thm:big_antihole}` for `(2K₂, P₄ ∨ Kₙ)`-free graphs containing an antihole on `6` or more
vertices. -/
def bigAntiholeCliqueBound (n : ℕ) : ℕ := 2 ^ (2 * n + 4) * n + n + 2

lemma bigAntiholeCliqueBound_def (n : ℕ) :
    bigAntiholeCliqueBound n = 2 ^ (2 * n + 4) * n + n + 2 := rfl

private lemma cycleGraph_adj_iff_add_one {r : ℕ} (hr : 3 ≤ r) [NeZero r] {u v : Fin r} :
    (cycleGraph r).Adj u v ↔ v = u + 1 ∨ u = v + 1 :=
  ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦
    h.elim (fun hvu ↦ hvu ▸ TauCeti.cycleGraph_adj_add_one hr u)
      (fun huv ↦ huv ▸ (TauCeti.cycleGraph_adj_add_one hr v).symm)⟩

private lemma exists_subset_pair_add_one_of_isClique_cycleGraph {m : ℕ}
    {A : Set (Fin (m + 6))} (hA : (cycleGraph (m + 6)).IsClique A) :
    ∃ i₀ : Fin (m + 6), A ⊆ {i₀, i₀ + 1} := by
  by_cases hsub : A.Subsingleton
  · rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, Set.empty_subset _⟩
    · exact ⟨a, fun x hx ↦ Set.mem_insert_iff.mpr (Or.inl (hsub hx ha))⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
    have three_ne_zero : (1 + 1 + 1 : Fin (m + 6)) ≠ 0 := by
      intro h0
      have h1 : (1 : Fin (m + 6)).val = 1 := rfl
      have h2 : (1 + 1 : Fin (m + 6)).val = 2 := by
        rw [Fin.val_add_eq_ite, h1, ite_eq_right_iff.mpr (by omega)]
      have h3 : (1 + 1 + 1 : Fin (m + 6)).val = 3 := by
        rw [Fin.val_add_eq_ite, h2, h1, ite_eq_right_iff.mpr (by omega)]
      have hval := congrArg Fin.val h0
      simp only [h3, Fin.val_zero] at hval; omega
    have close_pair {x : Fin (m + 6)} (hx : x ∈ A) (hx1 : x + 1 ∈ A) : A ⊆ {x, x + 1} := by
      intro c hc
      by_contra hc_not
      have hxc_ne : x ≠ c := fun h ↦ hc_not (Set.mem_insert_iff.mpr (Or.inl h.symm))
      have hx1c_ne : x + 1 ≠ c := fun h ↦
        hc_not (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h.symm)))
      have hxc : x = c + 1 :=
        (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hA hx hc hxc_ne)).resolve_left
          hx1c_ne.symm
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hA hx1 hc hx1c_ne) with hc2 | h2
      · have hsum : x + (1 + 1 + 1) = x + 0 := by
          calc x + (1 + 1 + 1)
              = ((x + 1) + 1) + 1 := by simp [add_assoc]
            _ = c + 1 := by rw [hc2]
            _ = x + 0 := by rw [← hxc, add_zero]
        exact three_ne_zero (add_left_cancel hsum)
      · exact hxc_ne (add_right_cancel h2)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hA ha hb hab) with rfl | rfl
    · exact ⟨a, close_pair ha hb⟩
    · exact ⟨b, close_pair hb ha⟩

private def shiftedArcFn (m : ℕ) (i₀ : Fin (m + 6)) (k : Fin 4) : Fin (m + 6) :=
  i₀ + ⟨k.val + 2, by omega⟩

private def shiftedArcPathEmbedding (m : ℕ) (i₀ : Fin (m + 6)) :
    pathGraph 4 ↪g cycleGraph (m + 6) where
  toEmbedding := ⟨shiftedArcFn m i₀, fun k₁ k₂ h ↦ by
    dsimp [shiftedArcFn] at h
    have h' := Fin.mk.inj (add_left_cancel h)
    exact Fin.ext (by omega)⟩
  map_rel_iff' {k₁ k₂} := by
    change (cycleGraph (m + 6)).Adj (shiftedArcFn m i₀ k₁) (shiftedArcFn m i₀ k₂) ↔ _
    rw [cycleGraph_adj_iff_add_one (by omega), pathGraph_adj]
    have step (a b : Fin 4) :
        shiftedArcFn m i₀ b = shiftedArcFn m i₀ a + 1 ↔ a.val + 1 = b.val := by
      dsimp [shiftedArcFn]
      rw [add_assoc, add_right_inj, Fin.ext_iff, Fin.val_add]
      have h1 : (1 : Fin (m + 6)).val = 1 := rfl
      rw [h1]
      change b.val + 2 = (a.val + 2 + 1) % (m + 6) ↔ a.val + 1 = b.val
      refine ⟨fun hmod ↦ ?_, fun hab ↦ ?_⟩
      · by_cases hlt : a.val + 2 + 1 < m + 6
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · rcases (by omega : m = 0 ∧ a.val = 3) with ⟨rfl, ha3⟩
          rw [ha3] at hmod; norm_num at hmod
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [step k₁ k₂, step k₂ k₁]

private lemma shiftedArcPathEmbedding_notMem_pair (m : ℕ) (i₀ : Fin (m + 6)) (k : Fin 4) :
    shiftedArcPathEmbedding m i₀ k ∉ ({i₀, i₀ + 1} : Set (Fin (m + 6))) := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h0 | h1)
  · change i₀ + ⟨k.val + 2, _⟩ = i₀ at h0
    have hzero : (⟨k.val + 2, by omega⟩ : Fin (m + 6)) = 0 :=
      add_left_cancel (h0.trans (add_zero i₀).symm)
    have hval := congrArg Fin.val hzero
    simp only [Fin.val_zero] at hval; omega
  · change i₀ + ⟨k.val + 2, _⟩ = i₀ + 1 at h1
    have hone : (⟨k.val + 2, by omega⟩ : Fin (m + 6)) = 1 := add_left_cancel h1
    have hval := congrArg Fin.val hone
    have h1val : (1 : Fin (m + 6)).val = 1 := rfl
    rw [h1val] at hval; dsimp at hval; omega

/-- Single-antihole clique bound (`\label{thm:big_antihole}`): if `G` is finite and
`(2K₂, P₄ ∨ Kₙ)`-free (`1 ≤ n`) and `f : (cycleGraph r)ᶜ ↪g G` is an induced antihole with
`6 ≤ r`, then `G.cliqueNum ≤ 2 ^ r * n + r / 2`. -/
theorem cliqueNum_le_of_compl_cycleGraph_embedding {V : Type*} {G : SimpleGraph V}
    {n r : ℕ} (hn : 1 ≤ n) (hr : 6 ≤ r) (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (f : (cycleGraph r)ᶜ ↪g G) :
    G.cliqueNum ≤ 2 ^ r * n + r / 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 6 := ⟨r - 6, by omega⟩
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  let KQ : Finset V := K.filter fun u ↦ u ∈ Set.range f
  let KOut : Finset V := K.filter fun u ↦ u ∉ Set.range f
  have hK_split : K.card = KOut.card + KQ.card := by
    have hunion : K = KOut ∪ KQ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, KOut, KQ]
      by_cases hu : u ∈ Set.range f <;> simp [hu]
    have hdisj : Disjoint KOut KQ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
  have hKQ_le : KQ.card ≤ (m + 6) / 2 := by
    let SQ : Finset (Fin (m + 6)) := Finset.univ.filter fun i ↦ f i ∈ K
    have hKQ_sub : KQ ⊆ SQ.image f := fun u hu ↦ by
      obtain ⟨huK, i, rfl⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, huK⟩, rfl⟩
    have hSQ_cl : (cycleGraph (m + 6))ᶜ.IsClique (SQ : Set (Fin (m + 6))) := fun i hi j hj hij ↦
      f.map_adj_iff.mp
        (hK.isClique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (f.injective.ne hij))
    calc KQ.card
        ≤ (SQ.image f).card := Finset.card_le_card hKQ_sub
      _ = SQ.card := Finset.card_image_of_injective SQ f.injective
      _ ≤ (cycleGraph (m + 6))ᶜ.cliqueNum := hSQ_cl.card_le_cliqueNum
      _ = (m + 6) / 2 := cliqueNum_compl_cycleGraph_eq_div_two (by omega)
  let tau : V → Finset (Fin (m + 6)) := fun u ↦ Finset.univ.filter fun i ↦ G.Adj u (f i)
  have hfiber_le : ∀ T : Finset (Fin (m + 6)), (KOut.filter fun u ↦ tau u = T).card ≤ n := by
    intro T
    let FT : Finset V := KOut.filter fun u ↦ tau u = T
    have hFT_cl : G.IsClique (FT : Set V) := fun u hu v hv huv ↦
      hK.isClique (Finset.filter_subset _ K (Finset.filter_subset _ KOut hu))
        (Finset.filter_subset _ K (Finset.filter_subset _ KOut hv)) huv
    have hFT_adj : ∀ {u : V}, u ∈ FT → ∀ i : Fin (m + 6), G.Adj u (f i) ↔ i ∈ T := by
      intro u hu i
      rw [← (Finset.mem_filter.mp hu).2]; simp [tau]
    by_cases hcase1 : ∃ i j : Fin (m + 6), i ∉ T ∧ j ∉ T ∧ (cycleGraph (m + 6))ᶜ.Adj i j
    · obtain ⟨i, j, hiT, hjT, hij⟩ := hcase1
      have hsub : (FT : Set V).Subsingleton := fun u hu v hv ↦ by
        by_contra huv
        exact h2k2 ⟨twoK2GraphEmbedding (hFT_cl hu hv huv) (f.map_adj_iff.mpr hij)
          ((hFT_adj hu i).not.mpr hiT) ((hFT_adj hu j).not.mpr hjT)
          ((hFT_adj hv i).not.mpr hiT) ((hFT_adj hv j).not.mpr hjT)⟩
      exact (Finset.card_le_one.mpr fun u hu v hv ↦ hsub hu hv).trans hn
    · have hcompl_cl : (cycleGraph (m + 6)).IsClique {i : Fin (m + 6) | i ∉ T} :=
        fun i hi j hj hij ↦ by by_contra hnadj; exact hcase1 ⟨i, j, hi, hj, hij, hnadj⟩
      obtain ⟨i₀, hi₀⟩ := exists_subset_pair_add_one_of_isClique_cycleGraph hcompl_cl
      let arc := shiftedArcPathEmbedding m i₀
      let arcCompl : (pathGraph 4)ᶜ ↪g (cycleGraph (m + 6))ᶜ :=
        { toEmbedding := arc.toEmbedding
          map_rel_iff' := fun {a b} ↦ by simp [compl_adj, arc.injective.eq_iff] }
      let p : pathGraph 4 ↪g G := f.comp (arcCompl.comp pathGraphFourComplIso.toEmbedding)
      have hp_mem (k : Fin 4) : arc (pathGraphFourComplIso k) ∈ T := by
        by_contra hk_not
        exact shiftedArcPathEmbedding_notMem_pair m i₀ (pathGraphFourComplIso k) (hi₀ hk_not)
      by_contra! hgt
      obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hgt.le
      have hL_cl : G.IsNClique n L :=
        ⟨fun u hu v hv huv ↦ hFT_cl (hL_sub hu) (hL_sub hv) huv, hL_card⟩
      exact not_isNClique_complete_pathGraph_four hp4k p hL_cl fun k u huL ↦
        ((hFT_adj (hL_sub huL) _).mpr (hp_mem k)).symm
  have hKOut_le : KOut.card ≤ 2 ^ (m + 6) * n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := tau) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ T ∈ (Finset.univ : Finset (Finset (Fin (m + 6)))),
            (KOut.filter fun u ↦ tau u = T).card
        ≤ ∑ _T ∈ (Finset.univ : Finset (Finset (Fin (m + 6)))), n :=
          Finset.sum_le_sum fun T _ ↦ hfiber_le T
      _ = 2 ^ (m + 6) * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            smul_eq_mul]
  rw [hK_split]
  exact add_le_add hKOut_le hKQ_le

/-- **Quantitative Large-Antihole Clique Bound (`\label{thm:big_antihole}`)**: for every positive
integer `n ≥ 1`, every finite `(2K₂, P₄ ∨ Kₙ)`-free simple graph `G` containing an antihole on `6`
or more vertices satisfies `G.cliqueNum ≤ bigAntiholeCliqueBound n`
(`2 ^ (2 * n + 4) * n + n + 2`). -/
theorem cliqueNum_le_bigAntiholeCliqueBound {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : 1 ≤ n) (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (hah : HasAntiholeGe G 6) :
    G.cliqueNum ≤ bigAntiholeCliqueBound n := by
  obtain ⟨r, hr, ⟨f⟩⟩ := hasAntiholeGe_six_iff.mp hah
  have hr_le : r ≤ 2 * n + 4 := le_two_mul_add_four_of_compl_cycleGraph_embedding hp4k f
  have hstep := cliqueNum_le_of_compl_cycleGraph_embedding hn hr h2k2 hp4k f
  rw [bigAntiholeCliqueBound_def]
  have hpow : 2 ^ r * n ≤ 2 ^ (2 * n + 4) * n :=
    Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by omega) hr_le)
  omega

/-- **Large-Antihole Clique Bound (`\label{thm:big_antihole}`)**: for every positive integer
`n ≥ 1`, there exists a constant `g : ℕ` such that every finite `(2K₂, P₄ ∨ Kₙ)`-free simple graph
`G` containing an antihole on `6` or more vertices satisfies `G.cliqueNum ≤ g`. -/
theorem exists_cliqueNum_bound_of_hasAntiholeGe_six (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree twoK2Graph →
      G.IsInducedSubgraphFree (p4JoinClique n) →
      HasAntiholeGe G 6 → G.cliqueNum ≤ g :=
  ⟨bigAntiholeCliqueBound n, fun _ _ _ h2k2 hp4k hah ↦
    cliqueNum_le_bigAntiholeCliqueBound hn h2k2 hp4k hah⟩

end BigAntiholeBound

/-! ### 5. Joint Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- For every `r ≥ 5`, the antihole `(cycleGraph r)ᶜ` is `twoK2Graph`-free (equivalently,
`cycleGraph r` contains no induced `4`-cycle). -/
theorem isInducedSubgraphFree_compl_cycleGraph_twoK2Graph {r : ℕ} (hr : 5 ≤ r) :
    (cycleGraph r)ᶜ.IsInducedSubgraphFree twoK2Graph := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 5 := ⟨r - 5, by omega⟩
  rw [isInducedSubgraphFree_iff, isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl,
    compl_compl]
  refine ⟨fun e ↦ ?_⟩
  have h4_ne : (1 + 1 + 1 + 1 : Fin (m + 5)) ≠ 0 := by
    intro h0
    have h1 : (1 : Fin (m + 5)).val = 1 := rfl
    have h2 : (1 + 1 : Fin (m + 5)).val = 2 := by
      rw [Fin.val_add_eq_ite, h1, ite_eq_right_iff.mpr (by omega)]
    have h3 : (1 + 1 + 1 : Fin (m + 5)).val = 3 := by
      rw [Fin.val_add_eq_ite, h2, h1, ite_eq_right_iff.mpr (by omega)]
    have h4 : (1 + 1 + 1 + 1 : Fin (m + 5)).val = 4 := by
      rw [Fin.val_add_eq_ite, h3, h1, ite_eq_right_iff.mpr (by omega)]
    have hval := congrArg Fin.val h0
    simp only [h4, Fin.val_zero] at hval; omega
  have hadj01 : (cycleGraph ((m + 3) + 2)).Adj (e 0) (e 1) := e.map_adj_iff.mpr (by decide)
  have hadj03 : (cycleGraph ((m + 3) + 2)).Adj (e 0) (e 3) := e.map_adj_iff.mpr (by decide)
  have hadj21 : (cycleGraph ((m + 3) + 2)).Adj (e 2) (e 1) := e.map_adj_iff.mpr (by decide)
  have hadj23 : (cycleGraph ((m + 3) + 2)).Adj (e 2) (e 3) := e.map_adj_iff.mpr (by decide)
  have hne13 : e 1 ≠ e 3 := e.injective.ne (by decide)
  have hne20 : e 2 ≠ e 0 := e.injective.ne (by decide)
  have hmem1 : e 1 ∈ ({e 0 - 1, e 0 + 1} : Set (Fin (m + 5))) :=
    cycleGraph_neighborSet (n := m + 3) (v := e 0) ▸ hadj01
  have hmem3 : e 3 ∈ ({e 0 - 1, e 0 + 1} : Set (Fin (m + 5))) :=
    cycleGraph_neighborSet (n := m + 3) (v := e 0) ▸ hadj03
  have hboth : (cycleGraph ((m + 3) + 2)).Adj (e 0 - 1) (e 2) ∧
      (cycleGraph ((m + 3) + 2)).Adj (e 0 + 1) (e 2) := by
    rcases hmem1 with h1 | h1 <;> rcases hmem3 with h3 | h3
    · exact absurd (h1.trans h3.symm) hne13
    · exact ⟨h1 ▸ hadj21.symm, h3 ▸ hadj23.symm⟩
    · exact ⟨h3 ▸ hadj23.symm, h1 ▸ hadj21.symm⟩
    · exact absurd (h1.trans h3.symm) hne13
  have h2_left : e 2 ∈ ({(e 0 - 1) - 1, (e 0 - 1) + 1} : Set (Fin (m + 5))) :=
    cycleGraph_neighborSet (n := m + 3) (v := e 0 - 1) ▸ hboth.1
  have h2_right : e 2 ∈ ({(e 0 + 1) - 1, (e 0 + 1) + 1} : Set (Fin (m + 5))) :=
    cycleGraph_neighborSet (n := m + 3) (v := e 0 + 1) ▸ hboth.2
  have he2_sub : e 2 = (e 0 - 1) - 1 :=
    h2_left.resolve_right fun h ↦ by simp [sub_add_cancel] at h
  have he2_add : e 2 = (e 0 + 1) + 1 :=
    h2_right.resolve_left fun h ↦ by simp [add_sub_cancel_right] at h
  have hzero : (1 + 1 + 1 + 1 : Fin (m + 5)) = 0 := by
    have hsum : e 0 + (1 + 1 + 1 + 1) = e 0 + 0 := by
      calc e 0 + (1 + 1 + 1 + 1)
          = (((e 0 + 1) + 1) + 1) + 1 := by simp [add_assoc]
        _ = ((e 2) + 1) + 1 := by rw [← he2_add]
        _ = (((e 0 - 1) - 1) + 1) + 1 := by rw [he2_sub]
        _ = e 0 + 0 := by simp [sub_add_cancel]
    exact add_left_cancel hsum
  exact h4_ne hzero

/-- For every `1 ≤ n`, the `6`-vertex antihole `(cycleGraph 6)ᶜ` is `(p4JoinClique n)`-free. -/
theorem isInducedSubgraphFree_compl_cycleGraph_six_p4JoinClique {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph 6)ᶜ.IsInducedSubgraphFree (p4JoinClique n) := by
  refine isInducedSubgraphFree_p4JoinClique_mono hn ?_
  rintro ⟨f⟩
  let g : (pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin 1)) ↪g cycleGraph 6 :=
    ((complLeftEmbeddingEquiv (cycleGraph 6) (p4JoinClique 1)).symm f).comp
      (p4JoinCliqueComplIso 1).symm.toEmbedding
  let S : Finset (Fin 6) := Finset.univ.image g
  have hS_card : S.card = 5 := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  let v : Fin 6 := g (.inr 0)
  have hv_adj_sub : (cycleGraph (4 + 2)).Adj v (v - 1) := by
    change v - 1 ∈ (cycleGraph (4 + 2)).neighborSet v
    rw [cycleGraph_neighborSet]; exact Set.mem_insert _ _
  have hv_adj_add : (cycleGraph (4 + 2)).Adj v (v + 1) := by
    change v + 1 ∈ (cycleGraph (4 + 2)).neighborSet v
    rw [cycleGraph_neighborSet]; exact Set.mem_insert_of_mem _ rfl
  have hnotMem_of_adj {w : Fin 6} (hw : (cycleGraph 6).Adj v w) : w ∉ S := by
    intro hwS
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hwS
    have hx := g.map_adj_iff.mp hw
    rcases x with i | j
    · exact not_adj_sum_inl_inr i 0 hx.symm
    · exact ((pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin 1))).loopless.irrefl (.inr 0)
        (Subsingleton.elim j 0 ▸ hx)
  have hsub : ({v - 1, v + 1} : Finset (Fin 6)) ⊆ Finset.univ \ S := fun w hw ↦ by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ w, ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hnotMem_of_adj hv_adj_sub
    · exact Finset.mem_singleton.mp hw' ▸ hnotMem_of_adj hv_adj_add
  have hne : ∀ x : Fin 6, x - 1 ≠ x + 1 := by decide
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_pair (hne v), Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin, hS_card] at hcard_le
  omega

/-- The `6`-vertex antihole `(cycleGraph 6)ᶜ` contains an antihole on `6` or more vertices. -/
theorem hasAntiholeGe_six_compl_cycleGraph_six : HasAntiholeGe (cycleGraph 6)ᶜ 6 :=
  hasAntiholeGe_of_compl_cycleGraph_embedding (by omega) le_rfl Embedding.refl

/-- **Joint Non-Vacuity Witness for `\label{thm:big_antihole}`**: for every `1 ≤ n`, the `6`-vertex
antihole `(cycleGraph 6)ᶜ` is simultaneously `twoK2Graph`-free, `(p4JoinClique n)`-free, and
satisfies `HasAntiholeGe 6`, with `((cycleGraph 6)ᶜ).cliqueNum = 3`. -/
theorem compl_cycleGraph_six_big_antihole_witness {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph 6)ᶜ.IsInducedSubgraphFree twoK2Graph ∧
      (cycleGraph 6)ᶜ.IsInducedSubgraphFree (p4JoinClique n) ∧
      HasAntiholeGe (cycleGraph 6)ᶜ 6 ∧
      (cycleGraph 6)ᶜ.cliqueNum = 3 :=
  ⟨isInducedSubgraphFree_compl_cycleGraph_twoK2Graph (by omega),
    isInducedSubgraphFree_compl_cycleGraph_six_p4JoinClique hn,
    hasAntiholeGe_six_compl_cycleGraph_six,
    cliqueNum_compl_cycleGraph_eq_div_two (by omega)⟩

/-- **Necessity of `(P₄ ∨ Kₙ)`-freeness in `\label{thm:big_antihole}`**: no constant `g : ℕ` bounds
`G.cliqueNum` across all finite `twoK2Graph`-free graphs with `HasAntiholeGe G 6` when
`(p4JoinClique n)`-freeness is omitted (witnessed by `(cycleGraph (2 * g + 6))ᶜ`). -/
theorem not_exists_cliqueNum_bound_of_hasAntiholeGe_six_without_p4JoinClique :
    ¬ ∃ g : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree twoK2Graph →
      HasAntiholeGe G 6 → G.cliqueNum ≤ g := by
  rintro ⟨g, hg⟩
  let r : ℕ := 2 * g + 6
  have hle := hg (Fin r) (cycleGraph r)ᶜ
    (isInducedSubgraphFree_compl_cycleGraph_twoK2Graph (by omega))
    (hasAntiholeGe_of_compl_cycleGraph_embedding (by omega) (by omega) Embedding.refl)
  rw [cliqueNum_compl_cycleGraph_eq_div_two (by omega)] at hle
  omega

/-- **Necessity of `2K₂`-freeness in `\label{thm:big_antihole}`**: for every `1 ≤ n`, no constant
`g : ℕ` bounds `G.cliqueNum` across all finite `(p4JoinClique n)`-free graphs with
`HasAntiholeGe G 6` when `twoK2Graph`-freeness is omitted (witnessed by
`(cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin (g + 1)))`). -/
theorem not_exists_cliqueNum_bound_of_hasAntiholeGe_six_without_twoK2Graph {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ g : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (p4JoinClique n) →
      HasAntiholeGe G 6 → G.cliqueNum ≤ g := by
  rintro ⟨g, hg⟩
  let G : SimpleGraph (Fin 6 ⊕ Fin (g + 1)) := (cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin (g + 1)))
  have hp4k : G.IsInducedSubgraphFree (p4JoinClique n) := by
    refine isInducedSubgraphFree_p4JoinClique_mono hn ?_
    rintro ⟨e⟩
    rcases h0 : e (.inr 0) with u₀ | w₀
    · have hleft : ∀ i : Fin 4, ∃ u : Fin 6, e (.inl i) = .inl u := fun i ↦ by
        rcases hi : e (.inl i) with u | w
        · exact ⟨u, rfl⟩
        · have hadj : G.Adj (e (.inl i)) (e (.inr 0)) := e.map_adj_iff.mpr trivial
          rw [hi, h0] at hadj
          exact absurd hadj.symm (not_adj_sum_inl_inr u₀ w)
      choose p hp using hleft
      have hp_inj : Function.Injective p := fun i₁ i₂ h ↦ by
        have heq : e (.inl i₁) = e (.inl i₂) := by rw [hp i₁, hp i₂, h]
        exact Sum.inl_injective (e.injective heq)
      let fn : Fin 4 ⊕ Fin 1 → Fin 6 := fun | .inl i => p i | .inr _ => u₀
      let emb : p4JoinClique 1 ↪g (cycleGraph 6)ᶜ :=
        { toEmbedding := ⟨fn, fun x y heq ↦ by
            rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂ <;> dsimp [fn] at heq
            · exact congrArg Sum.inl (hp_inj heq)
            · have heq' : e (.inl i₁) = e (.inr 0) := by rw [hp i₁, h0, heq]
              exact absurd (e.injective heq') Sum.inl_ne_inr
            · have heq' : e (.inr 0) = e (.inl i₂) := by rw [hp i₂, h0, heq]
              exact absurd (e.injective heq') Sum.inr_ne_inl
            · exact congrArg Sum.inr (Subsingleton.elim j₁ j₂)⟩
          map_rel_iff' := fun {x y} ↦ by
            rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
            · change (cycleGraph 6)ᶜ.Adj (p i₁) (p i₂) ↔ (p4JoinClique 1).Adj (.inl i₁) (.inl i₂)
              rw [← sum_adj_inl (G := (cycleGraph 6)ᶜ) (H := (⊤ : SimpleGraph (Fin (g + 1)))),
                ← hp i₁, ← hp i₂]
              exact e.map_adj_iff
            · change (cycleGraph 6)ᶜ.Adj (p i₁) u₀ ↔ (p4JoinClique 1).Adj (.inl i₁) (.inr j₂)
              rw [← sum_adj_inl (G := (cycleGraph 6)ᶜ) (H := (⊤ : SimpleGraph (Fin (g + 1)))),
                ← hp i₁, ← h0, Subsingleton.elim j₂ 0]
              exact e.map_adj_iff
            · change (cycleGraph 6)ᶜ.Adj u₀ (p i₂) ↔ (p4JoinClique 1).Adj (.inr j₁) (.inl i₂)
              rw [← sum_adj_inl (G := (cycleGraph 6)ᶜ) (H := (⊤ : SimpleGraph (Fin (g + 1)))),
                ← hp i₂, ← h0, Subsingleton.elim j₁ 0]
              exact e.map_adj_iff
            · simp [Subsingleton.elim j₁ j₂] }
      exact isInducedSubgraphFree_compl_cycleGraph_six_p4JoinClique le_rfl ⟨emb⟩
    · have hright : ∀ i : Fin 4, ∃ w : Fin (g + 1), e (.inl i) = .inr w := fun i ↦ by
        rcases hi : e (.inl i) with u | w
        · have hadj : G.Adj (e (.inl i)) (e (.inr 0)) := e.map_adj_iff.mpr trivial
          rw [hi, h0] at hadj
          exact absurd hadj (not_adj_sum_inl_inr u w₀)
        · exact ⟨w, rfl⟩
      choose p hp using hright
      let embP4 : pathGraph 4 ↪g (⊤ : SimpleGraph (Fin (g + 1))) :=
        { toEmbedding := ⟨p, fun i₁ i₂ h ↦ by
            have heq : e (.inl i₁) = e (.inl i₂) := by rw [hp i₁, hp i₂, h]
            exact Sum.inl_injective (e.injective heq)⟩
          map_rel_iff' := fun {i₁ i₂} ↦ by
            change (⊤ : SimpleGraph (Fin (g + 1))).Adj (p i₁) (p i₂) ↔ (pathGraph 4).Adj i₁ i₂
            rw [← sum_adj_inr (G := (cycleGraph 6)ᶜ) (H := (⊤ : SimpleGraph (Fin (g + 1)))),
              ← hp i₁, ← hp i₂]
            exact e.map_adj_iff }
      exact isCograph_top.false embP4
  have hah : HasAntiholeGe G 6 :=
    hasAntiholeGe_of_embedding Embedding.sumInl hasAntiholeGe_six_compl_cycleGraph_six
  have hle := hg (Fin 6 ⊕ Fin (g + 1)) G hp4k hah
  rw [cliqueNum_sum, cliqueNum_compl_cycleGraph_eq_div_two (by omega), cliqueNum_top,
    Nat.card_fin] at hle
  omega

end Witnesses

end Papers.arxiv_2303_18003
