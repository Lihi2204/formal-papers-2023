module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
   Algorithms", arXiv:2305.10810, https://arxiv.org/abs/2305.10810, DOI:
   https://doi.org/10.1137/23m1573410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Tactic.Positivity

/-!
# Directed Graph Robustness, Composition, and Ergodic Limits of Stochastic Products

Foundational directed-graph connectivity, robustness, adversarial-locality, and stochastic-matrix
ergodicity theory for Byzantine-resilient distributed optimization on `Digraph V`,
`Matrix.rowStochastic ℝ V`, `Matrix.dobrushinCoeff`, and `Matrix.spanSeminorm`:

1. **Rootedness and composition**: `IsRootedAt`, `IsRooted`, `digraphComp`, `digraphCompRange`,
   `IsJointlyRooted`, `IsRepeatedlyJointlyRooted`, `isRepeatedlyJointlyRooted_of_forall_isRooted`.
2. **`r`-Reachability, `r`-robustness, and `F`-local adversaries**: `inNeighborFinset`,
   `outNeighborFinset`, `IsReachableSet`, `IsRRobust`, `IsFLocal`,
   `le_card_inNeighborFinset_sdiff_singleton_of_isRRobust`, `isRooted_of_isRRobust_sub_inEdges`,
   `isRooted_subtype_of_isRRobust`, `isRooted_regular_of_isRRobust`.
3. **Stochastic matrix digraphs and scrambling**: `stochasticGraph`, `transitionProd`, support and
   entrywise lower bounds, and Dobrushin contraction `dobrushinCoeff_transitionProd_le`.
4. **Ergodic limits and sharpness**: `exists_ergodic_limit_of_repeatedlyJointlyRooted`,
   `exists_ergodic_limit_fin`, and `exists_repeatedlyJointlyRooted_not_ergodic`.

## Main declarations

- `Papers.arxiv_2305_10810.IsRootedAt`,
  `Papers.arxiv_2305_10810.isRootedAt_iff_forall_ne_transGen`,
  `Papers.arxiv_2305_10810.IsRooted`, `Papers.arxiv_2305_10810.digraphComp`,
  `Papers.arxiv_2305_10810.digraphCompRange`, `Papers.arxiv_2305_10810.IsJointlyRooted`,
  `Papers.arxiv_2305_10810.IsRepeatedlyJointlyRooted`,
  `Papers.arxiv_2305_10810.isRepeatedlyJointlyRooted_of_forall_isRooted`
- `Papers.arxiv_2305_10810.inNeighborFinset`, `Papers.arxiv_2305_10810.outNeighborFinset`,
  `Papers.arxiv_2305_10810.IsReachableSet`, `Papers.arxiv_2305_10810.IsRRobust`,
  `Papers.arxiv_2305_10810.IsFLocal`, `Papers.arxiv_2305_10810.IsRRobust.mono`,
  `Papers.arxiv_2305_10810.le_card_inNeighborFinset_sdiff_singleton_of_isRRobust`,
  `Papers.arxiv_2305_10810.isRooted_of_isRRobust_sub_inEdges`,
  `Papers.arxiv_2305_10810.isRooted_subtype_of_isRRobust`,
  `Papers.arxiv_2305_10810.isRooted_regular_of_isRRobust`
- `Papers.arxiv_2305_10810.stochasticGraph`, `Papers.arxiv_2305_10810.transitionProd`,
  `Papers.arxiv_2305_10810.transitionProd_mem_rowStochastic`,
  `Papers.arxiv_2305_10810.transitionProd_add`,
  `Papers.arxiv_2305_10810.transitionProd_succ_left`,
  `Papers.arxiv_2305_10810.transitionProd_mulVec_one`,
  `Papers.arxiv_2305_10810.digraphCompRange_stochasticGraph_adj`,
  `Papers.arxiv_2305_10810.pow_le_transitionProd_of_ne_zero`,
  `Papers.arxiv_2305_10810.dobrushinCoeff_transitionProd_le`
- `Papers.arxiv_2305_10810.exists_ergodic_limit_of_repeatedlyJointlyRooted`,
  `Papers.arxiv_2305_10810.exists_ergodic_limit_fin`,
  `Papers.arxiv_2305_10810.exists_repeatedlyJointlyRooted_not_ergodic`

## Source correspondence

- `contents/sec-background.tex` (lines 34–83):
  - `IsRootedAt`, `IsRooted`, `IsReachableSet`, `IsRRobust`, `digraphComp`, `digraphCompRange`,
    `IsJointlyRooted`, `IsRepeatedlyJointlyRooted`, `stochasticGraph`, `IsFLocal`.
- `contents/appx-tech_lemma.tex`:
  - `isRooted_of_isRRobust_sub_inEdges`, `isRooted_subtype_of_isRRobust`,
    `isRooted_regular_of_isRRobust`.
- `contents/appx-proof_cons.tex` (lines 89–125):
  - `transitionProd`, `exists_ergodic_limit_of_repeatedlyJointlyRooted`,
    `exists_ergodic_limit_fin`.

## Formalization Notes

- In `appx-proof_cons.tex` (lines 120–124) and `sec-main_results.tex`, geometric ergodic
  convergence of
  `transitionProd` relies on a uniform positive lower bound `ω > 0` on diagonal and nonzero entries
  (present in `\label{asm: weight matrices}` for specific algorithms, though omitted from the
  abstract mixing-dynamics hypothesis; required literally for `\label{prop: consensus}` and
  `\label{appx-prop: consensus}`, and for topology-determined constants `(ρ, λ)` independent of
  `(α, f)` in `\label{thm: consensus}`). Without such a lower bound,
  `Papers.arxiv_2305_10810.exists_repeatedlyJointlyRooted_not_ergodic` witnesses a positive
  row-stochastic sequence on `Fin 2` (`ε_k = 1 / (8 * 2^k)`) whose associated graphs are complete
  (hence repeatedly jointly rooted) yet whose transition products fail to equalize rows.
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix

namespace Papers.arxiv_2305_10810

/-! ### 1. Directed graph rootedness and composition -/

section RootednessAndComposition
variable {V : Type*}

/-- A vertex `r` is a root of `G` if every vertex `v` is reachable from `r`. -/
def IsRootedAt (G : Digraph V) (r : V) : Prop := ∀ v : V, ReflTransGen G.Adj r v
/-- Definitional unfolding of `Papers.arxiv_2305_10810.IsRootedAt`. -/
lemma isRootedAt_def (G : Digraph V) (r : V) :
    IsRootedAt G r = ∀ v : V, ReflTransGen G.Adj r v := rfl
/-- Characterization of `Papers.arxiv_2305_10810.IsRootedAt`. -/
@[simp, grind =] theorem isRootedAt_iff {G : Digraph V} {r : V} :
    IsRootedAt G r ↔ ∀ v : V, ReflTransGen G.Adj r v := .rfl

/-- `G` is rooted at `r` iff every vertex `v ≠ r` is reachable from `r` in at least one step. -/
theorem isRootedAt_iff_forall_ne_transGen {G : Digraph V} {r : V} :
    IsRootedAt G r ↔ ∀ v : V, v ≠ r → TransGen G.Adj r v := by
  refine ⟨fun h v hne ↦ ?_, fun h v ↦ ?_⟩
  · rcases reflTransGen_iff_eq_or_transGen.mp (h v) with rfl | htg
    · exact absurd rfl hne
    · exact htg
  · by_cases hv : v = r
    · subst hv; exact .refl
    · exact (h v hv).to_reflTransGen

/-- Rootedness at `r` is monotone under spanning subdigraph inclusion. -/
theorem IsRootedAt.mono {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {r : V} (h : IsRootedAt G₁ r) :
    IsRootedAt G₂ r := fun v ↦ ReflTransGen.mono hle _ _ (h v)

/-- A directed graph `G` is rooted if it is rooted at some vertex `r : V`. -/
def IsRooted (G : Digraph V) : Prop := ∃ r : V, IsRootedAt G r
/-- Definitional unfolding of `Papers.arxiv_2305_10810.IsRooted`. -/
lemma isRooted_def (G : Digraph V) : IsRooted G = ∃ r : V, IsRootedAt G r := rfl
/-- Characterization of `Papers.arxiv_2305_10810.IsRooted`. -/
@[simp, grind =] theorem isRooted_iff {G : Digraph V} :
    IsRooted G ↔ ∃ r : V, IsRootedAt G r := .rfl

/-- Rootedness is monotone under spanning subdigraph inclusion. -/
theorem IsRooted.mono {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) (h : IsRooted G₁) : IsRooted G₂ :=
  let ⟨r, hr⟩ := h; ⟨r, hr.mono hle⟩

/-- Composition `G₂ ∘ G₁`: `(u, v)` is an arc iff `∃ w, G₁.Adj u w ∧ G₂.Adj w v`. -/
def digraphComp (G₂ G₁ : Digraph V) : Digraph V where
  Adj u v := ∃ w : V, G₁.Adj u w ∧ G₂.Adj w v
/-- Definitional unfolding of `Papers.arxiv_2305_10810.digraphComp`. -/
lemma digraphComp_def (G₂ G₁ : Digraph V) :
    digraphComp G₂ G₁ = ⟨fun u v ↦ ∃ w : V, G₁.Adj u w ∧ G₂.Adj w v⟩ := rfl
/-- Adjacency characterization for `Papers.arxiv_2305_10810.digraphComp`. -/
@[simp, grind =] theorem digraphComp_adj {G₂ G₁ : Digraph V} {u v : V} :
    (digraphComp G₂ G₁).Adj u v ↔ ∃ w : V, G₁.Adj u w ∧ G₂.Adj w v := .rfl

/-- Graph composition is monotone in both arguments. -/
theorem digraphComp_mono {G₂ G₂' G₁ G₁' : Digraph V} (h₂ : G₂ ≤ G₂') (h₁ : G₁ ≤ G₁') :
    digraphComp G₂ G₁ ≤ digraphComp G₂' G₁' :=
  fun _ _ ⟨w, hw₁, hw₂⟩ ↦ ⟨w, h₁ hw₁, h₂ hw₂⟩

/-- Iterated composition `G (s + m) ∘ ⋯ ∘ G s` starting at `s`. -/
def digraphCompRange (G : ℕ → Digraph V) (s : ℕ) : ℕ → Digraph V
  | 0 => G s
  | m + 1 => digraphComp (G (s + m + 1)) (digraphCompRange G s m)
/-- Definitional unfolding of `Papers.arxiv_2305_10810.digraphCompRange`. -/
lemma digraphCompRange_def (G : ℕ → Digraph V) (s m : ℕ) :
    digraphCompRange G s m = match m with
      | 0 => G s
      | k + 1 => digraphComp (G (s + k + 1)) (digraphCompRange G s k) := by cases m <;> rfl
/-- Base step `m = 0` of `Papers.arxiv_2305_10810.digraphCompRange`. -/
@[simp, grind =] theorem digraphCompRange_zero (G : ℕ → Digraph V) (s : ℕ) :
    digraphCompRange G s 0 = G s := rfl
/-- Inductive step `m + 1` of `Papers.arxiv_2305_10810.digraphCompRange`. -/
@[simp, grind =] theorem digraphCompRange_succ (G : ℕ → Digraph V) (s m : ℕ) :
    digraphCompRange G s (m + 1) = digraphComp (G (s + m + 1)) (digraphCompRange G s m) := rfl

/-- The finite sequence `G s, …, G (s + m)` is jointly rooted if `digraphCompRange G s m` is
rooted. -/
def IsJointlyRooted (G : ℕ → Digraph V) (s m : ℕ) : Prop := IsRooted (digraphCompRange G s m)
/-- Definitional unfolding of `Papers.arxiv_2305_10810.IsJointlyRooted`. -/
lemma isJointlyRooted_def (G : ℕ → Digraph V) (s m : ℕ) :
    IsJointlyRooted G s m = IsRooted (digraphCompRange G s m) := rfl
/-- Characterization of `Papers.arxiv_2305_10810.IsJointlyRooted`. -/
@[simp, grind =] theorem isJointlyRooted_iff {G : ℕ → Digraph V} {s m : ℕ} :
    IsJointlyRooted G s m ↔ IsRooted (digraphCompRange G s m) := .rfl

/-- An infinite sequence `G` is repeatedly jointly rooted if some `q > 0` makes every block
`[q * k, q * k + q - 1]` jointly rooted. -/
def IsRepeatedlyJointlyRooted (G : ℕ → Digraph V) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ, IsJointlyRooted G (q * k) (q - 1)
/-- Definitional unfolding of `Papers.arxiv_2305_10810.IsRepeatedlyJointlyRooted`. -/
lemma isRepeatedlyJointlyRooted_def (G : ℕ → Digraph V) :
    IsRepeatedlyJointlyRooted G =
      ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ, IsJointlyRooted G (q * k) (q - 1) := rfl
/-- Characterization of `Papers.arxiv_2305_10810.IsRepeatedlyJointlyRooted`. -/
@[simp, grind =] theorem isRepeatedlyJointlyRooted_iff {G : ℕ → Digraph V} :
    IsRepeatedlyJointlyRooted G ↔
      ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ, IsJointlyRooted G (q * k) (q - 1) := .rfl

/-- If every `G k` is rooted, then `G` is repeatedly jointly rooted (`q = 1`). -/
theorem isRepeatedlyJointlyRooted_of_forall_isRooted {G : ℕ → Digraph V}
    (h : ∀ k : ℕ, IsRooted (G k)) : IsRepeatedlyJointlyRooted G :=
  ⟨1, Nat.one_pos, fun k ↦ by simpa [one_mul] using h k⟩
end RootednessAndComposition

/-! ### 2. `r`-Reachability, `r`-robustness, `F`-local model, and subgraph rootedness -/

section RobustnessAndSubgraphs
variable {V : Type*} [Fintype V]

/-- Finite set of in-neighbors `{j : V | G.Adj j i}` of `i` in `G`. -/
noncomputable def inNeighborFinset (G : Digraph V) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ G.Adj j i) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `Papers.arxiv_2305_10810.inNeighborFinset`. -/
lemma inNeighborFinset_def (G : Digraph V) (i : V) : inNeighborFinset G i =
    @Finset.filter V (fun j ↦ G.Adj j i) (Classical.decPred _) Finset.univ := rfl
/-- Membership characterization for `Papers.arxiv_2305_10810.inNeighborFinset`. -/
@[simp, grind =] theorem mem_inNeighborFinset {G : Digraph V} {i j : V} :
    j ∈ inNeighborFinset G i ↔ G.Adj j i := by simp [inNeighborFinset_def]

/-- Finite set of out-neighbors `{j : V | G.Adj i j}` of `i` in `G`. -/
noncomputable def outNeighborFinset (G : Digraph V) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ G.Adj i j) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `Papers.arxiv_2305_10810.outNeighborFinset`. -/
lemma outNeighborFinset_def (G : Digraph V) (i : V) : outNeighborFinset G i =
    @Finset.filter V (fun j ↦ G.Adj i j) (Classical.decPred _) Finset.univ := rfl
/-- Membership characterization for `Papers.arxiv_2305_10810.outNeighborFinset`. -/
@[simp, grind =] theorem mem_outNeighborFinset {G : Digraph V} {i j : V} :
    j ∈ outNeighborFinset G i ↔ G.Adj i j := by simp [outNeighborFinset_def]

variable [DecidableEq V]

/-- A subset `S` is `r`-reachable in `G` if some `i ∈ S` has `≥ r` in-neighbors outside `S`. -/
def IsReachableSet (G : Digraph V) (r : ℕ) (S : Finset V) : Prop :=
  ∃ i ∈ S, r ≤ (inNeighborFinset G i \ S).card
/-- Definitional unfolding of `Papers.arxiv_2305_10810.IsReachableSet`. -/
lemma isReachableSet_def (G : Digraph V) (r : ℕ) (S : Finset V) :
    IsReachableSet G r S = ∃ i ∈ S, r ≤ (inNeighborFinset G i \ S).card := rfl
/-- Characterization of `Papers.arxiv_2305_10810.IsReachableSet`. -/
@[simp, grind =] theorem isReachableSet_iff {G : Digraph V} {r : ℕ} {S : Finset V} :
    IsReachableSet G r S ↔ ∃ i ∈ S, r ≤ (inNeighborFinset G i \ S).card := .rfl

/-- `G` is `r`-robust if among any two disjoint nonempty subsets, at least one is `r`-reachable.
-/
def IsRRobust (G : Digraph V) (r : ℕ) : Prop :=
  ∀ S₁ S₂ : Finset V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
    IsReachableSet G r S₁ ∨ IsReachableSet G r S₂
/-- Definitional unfolding of `Papers.arxiv_2305_10810.IsRRobust`. -/
lemma isRRobust_def (G : Digraph V) (r : ℕ) : IsRRobust G r =
    ∀ S₁ S₂ : Finset V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
      IsReachableSet G r S₁ ∨ IsReachableSet G r S₂ := rfl
/-- Characterization of `Papers.arxiv_2305_10810.IsRRobust`. -/
@[simp, grind =] theorem isRRobust_iff {G : Digraph V} {r : ℕ} : IsRRobust G r ↔
    ∀ S₁ S₂ : Finset V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
      IsReachableSet G r S₁ ∨ IsReachableSet G r S₂ := .rfl

/-- `r`-Robustness is downward monotone in `r`. -/
theorem IsRRobust.mono {G : Digraph V} {r r' : ℕ} (h : IsRRobust G r) (hr : r' ≤ r) :
    IsRRobust G r' := fun S₁ S₂ hS₁ hS₂ hdisj ↦ by
  rcases h S₁ S₂ hS₁ hS₂ hdisj with ⟨i, hi, hc⟩ | ⟨i, hi, hc⟩
  · exact .inl ⟨i, hi, hr.trans hc⟩
  · exact .inr ⟨i, hi, hr.trans hc⟩

/-- `byz` is `F`-local in `G` if every `i ∉ byz` has at most `F` in-neighbors in `byz`. -/
def IsFLocal (G : Digraph V) (F : ℕ) (byz : Finset V) : Prop :=
  ∀ i : V, i ∉ byz → (inNeighborFinset G i ∩ byz).card ≤ F
/-- Definitional unfolding of `Papers.arxiv_2305_10810.IsFLocal`. -/
lemma isFLocal_def (G : Digraph V) (F : ℕ) (byz : Finset V) :
    IsFLocal G F byz = ∀ i : V, i ∉ byz → (inNeighborFinset G i ∩ byz).card ≤ F := rfl
/-- Characterization of `Papers.arxiv_2305_10810.IsFLocal`. -/
@[simp, grind =] theorem isFLocal_iff {G : Digraph V} {F : ℕ} {byz : Finset V} :
    IsFLocal G F byz ↔ ∀ i : V, i ∉ byz → (inNeighborFinset G i ∩ byz).card ≤ F := .rfl

/-- `F`-Locality is upward monotone in `F`. -/
theorem IsFLocal.mono {G : Digraph V} {F F' : ℕ} {byz : Finset V}
    (h : IsFLocal G F byz) (hF : F ≤ F') : IsFLocal G F' byz := fun i hi ↦ (h i hi).trans hF

/-- In an `r`-robust graph (`2 ≤ r`, `2 ≤ |V|`), every vertex has `≥ r` other in-neighbors. -/
theorem le_card_inNeighborFinset_sdiff_singleton_of_isRRobust {G : Digraph V} {r : ℕ}
    (hr : 2 ≤ r) (hcard : 2 ≤ Fintype.card V) (hG : IsRRobust G r) (v : V) :
    r ≤ (inNeighborFinset G v \ {v}).card := by
  let S₂ : Finset V := Finset.univ \ {v}
  have hS₂ : S₂.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton]; omega
  rcases hG {v} S₂ (Finset.singleton_nonempty v) hS₂ disjoint_sdiff_self_right with
      ⟨i, hi, hle⟩ | ⟨i, _, hle⟩
  · rwa [Finset.mem_singleton.mp hi] at hle
  · have hsub : inNeighborFinset G i \ S₂ ⊆ {v} := fun u hu ↦ by
      by_contra huv
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huv⟩)
    have hle1 : (inNeighborFinset G i \ S₂).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v)
    omega

private lemma exists_disjoint_inClosed_of_not_isRooted {W : Type*} [Finite W] [Nonempty W]
    {G : Digraph W} (h : ¬ IsRooted G) :
    ∃ S₁ S₂ : Finset W, S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧
      (∀ ⦃u v : W⦄, v ∈ S₁ → G.Adj u v → u ∈ S₁) ∧
      (∀ ⦃u v : W⦄, v ∈ S₂ → G.Adj u v → u ∈ S₂) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let outReach : W → Finset W := fun r ↦ Finset.univ.filter (fun w ↦ ReflTransGen G.Adj r w)
  let inReach : W → Finset W := fun v ↦ Finset.univ.filter (fun u ↦ ReflTransGen G.Adj u v)
  obtain ⟨r, _, hr_max⟩ :=
    Finset.exists_max_image Finset.univ (fun x ↦ (outReach x).card) Finset.univ_nonempty
  have hnot_at : ¬ IsRootedAt G r := fun hat ↦ h ⟨r, hat⟩
  simp only [isRootedAt_iff, not_forall] at hnot_at
  obtain ⟨v, hv⟩ := hnot_at
  refine ⟨inReach r, inReach v,
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, .refl⟩⟩,
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl⟩⟩,
    Finset.disjoint_left.mpr fun w hwr hwv ↦ ?_,
    fun u x hx hux ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, .head hux (Finset.mem_filter.mp hx).2⟩,
    fun u x hx hux ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, .head hux (Finset.mem_filter.mp hx).2⟩⟩
  have hwr' : ReflTransGen G.Adj w r := (Finset.mem_filter.mp hwr).2
  have hwv' : ReflTransGen G.Adj w v := (Finset.mem_filter.mp hwv).2
  have hsub : outReach r ⊂ outReach w := Finset.ssubset_iff_of_subset
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, hwr'.trans (Finset.mem_filter.mp hx).2⟩) |>.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwv'⟩, fun hrv ↦ hv (Finset.mem_filter.mp hrv).2⟩
  have hlt := Finset.card_lt_card hsub; have hle := hr_max w (Finset.mem_univ w); omega

/-- Subtype version of edge-deletion rootedness: if `G` is `r`-robust (`1 ≤ r`), `reg` is a
nonempty subset of vertices, and for every `i : {v // v ∈ reg}` at most `r - 1` `G`-in-neighbors
of `i.1` are absent from `G'`'s in-neighbors of `i`, then `G'` is rooted (even if `G'` adds extra
edges such as self-loops). -/
theorem isRooted_subtype_of_isRRobust {G : Digraph V} {r : ℕ} (hr : 1 ≤ r) (hG : IsRRobust G r)
    {reg : Finset V} (hreg : reg.Nonempty) (G' : Digraph {v // v ∈ reg})
    (hsub : ∀ i : {v // v ∈ reg},
      (inNeighborFinset G i.1 \
        (inNeighborFinset G' i).map (Function.Embedding.subtype _)).card ≤ r - 1) :
    IsRooted G' := by
  by_contra hnot
  have : Nonempty {v // v ∈ reg} := ⟨⟨hreg.choose, hreg.choose_spec⟩⟩
  obtain ⟨S₁', S₂', hS₁', hS₂', hdisj', hc₁, hc₂⟩ := exists_disjoint_inClosed_of_not_isRooted hnot
  let emb : {v // v ∈ reg} ↪ V := Function.Embedding.subtype _
  have hcheck : ∀ S' : Finset {v // v ∈ reg},
      (∀ ⦃u v⦄, v ∈ S' → G'.Adj u v → u ∈ S') → ¬ IsReachableSet G r (S'.map emb) := by
    intro S' hclosed ⟨x, hx, hcard⟩
    obtain ⟨i, hiS', rfl⟩ := Finset.mem_map.mp hx
    have hsub_sdiff : inNeighborFinset G i.1 \ S'.map emb ⊆
        inNeighborFinset G i.1 \ (inNeighborFinset G' i).map emb := fun u hu ↦ by
      rcases Finset.mem_sdiff.mp hu with ⟨huG, huS⟩
      refine Finset.mem_sdiff.mpr ⟨huG, fun huG' ↦ huS ?_⟩
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp huG'
      exact Finset.mem_map.mpr ⟨j, hclosed hiS' (mem_inNeighborFinset.mp hj), hji⟩
    have hle := (hcard.trans (Finset.card_le_card hsub_sdiff)).trans (hsub i); omega
  have hdisj : Disjoint (S₁'.map emb) (S₂'.map emb) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp h₂
    exact Finset.disjoint_left.mp hdisj' ha (Subtype.val_injective hab ▸ hb)
  rcases hG (S₁'.map emb) (S₂'.map emb) (Finset.map_nonempty.mpr hS₁')
      (Finset.map_nonempty.mpr hS₂') hdisj with hr₁ | hr₂
  · exact hcheck S₁' hc₁ hr₁
  · exact hcheck S₂' hc₂ hr₂

/-- If `G` is `r`-robust (`1 ≤ r`) on a nonempty finite vertex set `V` and `G' ≤ G` omits at most
`r - 1` incoming edges at every vertex, then `G'` is rooted. -/
theorem isRooted_of_isRRobust_sub_inEdges [Nonempty V] {G G' : Digraph V} {r : ℕ}
    (hr : 1 ≤ r) (hG : IsRRobust G r) (hle : G' ≤ G)
    (hsub : ∀ i : V, (inNeighborFinset G i \ inNeighborFinset G' i).card ≤ r - 1) :
    IsRooted G' := by
  by_contra hnot
  obtain ⟨S₁, S₂, hS₁, hS₂, hdisj, hc₁, hc₂⟩ := exists_disjoint_inClosed_of_not_isRooted hnot
  have hcheck : ∀ S : Finset V, (∀ ⦃u v⦄, v ∈ S → G'.Adj u v → u ∈ S) →
      ¬ IsReachableSet G r S := by
    intro S hclosed ⟨i, hiS, hcard⟩
    have hsub_in : inNeighborFinset G' i ⊆ inNeighborFinset G i :=
      fun j hj ↦ mem_inNeighborFinset.mpr (hle (mem_inNeighborFinset.mp hj))
    have hsub_inter : inNeighborFinset G' i ⊆ inNeighborFinset G i ∩ S :=
      fun j hj ↦ Finset.mem_inter.mpr ⟨hsub_in hj, hclosed hiS (mem_inNeighborFinset.mp hj)⟩
    have hsplit1 := Finset.card_sdiff_add_card_inter (inNeighborFinset G i) S
    have hsplit2 := Finset.card_sdiff_add_card_eq_card hsub_in
    have hle_inter := Finset.card_le_card hsub_inter; have hbi := hsub i; omega
  rcases hG S₁ S₂ hS₁ hS₂ hdisj with hr₁ | hr₂
  · exact hcheck S₁ hc₁ hr₁
  · exact hcheck S₂ hc₂ hr₂

/-- Regular-node version of subgraph rootedness: if `G` is `r`-robust (`1 ≤ r`), `byz` is the set
of Byzantine vertices with nonempty regular complement `Finset.univ \ byz`, and `G'` is a digraph
on `{v // v ∈ Finset.univ \ byz}` missing at most `r - 1` of each node's `G`-in-neighbors, then
`G'` is rooted. -/
theorem isRooted_regular_of_isRRobust {G : Digraph V} {r : ℕ}
    (hr : 1 ≤ r) (hG : IsRRobust G r) (byz : Finset V)
    (hreg : (Finset.univ \ byz).Nonempty) (G' : Digraph {v // v ∈ Finset.univ \ byz})
    (hsub : ∀ i : {v // v ∈ Finset.univ \ byz},
      (inNeighborFinset G i.1 \
        (inNeighborFinset G' i).map (Function.Embedding.subtype _)).card ≤ r - 1) :
    IsRooted G' := isRooted_subtype_of_isRRobust hr hG hreg G' hsub

end RobustnessAndSubgraphs

/-! ### 3. Stochastic matrix graphs, transition products, and scrambling -/

section StochasticGraphsAndProducts

private lemma exists_adj_notMem_mem_of_reflTransGen {W : Type*} {G : Digraph W} {S : Finset W}
    {r v : W} (h : ReflTransGen G.Adj r v) (hr : r ∉ S) (hv : v ∈ S) :
    ∃ u ∉ S, ∃ z ∈ S, G.Adj u z := by
  induction h with
  | refl => exact absurd hv hr
  | @tail x y _ hxy ih => by_cases hx : x ∈ S <;> [exact ih hx; exact ⟨x, hx, y, hv, hxy⟩]

private noncomputable def backReachSet {V : Type*} [Fintype V] (H : ℕ → Digraph V)
    (endIdx : ℕ) (v₀ : V) : ℕ → Finset V
  | 0 => {v₀}
  | t + 1 => @Finset.filter V
      (fun u ↦ ∃ z ∈ backReachSet H endIdx v₀ t, (H (endIdx - (t + 1))).Adj u z)
      (Classical.decPred _) Finset.univ

private lemma mem_backReachSet_succ {V : Type*} [Fintype V] {H : ℕ → Digraph V}
    {endIdx : ℕ} {v₀ : V} {t : ℕ} {u : V} :
    u ∈ backReachSet H endIdx v₀ (t + 1) ↔
      ∃ z ∈ backReachSet H endIdx v₀ t, (H (endIdx - (t + 1))).Adj u z := by simp [backReachSet]

private lemma backReachSet_subset_succ {V : Type*} [Fintype V] (H : ℕ → Digraph V)
    (hloop : ∀ m v, (H m).Adj v v) (endIdx : ℕ) (v₀ : V) (t : ℕ) :
    backReachSet H endIdx v₀ t ⊆ backReachSet H endIdx v₀ (t + 1) :=
  fun u hu ↦ mem_backReachSet_succ.mpr ⟨u, hu, hloop _ u⟩

private lemma backReachSet_mono {V : Type*} [Fintype V] (H : ℕ → Digraph V)
    (hloop : ∀ m v, (H m).Adj v v) (endIdx : ℕ) (v₀ : V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    backReachSet H endIdx v₀ t₁ ⊆ backReachSet H endIdx v₀ t₂ := by
  induction ht with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (backReachSet_subset_succ H hloop endIdx v₀ _)

variable {V : Type*}

/-- The communication digraph `stochasticGraph S` associated to a matrix `S : Matrix V V ℝ`,
with an arc `i → j` iff `S j i ≠ 0`. -/
def stochasticGraph (S : Matrix V V ℝ) : Digraph V where Adj i j := S j i ≠ 0
/-- Definitional unfolding of `Papers.arxiv_2305_10810.stochasticGraph`. -/
lemma stochasticGraph_def (S : Matrix V V ℝ) :
    stochasticGraph S = ⟨fun i j ↦ S j i ≠ 0⟩ := rfl
/-- Adjacency characterization for `Papers.arxiv_2305_10810.stochasticGraph`. -/
@[simp, grind =] theorem stochasticGraph_adj {S : Matrix V V ℝ} {i j : V} :
    (stochasticGraph S).Adj i j ↔ S j i ≠ 0 := .rfl

/-- The `δ`-threshold digraph `thresholdGraph δ S`, with an arc `i → j` iff `δ ≤ S j i`. -/
def thresholdGraph (δ : ℝ) (S : Matrix V V ℝ) : Digraph V where Adj i j := δ ≤ S j i
/-- Definitional unfolding of `Papers.arxiv_2305_10810.thresholdGraph`. -/
lemma thresholdGraph_def (δ : ℝ) (S : Matrix V V ℝ) :
    thresholdGraph δ S = ⟨fun i j ↦ δ ≤ S j i⟩ := rfl
/-- Adjacency characterization for `Papers.arxiv_2305_10810.thresholdGraph`. -/
@[simp, grind =] theorem thresholdGraph_adj {δ : ℝ} {S : Matrix V V ℝ} {i j : V} :
    (thresholdGraph δ S).Adj i j ↔ δ ≤ S j i := .rfl
/-- For `0 < δ`, `thresholdGraph δ S` is a spanning subdigraph of `stochasticGraph S`. -/
theorem thresholdGraph_le_stochasticGraph {δ : ℝ} (hδ : 0 < δ) (S : Matrix V V ℝ) :
    thresholdGraph δ S ≤ stochasticGraph S :=
  fun _ _ h ↦ ne_of_gt (hδ.trans_le h)

variable [Fintype V] [DecidableEq V]

/-- State transition matrix product `W (s + n - 1) * ⋯ * W s` over `n` steps starting at `s`. -/
def transitionProd (W : ℕ → Matrix V V ℝ) (s : ℕ) : ℕ → Matrix V V ℝ
  | 0 => 1
  | n + 1 => W (s + n) * transitionProd W s n
/-- Definitional unfolding of `Papers.arxiv_2305_10810.transitionProd`. -/
lemma transitionProd_def (W : ℕ → Matrix V V ℝ) (s n : ℕ) :
    transitionProd W s n = match n with
      | 0 => 1
      | k + 1 => W (s + k) * transitionProd W s k := by
  cases n <;> rfl
/-- Base step `n = 0` of `Papers.arxiv_2305_10810.transitionProd`. -/
@[simp, grind =] theorem transitionProd_zero (W : ℕ → Matrix V V ℝ) (s : ℕ) :
    transitionProd W s 0 = 1 := rfl
/-- Inductive step `n + 1` of `Papers.arxiv_2305_10810.transitionProd`. -/
@[simp, grind =] theorem transitionProd_succ (W : ℕ → Matrix V V ℝ) (s n : ℕ) :
    transitionProd W s (n + 1) = W (s + n) * transitionProd W s n := rfl
/-- Single-step transition product equals `W s`. -/
theorem transitionProd_one (W : ℕ → Matrix V V ℝ) (s : ℕ) : transitionProd W s 1 = W s := by simp

/-- Every transition product of row-stochastic matrices is row-stochastic. -/
theorem transitionProd_mem_rowStochastic {W : ℕ → Matrix V V ℝ}
    (hW : ∀ k : ℕ, W k ∈ Matrix.rowStochastic ℝ V) (s n : ℕ) :
    transitionProd W s n ∈ Matrix.rowStochastic ℝ V := by
  induction n with
  | zero => exact Submonoid.one_mem _
  | succ n ih => exact Submonoid.mul_mem _ (hW (s + n)) ih

/-- Splitting law `transitionProd W s (m + n) = transitionProd W (s + m) n * transitionProd W s m`.
-/
theorem transitionProd_add (W : ℕ → Matrix V V ℝ) (s m n : ℕ) :
    transitionProd W s (m + n) = transitionProd W (s + m) n * transitionProd W s m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, transitionProd_succ, ih, transitionProd_succ, Matrix.mul_assoc, add_assoc]

/-- Left peeling law `transitionProd W s (n + 1) = transitionProd W (s + 1) n * W s`. -/
theorem transitionProd_succ_left (W : ℕ → Matrix V V ℝ) (s n : ℕ) :
    transitionProd W s (n + 1) = transitionProd W (s + 1) n * W s := by
  rw [add_comm n 1, transitionProd_add, transitionProd_one]

/-- Every transition product of row-stochastic matrices fixes the all-ones vector. -/
theorem transitionProd_mulVec_one {W : ℕ → Matrix V V ℝ}
    (hW : ∀ k : ℕ, W k ∈ Matrix.rowStochastic ℝ V) (s n : ℕ) : transitionProd W s n *ᵥ 1 = 1 :=
  Matrix.one_vecMul_of_mem_rowStochastic (transitionProd_mem_rowStochastic hW s n)

private lemma sum_ne_zero_iff_exists_ne_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) : (∑ x ∈ s, f x) ≠ 0 ↔ ∃ x ∈ s, f x ≠ 0 := by
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg hf]; push Not; rfl

/-- Adjacency in `digraphCompRange (fun k ↦ stochasticGraph (W k)) s m` agrees with nonzero entries
of `transitionProd W s (m + 1)`. -/
theorem digraphCompRange_stochasticGraph_adj {W : ℕ → Matrix V V ℝ}
    (hW : ∀ k : ℕ, W k ∈ Matrix.rowStochastic ℝ V) (s m : ℕ) (u v : V) :
    (digraphCompRange (fun k ↦ stochasticGraph (W k)) s m).Adj u v ↔
      transitionProd W s (m + 1) v u ≠ 0 := by
  induction m generalizing u v with
  | zero => simp
  | succ m ih =>
    rw [digraphCompRange_succ, digraphComp_adj, transitionProd_succ, Matrix.mul_apply]
    have hnn : ∀ w ∈ Finset.univ, 0 ≤ W (s + (m + 1)) v w * transitionProd W s (m + 1) w u :=
      fun w _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (hW _))
        (Matrix.nonneg_of_mem_rowStochastic (transitionProd_mem_rowStochastic hW s (m + 1)))
    rw [sum_ne_zero_iff_exists_ne_zero _ hnn]
    constructor
    · rintro ⟨w, hwu, hwv⟩
      exact ⟨w, Finset.mem_univ w, mul_ne_zero (stochasticGraph_adj.mp hwv) ((ih u w).mp hwu)⟩
    · rintro ⟨w, _, hmul⟩
      rcases mul_ne_zero_iff.mp hmul with ⟨hwv, hwu⟩
      exact ⟨w, (ih u w).mpr hwu, stochasticGraph_adj.mpr hwv⟩

/-- Every nonzero entry of `transitionProd W s n` is at least `ω ^ n` when nonzero entries of `W`
are at least `ω ≥ 0`. -/
theorem pow_le_transitionProd_of_ne_zero {W : ℕ → Matrix V V ℝ} {ω : ℝ} (hω : 0 ≤ ω)
    (hW : ∀ k : ℕ, W k ∈ Matrix.rowStochastic ℝ V)
    (hW_lb : ∀ k i j, W k i j = 0 ∨ ω ≤ W k i j)
    {s n : ℕ} {v u : V} (hne : transitionProd W s n v u ≠ 0) :
    ω ^ n ≤ transitionProd W s n v u := by
  induction n generalizing v u with
  | zero =>
    rw [transitionProd_zero, pow_zero]; rw [transitionProd_zero] at hne
    by_cases hvu : v = u
    · subst hvu; simp
    · simp [hvu] at hne
  | succ n ih =>
    rw [transitionProd_succ, Matrix.mul_apply] at hne ⊢
    have hnn : ∀ w ∈ Finset.univ, 0 ≤ W (s + n) v w * transitionProd W s n w u := fun w _ ↦
      mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (hW _))
        (Matrix.nonneg_of_mem_rowStochastic (transitionProd_mem_rowStochastic hW s n))
    obtain ⟨w, hw_mem, hmul⟩ := (sum_ne_zero_iff_exists_ne_zero _ hnn).mp hne
    rcases mul_ne_zero_iff.mp hmul with ⟨hwv, hwu⟩
    calc ω ^ (n + 1) = ω * ω ^ n := pow_succ' ω n
      _ ≤ W (s + n) v w * transitionProd W s n w u :=
        mul_le_mul ((hW_lb (s + n) v w).resolve_left hwv) (ih hwu) (pow_nonneg hω n)
          (Matrix.nonneg_of_mem_rowStochastic (hW _))
      _ ≤ ∑ x : V, W (s + n) v x * transitionProd W s n x u := Finset.single_le_sum hnn hw_mem

/-- Diagonal lower bound for transition products when all diagonal entries are at least `ω`. -/
theorem pow_le_transitionProd_diag {W : ℕ → Matrix V V ℝ} {ω : ℝ} (hω : 0 ≤ ω)
    (hW : ∀ k : ℕ, W k ∈ Matrix.rowStochastic ℝ V) (hdiag : ∀ k i, ω ≤ W k i i)
    (s n : ℕ) (i : V) : ω ^ n ≤ transitionProd W s n i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [transitionProd_succ, Matrix.mul_apply, pow_succ']
    have hnn : ∀ w ∈ Finset.univ, 0 ≤ W (s + n) i w * transitionProd W s n w i := fun w _ ↦
      mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (hW _))
        (Matrix.nonneg_of_mem_rowStochastic (transitionProd_mem_rowStochastic hW s n))
    exact (mul_le_mul (hdiag (s + n) i) ih (pow_nonneg hω n)
      (Matrix.nonneg_of_mem_rowStochastic (hW _))).trans
      (Finset.single_le_sum hnn (Finset.mem_univ i))

private lemma pow_le_transitionProd_of_mem_backReachSet
    {H : ℕ → Digraph V} {W_blk : ℕ → Matrix V V ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ m, W_blk m ∈ Matrix.rowStochastic ℝ V)
    (h_edge : ∀ m u v, (H m).Adj u v → ε ≤ W_blk m v u) (s N : ℕ) (i : V) :
    ∀ t ≤ N, ∀ u ∈ backReachSet H (s + N) i t,
      ε ^ t ≤ transitionProd W_blk (s + (N - t)) t i u := by
  intro t; induction t with
  | zero => intro _ u hu; rw [backReachSet, Finset.mem_singleton] at hu; subst hu; simp
  | succ t ih =>
    intro ht u hu
    obtain ⟨z, hz, hadj⟩ := mem_backReachSet_succ.mp hu
    have htz := ih (by omega) z hz
    have hs_eq : s + (N - (t + 1)) + 1 = s + (N - t) := by omega
    have hm_eq : s + N - (t + 1) = s + (N - (t + 1)) := by omega
    rw [hm_eq] at hadj; rw [transitionProd_succ_left, hs_eq, Matrix.mul_apply, pow_succ]
    have hnn : ∀ x ∈ Finset.univ,
        0 ≤ transitionProd W_blk (s + (N - t)) t i x * W_blk (s + (N - (t + 1))) x u :=
      fun x _ ↦ mul_nonneg
        (Matrix.nonneg_of_mem_rowStochastic (transitionProd_mem_rowStochastic hW _ t))
        (Matrix.nonneg_of_mem_rowStochastic (hW _))
    exact (mul_le_mul htz (h_edge _ u z hadj) hε
      (Matrix.nonneg_of_mem_rowStochastic (transitionProd_mem_rowStochastic hW _ t))).trans
      (Finset.single_le_sum hnn (Finset.mem_univ z))

/-- **Scrambling of `N` consecutive rooted graphs**: if `H` is a sequence of rooted digraphs with
self-loops and `W_blk` is a sequence of row-stochastic matrices whose entries along `H`-arcs are
at least `ε > 0`, then `dobrushinCoeff (transitionProd W_blk s (Fintype.card V)) ≤
1 - ε ^ Fintype.card V`. -/
theorem dobrushinCoeff_transitionProd_le [Nonempty V]
    {H : ℕ → Digraph V} {W_blk : ℕ → Matrix V V ℝ} {ε : ℝ} (hε : 0 < ε)
    (hH_root : ∀ m, IsRooted (H m)) (hH_loop : ∀ m v, (H m).Adj v v)
    (hW : ∀ m, W_blk m ∈ Matrix.rowStochastic ℝ V)
    (h_edge : ∀ m u v, (H m).Adj u v → ε ≤ W_blk m v u) (s : ℕ) :
    Matrix.dobrushinCoeff (transitionProd W_blk s (Fintype.card V)) ≤
      1 - ε ^ Fintype.card V := by
  set N := Fintype.card V
  have hP : transitionProd W_blk s N ∈ Matrix.rowStochastic ℝ V :=
    transitionProd_mem_rowStochastic hW s N
  rw [Matrix.dobrushinCoeff_eq_sup']
  refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
  have hnot_disj : ¬ Disjoint (backReachSet H (s + N) i N) (backReachSet H (s + N) j N) := by
    intro hdisjN
    have hstep : ∀ (x : V) (t : ℕ) (r : V), IsRootedAt (H (s + N - (t + 1))) r →
        r ∉ backReachSet H (s + N) x t →
        (backReachSet H (s + N) x t).card < (backReachSet H (s + N) x (t + 1)).card := by
      intro x t r hr hrx
      have hx0 : x ∈ backReachSet H (s + N) x t :=
        backReachSet_mono H hH_loop (s + N) x (Nat.zero_le t) (Finset.mem_singleton_self x)
      obtain ⟨u, hu_not, z, hz_mem, hadj⟩ := exists_adj_notMem_mem_of_reflTransGen (hr x) hrx hx0
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (backReachSet_subset_succ H hH_loop (s + N) x t)).mpr
        ⟨u, mem_backReachSet_succ.mpr ⟨z, hz_mem, hadj⟩, hu_not⟩)
    have hgrowth : ∀ t ≤ N,
        2 + t ≤ (backReachSet H (s + N) i t).card + (backReachSet H (s + N) j t).card := by
      intro t; induction t with
      | zero => intro _; simp [backReachSet]
      | succ t ih =>
        intro ht; have iht := ih (by omega)
        have hdisjt : Disjoint (backReachSet H (s + N) i t) (backReachSet H (s + N) j t) :=
          hdisjN.mono (backReachSet_mono H hH_loop (s + N) i (by omega))
            (backReachSet_mono H hH_loop (s + N) j (by omega))
        obtain ⟨r, hr⟩ := hH_root (s + N - (t + 1))
        have hci := Finset.card_le_card (backReachSet_subset_succ H hH_loop (s + N) i t)
        have hcj := Finset.card_le_card (backReachSet_subset_succ H hH_loop (s + N) j t)
        by_cases hri : r ∈ backReachSet H (s + N) i t
        · have hlt := hstep j t r hr (Finset.disjoint_left.mp hdisjt hri); omega
        · have hlt := hstep i t r hr hri; omega
    have hbd := hgrowth N le_rfl
    have hunion : (backReachSet H (s + N) i N).card + (backReachSet H (s + N) j N).card ≤ N := by
      rw [← Finset.card_union_of_disjoint hdisjN]; exact Finset.card_le_univ _
    omega
  obtain ⟨w, hwi, hwj⟩ := Finset.not_disjoint_iff.mp hnot_disj
  have hPi := pow_le_transitionProd_of_mem_backReachSet hε.le hW h_edge s N i N le_rfl w hwi
  have hPj := pow_le_transitionProd_of_mem_backReachSet hε.le hW h_edge s N j N le_rfl w hwj
  simp only [Nat.sub_self, add_zero] at hPi hPj
  have hmin_nn : ∀ z ∈ Finset.univ,
      0 ≤ min (transitionProd W_blk s N i z) (transitionProd W_blk s N j z) := fun z _ ↦
    le_min (Matrix.nonneg_of_mem_rowStochastic hP) (Matrix.nonneg_of_mem_rowStochastic hP)
  have hle_sum : ε ^ N ≤
      ∑ z : V, min (transitionProd W_blk s N i z) (transitionProd W_blk s N j z) :=
    (le_min hPi hPj).trans (Finset.single_le_sum hmin_nn (Finset.mem_univ w))
  linarith

end StochasticGraphsAndProducts

/-! ### 4. Ergodic limits and positive-entry sharpness counterexample -/

section ErgodicLimits

private lemma pow_le_transitionProd_of_thresholdGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {W : ℕ → Matrix V V ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ k : ℕ, W k ∈ Matrix.rowStochastic ℝ V) (s : ℕ) :
    ∀ m u v, (digraphCompRange (fun k ↦ thresholdGraph δ (W k)) s m).Adj u v →
      δ ^ (m + 1) ≤ transitionProd W s (m + 1) v u
  | 0, u, v, hadj => by simpa [transitionProd_one] using hadj
  | m + 1, u, v, ⟨w, hwu, hwv⟩ => by
    rw [transitionProd_succ, Matrix.mul_apply, pow_succ']
    have hnn : ∀ x ∈ Finset.univ, 0 ≤ W (s + (m + 1)) v x * transitionProd W s (m + 1) x u :=
      fun x _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (hW _))
        (Matrix.nonneg_of_mem_rowStochastic (transitionProd_mem_rowStochastic hW s (m + 1)))
    exact (mul_le_mul hwv (pow_le_transitionProd_of_thresholdGraph_adj hδ hW s m u w hwu)
      (pow_nonneg hδ (m + 1)) (Matrix.nonneg_of_mem_rowStochastic (hW _))).trans
      (Finset.single_le_sum hnn (Finset.mem_univ w))

private lemma digraphCompRange_thresholdGraph_loop {V : Type*} {W : ℕ → Matrix V V ℝ} {δ : ℝ}
    (hdiag : ∀ k i, δ ≤ W k i i) (s : ℕ) :
    ∀ m v, (digraphCompRange (fun k ↦ thresholdGraph δ (W k)) s m).Adj v v
  | 0, v => hdiag s v
  | m + 1, v => ⟨v, digraphCompRange_thresholdGraph_loop hdiag s m v, hdiag (s + m + 1) v⟩

private lemma spanSeminorm_transitionProd_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : ℕ → Matrix V V ℝ} {ω : ℝ} (hω : 0 < ω)
    (hW_stoch : ∀ k, W k ∈ Matrix.rowStochastic ℝ V)
    (hW_diag : ∀ k i, ω ≤ W k i i)
    (hRJR : IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W k))) :
    ∃ (C lam : ℝ), 0 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
      ∀ s n : ℕ, ∀ u : V → ℝ,
        Matrix.spanSeminorm (transitionProd W s n *ᵥ u) ≤ C * lam ^ n * Matrix.spanSeminorm u := by
  obtain ⟨p, hp_pos, hp_root⟩ := hRJR
  set N := Fintype.card V
  have hN_pos : 0 < N := Fintype.card_pos
  set M := p * N
  have hM_pos : 0 < M := Nat.mul_pos hp_pos hN_pos
  let ω' : ℝ := min ω (1 / 2)
  have hω'_pos : 0 < ω' := lt_min hω (by norm_num)
  have hω'_le : ω' ≤ ω := min_le_left _ _
  let B : ℕ → Matrix V V ℝ := fun m ↦ transitionProd W (p * m) p
  let H : ℕ → Digraph V :=
    fun m ↦ digraphCompRange (fun t ↦ thresholdGraph ω (W t)) (p * m) (p - 1)
  have hH_loop : ∀ m v, (H m).Adj v v :=
    fun m v ↦ digraphCompRange_thresholdGraph_loop hW_diag (p * m) (p - 1) v
  have h_edge : ∀ m u v, (H m).Adj u v → ω' ^ p ≤ B m v u := fun m u v hadj ↦ by
    have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    have hle := pow_le_transitionProd_of_thresholdGraph_adj hω.le hW_stoch (p * m) (p - 1) u v hadj
    rw [hp_eq] at hle
    exact (pow_le_pow_left₀ hω'_pos.le hω'_le p).trans hle
  have hB_prod : ∀ a m : ℕ, transitionProd B a m = transitionProd W (p * a) (p * m) := by
    intro a m; induction m with
    | zero => simp
    | succ m ih =>
      rw [transitionProd_succ, ih, Nat.mul_succ, transitionProd_add]; simp only [B, mul_add]
  have hscram : ∀ k : ℕ, Matrix.dobrushinCoeff (transitionProd W (p * k) M) ≤ 1 - ω' ^ M := by
    intro k
    have h1 := dobrushinCoeff_transitionProd_le (pow_pos hω'_pos p) hp_root hH_loop
      (fun m ↦ transitionProd_mem_rowStochastic hW_stoch (p * m) p) h_edge k
    rwa [hB_prod k N, ← pow_mul] at h1
  let ε : ℝ := ω' ^ M
  have hε_pos : 0 < ε := pow_pos hω'_pos M
  have hε_le_half : ε ≤ 1 / 2 := by
    have hpow : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hM_pos
    exact (pow_le_pow_left₀ hω'_pos.le (min_le_right _ _) M).trans (by simpa using hpow)
  let δ₀ : ℝ := 1 - ε; have hδ₀_nn : 0 ≤ δ₀ := by linarith
  let lam : ℝ := 1 - ε / (M : ℝ)
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hlam_ge_half : (1 / 2 : ℝ) ≤ lam := by
    have hdiv : ε / (M : ℝ) ≤ 1 / 2 := (div_le_self hε_pos.le hM_ge_one).trans hε_le_half
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_lt_one : lam < 1 := sub_lt_self 1 (div_pos hε_pos (by positivity))
  have hδ₀_le_pow : δ₀ ≤ lam ^ M := by
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    calc δ₀ = 1 + (M : ℝ) * (-(ε / (M : ℝ))) := by field_simp [hM_ne]; ring
      _ ≤ (1 + (-(ε / (M : ℝ)))) ^ M := one_add_mul_le_pow (by linarith) M
      _ = lam ^ M := by ring
  have hstep_rs : ∀ {A : Matrix V V ℝ}, A ∈ Matrix.rowStochastic ℝ V → ∀ v : V → ℝ,
      Matrix.spanSeminorm (A *ᵥ v) ≤ Matrix.spanSeminorm v := fun hA v ↦
    (Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul hA v).trans
      (mul_le_of_le_one_left (Matrix.spanSeminorm_nonneg v) (Matrix.dobrushinCoeff_le_one hA))
  have hblk_contract : ∀ k t : ℕ, ∀ v : V → ℝ,
      Matrix.spanSeminorm (transitionProd W (p * k) (t * M) *ᵥ v) ≤
        δ₀ ^ t * Matrix.spanSeminorm v := fun k t v ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, transitionProd_add, ← Matrix.mulVec_mulVec]
      have halign : p * k + t * M = p * (k + t * N) := by simp only [M]; ring
      rw [halign, pow_succ', mul_assoc]
      exact (Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul
        (transitionProd_mem_rowStochastic hW_stoch (p * (k + t * N)) M) _).trans
        (mul_le_mul (hscram (k + t * N)) ih (Matrix.spanSeminorm_nonneg _) hδ₀_nn)
  let C : ℝ := 2 ^ (p + M)
  refine ⟨C, lam, by positivity, hlam_pos, hlam_lt_one, fun s n u ↦ ?_⟩
  have hC_ge : ∀ m ≤ p + M, 1 ≤ C * lam ^ m := fun m hm ↦ by
    calc (1 : ℝ) = C * (1 / 2 : ℝ) ^ (p + M) := by simp [C]
      _ ≤ C * lam ^ (p + M) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) hlam_ge_half (p + M)) (by positivity)
      _ ≤ C * lam ^ m := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hlam_pos.le hlam_lt_one.le hm) (by positivity)
  let k₀ : ℕ := (s + p - 1) / p
  have hk₀_div : p * k₀ + (s + p - 1) % p = s + p - 1 := Nat.div_add_mod (s + p - 1) p
  have hk₀_mod : (s + p - 1) % p < p := Nat.mod_lt (s + p - 1) hp_pos
  have hk₀_bounds : s ≤ p * k₀ ∧ p * k₀ < s + p := by omega
  let a : ℕ := p * k₀ - s
  have hsa : s + a = p * k₀ := Nat.add_sub_cancel' hk₀_bounds.1
  by_cases hna : n < a
  · exact (hstep_rs (transitionProd_mem_rowStochastic hW_stoch s n) u).trans
      (le_mul_of_one_le_left (Matrix.spanSeminorm_nonneg u) (hC_ge n (by omega)))
  · let t : ℕ := (n - a) / M; let b : ℕ := (n - a) % M
    have hdiv_ab : t * M + b = n - a := by rw [mul_comm]; exact Nat.div_add_mod (n - a) M
    have hmod_ab : b < M := Nat.mod_lt (n - a) hM_pos
    have hn_eq : n = a + t * M + b := by omega
    have hspan_prod :
        Matrix.spanSeminorm (transitionProd W s n *ᵥ u) ≤ δ₀ ^ t * Matrix.spanSeminorm u := by
      rw [hn_eq, add_assoc, transitionProd_add, hsa, transitionProd_add, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      exact (hstep_rs (transitionProd_mem_rowStochastic hW_stoch (p * k₀ + t * M) b) _).trans
        ((hblk_contract k₀ t _).trans (mul_le_mul_of_nonneg_left
          (hstep_rs (transitionProd_mem_rowStochastic hW_stoch s a) u) (pow_nonneg hδ₀_nn t)))
    have hδt_le : δ₀ ^ t ≤ C * lam ^ n := by
      have h1 : δ₀ ^ t ≤ lam ^ (t * M) := by
        simpa [← pow_mul, mul_comm M t] using pow_le_pow_left₀ hδ₀_nn hδ₀_le_pow t
      have h3 : lam ^ (t * M) ≤ C * lam ^ (t * M + (p + M)) := by
        calc lam ^ (t * M) = 1 * lam ^ (t * M) := (one_mul _).symm
          _ ≤ (C * lam ^ (p + M)) * lam ^ (t * M) :=
            mul_le_mul_of_nonneg_right (hC_ge (p + M) le_rfl) (pow_nonneg hlam_pos.le _)
          _ = C * lam ^ (t * M + (p + M)) := by rw [pow_add]; ring
      have h4 : lam ^ (t * M + (p + M)) ≤ lam ^ n :=
        pow_le_pow_of_le_one hlam_pos.le hlam_lt_one.le (by omega)
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
    exact hspan_prod.trans (mul_le_mul_of_nonneg_right hδt_le (Matrix.spanSeminorm_nonneg u))

private lemma mulVec_entry_sub_le_spanSeminorm {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A ∈ Matrix.rowStochastic ℝ V) (u : V → ℝ) (i i' : V) :
    |(A *ᵥ u) i - u i'| ≤ Matrix.spanSeminorm u := by
  let M := Finset.univ.sup' Finset.univ_nonempty u
  let m := Finset.univ.inf' Finset.univ_nonempty u
  have hrow : ∑ k : V, A i k = 1 := Matrix.sum_row_of_mem_rowStochastic hA i
  have hA_nn : ∀ k : V, 0 ≤ A i k := fun k ↦ Matrix.nonneg_of_mem_rowStochastic hA
  have hupper : (A *ᵥ u) i ≤ M := calc
    (A *ᵥ u) i = ∑ k : V, A i k * u k := rfl
    _ ≤ ∑ k : V, A i k * M := Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' u (Finset.mem_univ k)) (hA_nn k)
    _ = M := by rw [← Finset.sum_mul, hrow, one_mul]
  have hlower : m ≤ (A *ᵥ u) i := calc
    m = ∑ k : V, A i k * m := by rw [← Finset.sum_mul, hrow, one_mul]
    _ ≤ ∑ k : V, A i k * u k := Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le u (Finset.mem_univ k)) (hA_nn k)
    _ = (A *ᵥ u) i := rfl
  rw [abs_sub_le_iff, Matrix.spanSeminorm_def]
  exact ⟨by linarith [Finset.inf'_le u (Finset.mem_univ i')],
    by linarith [Finset.le_sup' u (Finset.mem_univ i')]⟩

private lemma transitionProd_entry_diff_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : ℕ → Matrix V V ℝ} (hW : ∀ k, W k ∈ Matrix.rowStochastic ℝ V)
    {C lam : ℝ} (hC : 0 ≤ C) (hlam0 : 0 < lam)
    (hspan : ∀ s n : ℕ, ∀ u : V → ℝ,
      Matrix.spanSeminorm (transitionProd W s n *ᵥ u) ≤ C * lam ^ n * Matrix.spanSeminorm u)
    (s n m : ℕ) (i i' j : V) :
    |transitionProd W s (n + m) i j - transitionProd W s n i' j| ≤ C * lam ^ n := by
  let u : V → ℝ := fun k ↦ transitionProd W s n k j
  let ej : V → ℝ := fun k ↦ if k = j then 1 else 0
  have hu_eq : u = transitionProd W s n *ᵥ ej := by ext k; simp [u, ej, Matrix.mulVec, dotProduct]
  have hprod : transitionProd W s (n + m) i j = (transitionProd W (s + n) m *ᵥ u) i := by
    rw [transitionProd_add, Matrix.mul_apply]; rfl
  have hej_span : Matrix.spanSeminorm ej ≤ 1 := Matrix.spanSeminorm_le_iff.mpr fun x y ↦ by
    by_cases hx : x = j <;> by_cases hy : y = j <;> simp [ej, hx, hy]
  rw [hprod]
  refine (mulVec_entry_sub_le_spanSeminorm (transitionProd_mem_rowStochastic hW (s + n) m)
    u i i').trans ?_
  rw [hu_eq]
  exact (hspan s n ej).trans (mul_le_of_le_one_right (mul_nonneg hC (pow_nonneg hlam0.le n))
    hej_span)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Threshold-rooted ergodic limit of row-stochastic products**: if `W` is a sequence of
row-stochastic matrices whose diagonal entries are at least `ω > 0` and whose `ω`-threshold
digraphs `thresholdGraph ω (W k)` are repeatedly jointly rooted, then backward transition products
converge geometrically in `ℓ_1` row norm to rank-one stochastic matrices `1 * q sᵀ` satisfying
`q (s + 1) ᵥ* W s = q s`. -/
theorem exists_ergodic_limit_of_thresholdRooted
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : ℕ → Matrix V V ℝ} {ω : ℝ} (hω : 0 < ω)
    (hW_stoch : ∀ k, W k ∈ Matrix.rowStochastic ℝ V)
    (hW_diag : ∀ k i, ω ≤ W k i i)
    (hRJR : IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W k))) :
    ∃ (ρ' lam : ℝ) (q : ℕ → V → ℝ),
      0 ≤ ρ' ∧ 0 < lam ∧ lam < 1 ∧ (∀ s j, 0 ≤ q s j) ∧ (∀ s, ∑ j : V, q s j = 1) ∧
      (∀ s, q (s + 1) ᵥ* W s = q s) ∧ (∀ s n, q (s + n) ᵥ* transitionProd W s n = q s) ∧
      (∀ s n i, ∑ j : V, |transitionProd W s n i j - q s j| ≤ ρ' * lam ^ n) := by
  obtain ⟨C, lam, hC, hlam0, hlam1, hspan⟩ :=
    spanSeminorm_transitionProd_le hω hW_stoch hW_diag hRJR
  let i₀ : V := Classical.arbitrary V
  have hdiff := transitionProd_entry_diff_le hW_stoch hC hlam0 hspan
  have hlim_ex : ∀ s : ℕ, ∀ j : V,
      ∃ L : ℝ, Filter.Tendsto (fun n ↦ transitionProd W s n i₀ j) Filter.atTop (nhds L) := by
    intro s j; refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hzero : Filter.Tendsto (fun n : ℕ ↦ C * lam ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul C
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    have hNC : C * lam ^ N < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hC, abs_of_nonneg hlam0.le] using hN N le_rfl
    rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt (hdiff s a d i₀ i₀ j)
        ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hlam0.le hlam1.le ha) hC).trans_lt hNC)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba; rw [Real.dist_eq]
      exact lt_of_le_of_lt (hdiff s b d i₀ i₀ j)
        ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hlam0.le hlam1.le hb) hC).trans_lt hNC)
  let q : ℕ → V → ℝ := fun s j ↦ (hlim_ex s j).choose
  have hq_lim : ∀ s j, Filter.Tendsto (fun n ↦ transitionProd W s n i₀ j) Filter.atTop
      (nhds (q s j)) := fun s j ↦ (hlim_ex s j).choose_spec
  have hq_nn : ∀ s j, 0 ≤ q s j := fun s j ↦ ge_of_tendsto (hq_lim s j)
    (Filter.Eventually.of_forall fun n ↦
      Matrix.nonneg_of_mem_rowStochastic (transitionProd_mem_rowStochastic hW_stoch s n))
  have hq_sum : ∀ s, ∑ j : V, q s j = 1 := fun s ↦ by
    have hsum_lim := tendsto_finset_sum_real Finset.univ fun j _ ↦ hq_lim s j
    have hconst : (fun n ↦ ∑ j : V, transitionProd W s n i₀ j) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ Matrix.sum_row_of_mem_rowStochastic
        (transitionProd_mem_rowStochastic hW_stoch s n) i₀
    rw [hconst] at hsum_lim; exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  have hq_step : ∀ s, q (s + 1) ᵥ* W s = q s := fun s ↦ by
    ext j; have h1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr (hq_lim s j)
    have h2 := tendsto_finset_sum_real Finset.univ
      fun k _ ↦ (hq_lim (s + 1) k).mul_const (W s k j)
    have h_eq : (fun n ↦ transitionProd W s (n + 1) i₀ j) =
        fun n ↦ ∑ k : V, transitionProd W (s + 1) n i₀ k * W s k j := by
      ext n; rw [transitionProd_succ_left, Matrix.mul_apply]
    rw [h_eq] at h1; exact tendsto_nhds_unique h2 h1
  have hq_prod : ∀ s n, q (s + n) ᵥ* transitionProd W s n = q s := fun s n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [transitionProd_succ, ← Matrix.vecMul_vecMul, ← add_assoc, hq_step (s + n), ih]
  have hbound_entry : ∀ s n i j, |transitionProd W s n i j - q s j| ≤ C * lam ^ n :=
    fun s n i j ↦ by
      have hlim_abs :
          Filter.Tendsto (fun m ↦ |transitionProd W s (n + m) i₀ j - transitionProd W s n i j|)
            Filter.atTop (nhds |q s j - transitionProd W s n i j|) := by
        simpa only [add_comm n] using
          (((Filter.tendsto_add_atTop_iff_nat n).mpr (hq_lim s j)).sub_const
            (transitionProd W s n i j)).abs
      have hle : |q s j - transitionProd W s n i j| ≤ C * lam ^ n :=
        le_of_tendsto hlim_abs (Filter.Eventually.of_forall fun m ↦ hdiff s n m i₀ i j)
      rwa [abs_sub_comm] at hle
  refine ⟨(Fintype.card V : ℝ) * C, lam, q, by positivity, hlam0, hlam1, hq_nn, hq_sum, hq_step,
    hq_prod, fun s n i ↦ ?_⟩
  calc ∑ j : V, |transitionProd W s n i j - q s j|
      ≤ ∑ _j : V, C * lam ^ n := Finset.sum_le_sum fun j _ ↦ hbound_entry s n i j
    _ = ((Fintype.card V : ℝ) * C) * lam ^ n := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma stochasticGraph_eq_thresholdGraph {V : Type*} {S : Matrix V V ℝ} {ω : ℝ}
    (hω : 0 < ω) (hS_lb : ∀ i j, S i j = 0 ∨ ω ≤ S i j) :
    stochasticGraph S = thresholdGraph ω S := by
  ext i j; simp only [stochasticGraph_adj, thresholdGraph_adj]
  exact ⟨fun hne ↦ (hS_lb j i).resolve_left hne, fun hge ↦ ne_of_gt (hω.trans_le hge)⟩

/-- **Ergodic limit of uniformly positive repeatedly jointly rooted row-stochastic products**: if
`W` is a sequence of row-stochastic matrices whose diagonal and nonzero entries are uniformly
bounded below by `ω > 0` and whose associated communication graphs are repeatedly jointly rooted,
then backward transition products converge geometrically in `ℓ_1` row norm to rank-one stochastic
matrices `1 * q sᵀ` satisfying `q (s + 1) ᵥ* W s = q s`. -/
theorem exists_ergodic_limit_of_repeatedlyJointlyRooted
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : ℕ → Matrix V V ℝ} {ω : ℝ} (hω : 0 < ω)
    (hW_stoch : ∀ k, W k ∈ Matrix.rowStochastic ℝ V)
    (hW_diag : ∀ k i, ω ≤ W k i i)
    (hW_lb : ∀ k i j, W k i j = 0 ∨ ω ≤ W k i j)
    (hRJR : IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W k))) :
    ∃ (ρ' lam : ℝ) (q : ℕ → V → ℝ),
      0 ≤ ρ' ∧ 0 < lam ∧ lam < 1 ∧ (∀ s j, 0 ≤ q s j) ∧ (∀ s, ∑ j : V, q s j = 1) ∧
      (∀ s, q (s + 1) ᵥ* W s = q s) ∧ (∀ s n, q (s + n) ᵥ* transitionProd W s n = q s) ∧
      (∀ s n i, ∑ j : V, |transitionProd W s n i j - q s j| ≤ ρ' * lam ^ n) := by
  have heq : (fun k ↦ stochasticGraph (W k)) = fun k ↦ thresholdGraph ω (W k) :=
    funext fun k ↦ stochasticGraph_eq_thresholdGraph hω (hW_lb k)
  exact exists_ergodic_limit_of_thresholdRooted hω hW_stoch hW_diag (heq ▸ hRJR)

/-- Multi-dimensional uniform ergodic limit under threshold-rootedness: for finitely many
sequences `W : Fin d → ℕ → Matrix V V ℝ` whose diagonals are at least `ω > 0` and whose
`ω`-threshold digraphs are repeatedly jointly rooted, a single `(ρ', lam)` works across all
coordinates `ℓ : Fin d`. -/
theorem exists_ergodic_limit_fin_of_thresholdRooted
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
    {W : Fin d → ℕ → Matrix V V ℝ} {ω : ℝ} (hω : 0 < ω)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ V) (hW_diag : ∀ ℓ k i, ω ≤ W ℓ k i i)
    (hRJR : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph ω (W ℓ k))) :
    ∃ (ρ' lam : ℝ) (q : Fin d → ℕ → V → ℝ),
      0 ≤ ρ' ∧ 0 < lam ∧ lam < 1 ∧ (∀ ℓ s j, 0 ≤ q ℓ s j) ∧ (∀ ℓ s, ∑ j : V, q ℓ s j = 1) ∧
      (∀ ℓ s, q ℓ (s + 1) ᵥ* W ℓ s = q ℓ s) ∧
      (∀ ℓ s n, q ℓ (s + n) ᵥ* transitionProd (W ℓ) s n = q ℓ s) ∧
      (∀ ℓ s n i, ∑ j : V, |transitionProd (W ℓ) s n i j - q ℓ s j| ≤ ρ' * lam ^ n) := by
  cases d with
  | zero =>
    refine ⟨0, 1 / 2, fun ℓ ↦ Fin.elim0 ℓ, le_rfl, by norm_num, by norm_num, fun ℓ ↦ Fin.elim0 ℓ,
      fun ℓ ↦ Fin.elim0 ℓ, fun ℓ ↦ Fin.elim0 ℓ, fun ℓ ↦ Fin.elim0 ℓ, fun ℓ ↦ Fin.elim0 ℓ⟩
  | succ m =>
    have hcoord : ∀ ℓ : Fin (m + 1), ∃ (ρ'_ℓ lam_ℓ : ℝ) (q_ℓ : ℕ → V → ℝ),
        0 ≤ ρ'_ℓ ∧ 0 < lam_ℓ ∧ lam_ℓ < 1 ∧ (∀ s j, 0 ≤ q_ℓ s j) ∧ (∀ s, ∑ j : V, q_ℓ s j = 1) ∧
        (∀ s, q_ℓ (s + 1) ᵥ* W ℓ s = q_ℓ s) ∧
        (∀ s n, q_ℓ (s + n) ᵥ* transitionProd (W ℓ) s n = q_ℓ s) ∧
        (∀ s n i, ∑ j : V, |transitionProd (W ℓ) s n i j - q_ℓ s j| ≤ ρ'_ℓ * lam_ℓ ^ n) :=
      fun ℓ ↦ exists_ergodic_limit_of_thresholdRooted hω (hW_stoch ℓ) (hW_diag ℓ) (hRJR ℓ)
    let ρ'_ : Fin (m + 1) → ℝ := fun ℓ ↦ (hcoord ℓ).choose
    let lam_ : Fin (m + 1) → ℝ := fun ℓ ↦ (hcoord ℓ).choose_spec.choose
    let q : Fin (m + 1) → ℕ → V → ℝ := fun ℓ ↦ (hcoord ℓ).choose_spec.choose_spec.choose
    let ρ' : ℝ := Finset.univ.sup' Finset.univ_nonempty ρ'_
    let lam : ℝ := Finset.univ.sup' Finset.univ_nonempty lam_
    have hρ' : ∀ ℓ, 0 ≤ ρ'_ ℓ := fun ℓ ↦ (hcoord ℓ).choose_spec.choose_spec.choose_spec.1
    have hlam0 : ∀ ℓ, 0 < lam_ ℓ := fun ℓ ↦ (hcoord ℓ).choose_spec.choose_spec.choose_spec.2.1
    have hlam1 : ∀ ℓ, lam_ ℓ < 1 := fun ℓ ↦ (hcoord ℓ).choose_spec.choose_spec.choose_spec.2.2.1
    refine ⟨ρ', lam, q, (hρ' 0).trans (Finset.le_sup' ρ'_ (Finset.mem_univ 0)),
      (hlam0 0).trans_le (Finset.le_sup' lam_ (Finset.mem_univ 0)),
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun ℓ _ ↦ hlam1 ℓ,
      fun ℓ ↦ (hcoord ℓ).choose_spec.choose_spec.choose_spec.2.2.2.1,
      fun ℓ ↦ (hcoord ℓ).choose_spec.choose_spec.choose_spec.2.2.2.2.1,
      fun ℓ ↦ (hcoord ℓ).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1,
      fun ℓ ↦ (hcoord ℓ).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1, fun ℓ s n i ↦ ?_⟩
    exact ((hcoord ℓ).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 s n i).trans
      (mul_le_mul (Finset.le_sup' ρ'_ (Finset.mem_univ ℓ))
        (pow_le_pow_left₀ (hlam0 ℓ).le (Finset.le_sup' lam_ (Finset.mem_univ ℓ)) n)
        (pow_nonneg (hlam0 ℓ).le n) ((hρ' 0).trans (Finset.le_sup' ρ'_ (Finset.mem_univ 0))))

/-- Multi-dimensional uniform ergodic limit: for finitely many sequences
`W : Fin d → ℕ → Matrix V V ℝ` satisfying uniform lower bounds and repeated joint rootedness,
a single `(ρ', lam)` works across all coordinates `ℓ : Fin d`. -/
theorem exists_ergodic_limit_fin
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}
    {W : Fin d → ℕ → Matrix V V ℝ} {ω : ℝ} (hω : 0 < ω)
    (hW_stoch : ∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ V) (hW_diag : ∀ ℓ k i, ω ≤ W ℓ k i i)
    (hW_lb : ∀ ℓ k i j, W ℓ k i j = 0 ∨ ω ≤ W ℓ k i j)
    (hRJR : ∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) :
    ∃ (ρ' lam : ℝ) (q : Fin d → ℕ → V → ℝ),
      0 ≤ ρ' ∧ 0 < lam ∧ lam < 1 ∧ (∀ ℓ s j, 0 ≤ q ℓ s j) ∧ (∀ ℓ s, ∑ j : V, q ℓ s j = 1) ∧
      (∀ ℓ s, q ℓ (s + 1) ᵥ* W ℓ s = q ℓ s) ∧
      (∀ ℓ s n, q ℓ (s + n) ᵥ* transitionProd (W ℓ) s n = q ℓ s) ∧
      (∀ ℓ s n i, ∑ j : V, |transitionProd (W ℓ) s n i j - q ℓ s j| ≤ ρ' * lam ^ n) :=
  exists_ergodic_limit_fin_of_thresholdRooted hω hW_stoch hW_diag fun ℓ ↦ by
    have heq : (fun k ↦ stochasticGraph (W ℓ k)) = fun k ↦ thresholdGraph ω (W ℓ k) :=
      funext fun k ↦ stochasticGraph_eq_thresholdGraph hω (hW_lb ℓ k)
    exact heq ▸ hRJR ℓ

private lemma weierstrass_prod_ge_one_sub_sum (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, a k ≤ ∏ k ∈ Finset.range n, (1 - a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS_nn : 0 ≤ ∑ k ∈ Finset.range n, a k := Finset.sum_nonneg fun k _ ↦ (ha k).1
    have han_nn : 0 ≤ a n := (ha n).1; have h1an_nn : 0 ≤ 1 - a n := sub_nonneg.mpr (ha n).2
    nlinarith
/-- Sharpness counterexample without a uniform positive entry lower bound: on `Fin 2`, a sequence of
strictly positive row-stochastic matrices whose off-diagonal entries decay exponentially (`ε_k = 1 /
(8 * 2^k)`) has complete communication graphs (hence is repeatedly jointly rooted with period `1`),
yet `transitionProd W 0 n 0 0 - transitionProd W 0 n 1 0 ≥ 1 / 2` for all `n`, precluding any
uniform ergodic limit. -/
theorem exists_repeatedlyJointlyRooted_not_ergodic :
    ∃ W : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k, W k ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧ (∀ k i j, 0 < W k i j) ∧
      IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W k)) ∧
      (∀ n : ℕ, (1 / 2 : ℝ) ≤ transitionProd W 0 n 0 0 - transitionProd W 0 n 1 0) ∧
      ¬ ∃ (ρ' lam : ℝ) (q : ℕ → Fin 2 → ℝ), 0 ≤ ρ' ∧ 0 < lam ∧ lam < 1 ∧
        ∀ s n i, ∑ j : Fin 2, |transitionProd W s n i j - q s j| ≤ ρ' * lam ^ n := by
  let ε : ℕ → ℝ := fun k ↦ 1 / (8 * (2 : ℝ) ^ k)
  let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ Matrix.of fun i j : Fin 2 ↦ if i = j then 1 - ε k else ε k
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_le : ∀ k, ε k ≤ 1 / 8 := fun k ↦ by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    simp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hW_pos : ∀ k i j, 0 < W k i j := fun k i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W] <;> linarith [hε_pos k, hε_le k]
  have hW_stoch : ∀ k, W k ∈ Matrix.rowStochastic ℝ (Fin 2) := fun k ↦ by
    rw [Matrix.mem_rowStochastic_iff_sum]; refine ⟨fun i j ↦ (hW_pos k i j).le, fun i ↦ ?_⟩
    fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [W]
  have hRJR : IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W k)) :=
    isRepeatedlyJointlyRooted_of_forall_isRooted fun k ↦
      ⟨0, fun v ↦ .single (stochasticGraph_adj.mpr (hW_pos k v 0).ne')⟩
  have hdiff_eq : ∀ n : ℕ, transitionProd W 0 n 0 0 - transitionProd W 0 n 1 0 =
      ∏ k ∈ Finset.range n, (1 - 2 * ε k) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [transitionProd_succ, zero_add, Finset.prod_range_succ, ← ih, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [W, Matrix.of_apply]; norm_num; ring
  have hsum_geom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 * ε k) ≤ 1 / 2 := fun n ↦ by
    have haux : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := fun m ↦ by
      have hgeom := geom_sum_mul (1 / 2 : ℝ) m
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
    have hcongr : ∑ k ∈ Finset.range n, (2 * ε k) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [ε]
      rw [show (1 / (8 * (2 : ℝ) ^ k)) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k by
        rw [one_div, mul_inv, ← inv_pow, one_div]; ring]; ring
    rw [hcongr]; nlinarith [haux n]
  have hdiff_lb : ∀ n : ℕ, (1 / 2 : ℝ) ≤ transitionProd W 0 n 0 0 - transitionProd W 0 n 1 0 :=
    fun n ↦ by
      rw [hdiff_eq n]
      have ha : ∀ k, 0 ≤ 2 * ε k ∧ 2 * ε k ≤ 1 := fun k ↦ ⟨by positivity, by linarith [hε_le k]⟩
      linarith [weierstrass_prod_ge_one_sub_sum (fun k ↦ 2 * ε k) ha n, hsum_geom n]
  refine ⟨W, hW_stoch, hW_pos, hRJR, hdiff_lb, ?_⟩
  rintro ⟨ρ', lam, q, hρ', hlam0, hlam1, hbd⟩
  have hzero : Filter.Tendsto (fun n : ℕ ↦ 2 * (ρ' * lam ^ n)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul ρ').const_mul 2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) (1 / 2) (by norm_num)
  have hN' : 2 * (ρ' * lam ^ N) < 1 / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg hρ', abs_of_nonneg hlam0.le] using hN N le_rfl
  have h0 := hbd 0 N 0; have h1 := hbd 0 N 1
  rw [Fin.sum_univ_two] at h0 h1
  linarith [hdiff_lb N, abs_nonneg (transitionProd W 0 N 0 1 - q 0 1),
    abs_nonneg (transitionProd W 0 N 1 1 - q 0 1),
    le_abs_self (transitionProd W 0 N 0 0 - q 0 0),
    neg_le_abs (transitionProd W 0 N 1 0 - q 0 0)]
end ErgodicLimits
end Papers.arxiv_2305_10810
