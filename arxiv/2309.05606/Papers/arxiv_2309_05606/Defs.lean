module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuo Wu, Jun Yan, "Distribution of colours
   in rainbow H-free colourings", arXiv:2309.05606, https://arxiv.org/abs/2309.05606v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiDecomposition
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Core Definitions and Monotonicity for Rainbow $H$-Free Colourings

This module formalizes the foundational definitions and basic properties from Zhuo Wu and Jun Yan,
*"Distribution of colours in rainbow $H$-free colourings"* (`arXiv:2309.05606v1`), under standard
Lean axioms:

1. **$n$-good colour distribution sequences (`IsNGoodSequence`)** and edge colourings realizing
   a given distribution (`HasColorDistribution`), including invariance under colour permutations and
   explicit realization of any $n$-good sequence on $K_n$.
2. **Rainbow-$H$-free edge colourings (`IsRainbowFree`)**, subgraph monotonicity, preservation under
   colour maps, and equivalence with `SimpleGraph.TopEdgeLabeling.IsGallaiColoring` when $H = K_3$.
3. **Positive graph degeneracy (`posDegeneracy`)**, matching the convention that degeneracy is
   the smallest positive integer $d$ for which a finite graph is $d$-degenerate.
4. **Rainbow colour distribution thresholds (`rainbowColorThreshold`, `triangleColorThreshold`)**,
   their $\mathbb{N}_\infty$ characterizations, monotonicity in the number of colours $k$, and
   antitonicity under pattern subgraphs ($H_1 \subseteq H_2 \implies g(H_2, k) \le g(H_1, k)$).

## Main declarations

- `Papers.arxiv_2309_05606.IsNGoodSequence`, `Papers.arxiv_2309_05606.HasColorDistribution`,
  `Papers.arxiv_2309_05606.exists_coloring_of_isNGoodSequence`
- `Papers.arxiv_2309_05606.IsRainbowFree`,
  `Papers.arxiv_2309_05606.isRainbowFree_top_three_iff_isGallaiColoring`
- `Papers.arxiv_2309_05606.posDegeneracy`,
  `Papers.arxiv_2309_05606.posDegeneracy_eq_sInf_of_finite`,
  `Papers.arxiv_2309_05606.posDegeneracy_eq_one_iff_isAcyclic`
- `Papers.arxiv_2309_05606.RealizesAllDistributions`,
  `Papers.arxiv_2309_05606.rainbowColorThreshold`,
  `Papers.arxiv_2309_05606.triangleColorThreshold`,
  `Papers.arxiv_2309_05606.rainbowColorThreshold_mono_colors`,
  `Papers.arxiv_2309_05606.rainbowColorThreshold_le_of_copy`,
  `Papers.arxiv_2309_05606.rainbowColorThreshold_le_of_le`
- `Papers.arxiv_2309_05606.exists_isNGoodSequence_witness`,
  `Papers.arxiv_2309_05606.triangleColorThreshold_two_le_one`

## Source correspondence

- `main.tex` (Section 1, Introduction): definitions of $n$-good
  sequences, colour distribution sequences, rainbow $H$-free colourings, $g(H, k)$, $g(k)$,
  degeneracy, and subgraph monotonicity.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_05606

/-! ### 1. Colour Distribution Sequences -/

section ColorDistribution

/-- A sequence `e : Fin k → ℕ` is *`n`-good* if its entries sum to `n.choose 2`. -/
def IsNGoodSequence (n k : ℕ) (e : Fin k → ℕ) : Prop :=
  ∑ i : Fin k, e i = n.choose 2

/-- Definitional expansion of `IsNGoodSequence`. -/
theorem isNGoodSequence_def (n k : ℕ) (e : Fin k → ℕ) :
    IsNGoodSequence n k e = (∑ i : Fin k, e i = n.choose 2) := rfl

/-- Logical characterization of `IsNGoodSequence`. -/
@[simp, grind =]
theorem isNGoodSequence_iff {n k : ℕ} {e : Fin k → ℕ} :
    IsNGoodSequence n k e ↔ ∑ i : Fin k, e i = n.choose 2 := Iff.rfl

/-- An edge colouring `c` of `K_n` with `k` colours has *colour distribution* `e : Fin k → ℕ` if
every colour `i : Fin k` appears on exactly `e i` edges. -/
def HasColorDistribution {n k : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
    (e : Fin k → ℕ) : Prop :=
  ∀ i : Fin k,
    (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      @id (Fin k) (c edge) = i).card = e i

/-- Definitional expansion of `HasColorDistribution`. -/
theorem hasColorDistribution_def {n k : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
    (e : Fin k → ℕ) :
    HasColorDistribution c e =
      (∀ i : Fin k,
        (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (c edge) = i).card = e i) := rfl

/-- Logical characterization of `HasColorDistribution`. -/
@[simp, grind =]
theorem hasColorDistribution_iff {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} {e : Fin k → ℕ} :
    HasColorDistribution c e ↔
      ∀ i : Fin k,
        (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k) (c edge) = i).card = e i := Iff.rfl

/-- Any colour distribution realized by a `k`-edge-colouring of `K_n` is an `n`-good sequence. -/
theorem HasColorDistribution.isNGoodSequence {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} {e : Fin k → ℕ}
    (hc : HasColorDistribution c e) : IsNGoodSequence n k e := by
  rw [isNGoodSequence_iff]
  calc ∑ i : Fin k, e i
      = ∑ i : Fin k,
          (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
            @id (Fin k) (c edge) = i).card :=
        Finset.sum_congr rfl fun i _ ↦ (hc i).symm
    _ = (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet).card :=
        (Finset.card_eq_sum_card_fiberwise (f := fun edge ↦ @id (Fin k) (c edge))
          fun edge _ ↦ Finset.mem_univ (c edge)).symm
    _ = n.choose 2 := by
        rw [Finset.card_univ, ← SimpleGraph.edgeFinset_card,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Permuting the colours of a `k`-edge-colouring by `σ : Equiv.Perm (Fin k)` permutes its colour
distribution to `e ∘ σ.symm`. -/
theorem HasColorDistribution.compRight_perm {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} {e : Fin k → ℕ}
    (σ : Equiv.Perm (Fin k)) (hc : HasColorDistribution c e) :
    HasColorDistribution (c.compRight σ) (e ∘ σ.symm) := by
  intro i
  have hfilt :
      (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id (Fin k) ((c.compRight σ) edge) = i) =
      Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        @id (Fin k) (c edge) = σ.symm i := by
    ext edge
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [id_eq, SimpleGraph.EdgeLabeling.compRight_apply]
    exact (Equiv.eq_symm_apply σ).symm
  rw [hfilt]
  exact hc (σ.symm i)

/-- Every `n`-good sequence `e : Fin k → ℕ` is realized as the colour distribution of an explicit
`k`-edge-colouring of `K_n`. -/
theorem exists_coloring_of_isNGoodSequence {n k : ℕ} {e : Fin k → ℕ}
    (h : IsNGoodSequence n k e) :
    ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), HasColorDistribution c e := by
  let E := (⊤ : SimpleGraph (Fin n)).edgeSet
  have hcardE : Fintype.card E = n.choose 2 := by
    rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  let equivE : E ≃ Fin (∑ i : Fin k, e i) :=
    (Fintype.equivFin E).trans (finCongr (hcardE.trans h.symm))
  let φ : E ≃ Σ i : Fin k, Fin (e i) := equivE.trans (Equiv.symm finSigmaFinEquiv)
  refine ⟨fun edge ↦ (φ edge).1, fun i ↦ ?_⟩
  have hbij :
      (Finset.univ : Finset (Fin (e i))).card =
        (Finset.univ.filter fun edge : E ↦ (φ edge).1 = i).card := by
    refine Finset.card_bij (fun j _ ↦ φ.symm ⟨i, j⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun j₁ _ j₂ _ heq ↦ eq_of_heq (Sigma.ext_iff.mp (φ.symm.injective heq)).2)
      (fun edge hedge ↦ ?_)
    rw [Finset.mem_filter] at hedge
    rcases hφ : φ edge with ⟨i', j⟩
    rw [hφ] at hedge
    obtain rfl : i' = i := hedge.2
    exact ⟨j, Finset.mem_univ j, by rw [← hφ, φ.symm_apply_apply]⟩
  dsimp only [id_eq]
  rw [← hbij, Finset.card_fin]

end ColorDistribution

/-! ### 2. Rainbow $H$-Free Colourings -/

section RainbowFree

/-- A `k`-edge-colouring `c` of `K_n` is *rainbow `H`-free* if `c.labelGraph` contains no rainbow
copy of `H`. -/
def IsRainbowFree {W : Type*} (H : SimpleGraph W) {n k : ℕ}
    (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) : Prop :=
  SimpleGraph.RainbowFree H c.labelGraph

/-- Definitional expansion of `IsRainbowFree`. -/
theorem isRainbowFree_def {W : Type*} (H : SimpleGraph W) {n k : ℕ}
    (c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) :
    IsRainbowFree H c = SimpleGraph.RainbowFree H c.labelGraph := rfl

/-- Characterization of `IsRainbowFree` via non-existence of copies of `H` in `K_n` whose edges
receive pairwise distinct colours. -/
theorem isRainbowFree_iff {W : Type*} {H : SimpleGraph W} {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} :
    IsRainbowFree H c ↔
      ∀ f : H.Copy (⊤ : SimpleGraph (Fin n)),
        ¬ Function.Injective (SimpleGraph.EdgeLabeling.pullback c f.toHom) :=
  SimpleGraph.rainbowFree_labelGraph_iff

/-- If `H₁` embeds as a copy in `H₂` and `c` is rainbow `H₁`-free, then `c` is rainbow `H₂`-free. -/
theorem IsRainbowFree.mono_left {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {n k : ℕ} {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)}
    (f : H₁.Copy H₂) (hc : IsRainbowFree H₁ c) : IsRainbowFree H₂ c := by
  rw [isRainbowFree_iff] at hc ⊢
  intro g hinj
  refine hc (g.comp f) fun e₁ e₂ heq ↦ ?_
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      have hinj' := hinj
        (a₁ := ⟨s(f x₁, f y₁), f.toHom.map_adj he₁⟩)
        (a₂ := ⟨s(f x₂, f y₂), f.toHom.map_adj he₂⟩) heq
      exact Subtype.ext (Sym2.map.injective f.injective (Subtype.mk.inj hinj'))

/-- If `H₁ ≤ H₂` and `c` is rainbow `H₁`-free, then `c` is rainbow `H₂`-free. -/
theorem IsRainbowFree.of_le_left {W : Type*} {H₁ H₂ : SimpleGraph W} {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)}
    (hle : H₁ ≤ H₂) (hc : IsRainbowFree H₁ c) : IsRainbowFree H₂ c :=
  hc.mono_left (SimpleGraph.Copy.ofLE H₁ H₂ hle)

/-- Post-composing a rainbow `H`-free colouring with any colour map preserves rainbow
`H`-freeness. -/
theorem IsRainbowFree.compRight {W : Type*} {H : SimpleGraph W} {n k₁ k₂ : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k₁)} (φ : Fin k₁ → Fin k₂)
    (hc : IsRainbowFree H c) : IsRainbowFree H (c.compRight φ) := by
  rw [isRainbowFree_iff] at hc ⊢
  intro f hinj
  exact hc f fun e₁ e₂ heq ↦ hinj (congrArg φ heq)

/-- Rainbow-$K_3$-free edge colourings of `K_n` coincide with Gallai colourings of `K_n`. -/
theorem isRainbowFree_top_three_iff_isGallaiColoring {n k : ℕ}
    {c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} :
    IsRainbowFree (⊤ : SimpleGraph (Fin 3)) c ↔ c.IsGallaiColoring :=
  SimpleGraph.TopEdgeLabeling.isGallaiColoring_iff_rainbowFree.symm

end RainbowFree

/-! ### 3. Positive Graph Degeneracy -/

section PositiveDegeneracy

/-- The positive degeneracy of a simple graph `H`, defined as `max 1 H.degeneracy` (matching the
convention that degeneracy is a positive integer). -/
noncomputable def posDegeneracy {W : Type*} (H : SimpleGraph W) : ℕ :=
  max 1 H.degeneracy

/-- Definitional expansion of `posDegeneracy`. -/
theorem posDegeneracy_def {W : Type*} (H : SimpleGraph W) :
    posDegeneracy H = max 1 H.degeneracy := rfl

/-- Every graph has positive degeneracy at least `1`. -/
theorem one_le_posDegeneracy {W : Type*} (H : SimpleGraph W) : 1 ≤ posDegeneracy H :=
  le_max_left 1 H.degeneracy

/-- On a finite vertex type, `posDegeneracy H` is the smallest positive integer `d` for which
`H` is `d`-subgraph-degenerate. -/
theorem posDegeneracy_eq_sInf_of_finite {W : Type*} [Finite W] (H : SimpleGraph W) :
    posDegeneracy H = sInf {d : ℕ | 1 ≤ d ∧ H.IsSubgraphDegenerate d} := by
  let S : Set ℕ := {d : ℕ | 1 ≤ d ∧ H.IsSubgraphDegenerate d}
  have hmem : posDegeneracy H ∈ S :=
    ⟨one_le_posDegeneracy H,
      H.isSubgraphDegenerate_degeneracy_of_finite.mono (le_max_right 1 H.degeneracy)⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  obtain ⟨h1, hdeg⟩ := Nat.sInf_mem ⟨posDegeneracy H, hmem⟩
  exact max_le h1 hdeg.degeneracy_le

/-- A finite graph has positive degeneracy `1` if and only if it is acyclic (a forest). -/
theorem posDegeneracy_eq_one_iff_isAcyclic {W : Type*} [Finite W] {H : SimpleGraph W} :
    posDegeneracy H = 1 ↔ H.IsAcyclic :=
  max_eq_left_iff.trans H.degeneracy_le_one_iff_isAcyclic

/-- For `d ≥ 2`, `posDegeneracy H = d` if and only if `H.degeneracy = d`. -/
theorem posDegeneracy_eq_iff_degeneracy_eq {W : Type*} {H : SimpleGraph W} {d : ℕ}
    (hd : 2 ≤ d) : posDegeneracy H = d ↔ H.degeneracy = d := by
  rw [posDegeneracy_def]
  omega

/-- For `d ≥ 2`, `d ≤ posDegeneracy H` if and only if `d ≤ H.degeneracy`. -/
theorem le_posDegeneracy_iff_le_degeneracy {W : Type*} {H : SimpleGraph W} {d : ℕ}
    (hd : 2 ≤ d) : d ≤ posDegeneracy H ↔ d ≤ H.degeneracy := by
  rw [posDegeneracy_def]
  omega

end PositiveDegeneracy

/-! ### 4. The Rainbow Colour Distribution Threshold -/

section RainbowColorThreshold

/-- `RealizesAllDistributions H k N` holds when every `n ≥ N` and every `n`-good sequence
`e : Fin k → ℕ` admits a rainbow `H`-free `k`-edge-colouring of `K_n` with distribution `e`. -/
def RealizesAllDistributions {W : Type*} (H : SimpleGraph W) (k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ e : Fin k → ℕ, IsNGoodSequence n k e →
    ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      HasColorDistribution c e ∧ IsRainbowFree H c

/-- Definitional expansion of `RealizesAllDistributions`. -/
theorem realizesAllDistributions_def {W : Type*} (H : SimpleGraph W) (k N : ℕ) :
    RealizesAllDistributions H k N =
      (∀ n ≥ N, ∀ e : Fin k → ℕ, IsNGoodSequence n k e →
        ∃ c : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          HasColorDistribution c e ∧ IsRainbowFree H c) := rfl

/-- Monotonicity of `RealizesAllDistributions` in the threshold `N`. -/
theorem RealizesAllDistributions.mono {W : Type*} {H : SimpleGraph W} {k N N' : ℕ}
    (hle : N ≤ N') (h : RealizesAllDistributions H k N) :
    RealizesAllDistributions H k N' :=
  fun n hn e he ↦ h n (hle.trans hn) e he

/-- The rainbow colour distribution threshold `g(H, k)` in `ℕ∞`: the least `N : ℕ` such that
`RealizesAllDistributions H k N`, or `⊤` if no such `N` exists. -/
noncomputable def rainbowColorThreshold {W : Type*} (H : SimpleGraph W) (k : ℕ) : ℕ∞ :=
  ⨅ N ∈ {N : ℕ | RealizesAllDistributions H k N}, (N : ℕ∞)

/-- The triangle rainbow colour distribution threshold `g(k) = g(K_3, k)`. -/
noncomputable def triangleColorThreshold (k : ℕ) : ℕ∞ :=
  rainbowColorThreshold (⊤ : SimpleGraph (Fin 3)) k

/-- Definitional expansion of `rainbowColorThreshold`. -/
theorem rainbowColorThreshold_def {W : Type*} (H : SimpleGraph W) (k : ℕ) :
    rainbowColorThreshold H k = ⨅ N ∈ {N : ℕ | RealizesAllDistributions H k N}, (N : ℕ∞) := rfl

/-- Definitional expansion of `triangleColorThreshold`. -/
theorem triangleColorThreshold_def (k : ℕ) :
    triangleColorThreshold k = rainbowColorThreshold (⊤ : SimpleGraph (Fin 3)) k := rfl

/-- Upper bound characterization for `rainbowColorThreshold`: `g(H, k) ≤ N` if and only if
`RealizesAllDistributions H k N`. -/
theorem rainbowColorThreshold_le_iff {W : Type*} {H : SimpleGraph W} {k N : ℕ} :
    rainbowColorThreshold H k ≤ (N : ℕ∞) ↔ RealizesAllDistributions H k N := by
  refine ⟨fun hle ↦ ?_, fun hN ↦ iInf₂_le N hN⟩
  let S : Set ℕ := {M : ℕ | RealizesAllDistributions H k M}
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : rainbowColorThreshold H k = ⊤ := by
      simp [rainbowColorThreshold, S, hemp]
    rw [htop] at hle
    exact not_le_of_gt (ENat.natCast_lt_top N) hle
  have hmin_le : ((sInf S : ℕ) : ℕ∞) ≤ rainbowColorThreshold H k :=
    le_iInf₂ fun M hM ↦ Nat.cast_le.mpr (Nat.sInf_le hM)
  have hle_coe : sInf S ≤ N := Nat.cast_le.mp (hmin_le.trans hle)
  exact (Nat.sInf_mem hSne).mono hle_coe

/-- `rainbowColorThreshold H k = ⊤` if and only if `RealizesAllDistributions H k N` fails for
every `N : ℕ`. -/
theorem rainbowColorThreshold_eq_top_iff {W : Type*} {H : SimpleGraph W} {k : ℕ} :
    rainbowColorThreshold H k = ⊤ ↔ ∀ N : ℕ, ¬ RealizesAllDistributions H k N := by
  have htop : rainbowColorThreshold H k = ⊤ ↔ ∀ N : ℕ, ¬ rainbowColorThreshold H k ≤ (N : ℕ∞) := by
    refine ⟨fun h N hle ↦ ?_, fun h ↦ ?_⟩
    · rw [h] at hle
      exact not_le_of_gt (ENat.natCast_lt_top N) hle
    · by_contra hne
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hne
      exact h N (le_of_eq hN.symm)
  simpa only [rainbowColorThreshold_le_iff] using htop

/-- Lower bound characterization for `rainbowColorThreshold`: `M ≤ g(H, k)` if and only if
`RealizesAllDistributions H k N` fails for all `N < M`. -/
theorem le_rainbowColorThreshold_iff {W : Type*} {H : SimpleGraph W} {k M : ℕ} :
    (M : ℕ∞) ≤ rainbowColorThreshold H k ↔ ∀ N < M, ¬ RealizesAllDistributions H k N := by
  have hle : (M : ℕ∞) ≤ rainbowColorThreshold H k ↔
      ∀ N < M, ¬ rainbowColorThreshold H k ≤ (N : ℕ∞) := by
    refine ⟨fun h N hNM hleN ↦ ?_, fun h ↦ ?_⟩
    · exact not_lt_of_ge (Nat.cast_le.mp (h.trans hleN)) hNM
    · by_cases htop : rainbowColorThreshold H k = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp htop
        rw [← hK, Nat.cast_le]
        by_contra! hKM
        exact h K hKM (le_of_eq hK.symm)
  simpa only [rainbowColorThreshold_le_iff] using hle

/-- Whenever `rainbowColorThreshold H k ≠ ⊤`, it is attained by a natural number `N` satisfying
`RealizesAllDistributions H k N`. -/
theorem exists_eq_of_rainbowColorThreshold_ne_top {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hne : rainbowColorThreshold H k ≠ ⊤) :
    ∃ N : ℕ, rainbowColorThreshold H k = (N : ℕ∞) ∧ RealizesAllDistributions H k N := by
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hne
  exact ⟨N, hN.symm, rainbowColorThreshold_le_iff.mp (le_of_eq hN.symm)⟩

/-- Monotonicity of `rainbowColorThreshold` in the number of colours: for `1 ≤ k₁ ≤ k₂`,
`g(H, k₁) ≤ g(H, k₂)`. -/
theorem rainbowColorThreshold_mono_colors {W : Type*} (H : SimpleGraph W) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    rainbowColorThreshold H k₁ ≤ rainbowColorThreshold H k₂ := by
  refine le_iInf₂ fun _ hN ↦ rainbowColorThreshold_le_iff.mpr fun n hn e₁ he₁ ↦ ?_
  let e₂ : Fin k₂ → ℕ := fun j ↦ if hj : j.val < k₁ then e₁ ⟨j.val, hj⟩ else 0
  have he₂ : IsNGoodSequence n k₂ e₂ := by
    rw [isNGoodSequence_iff]
    have hsum : ∑ j : Fin k₂, e₂ j = ∑ i : Fin k₁, e₁ i := by
      have hsub :
          ∑ j : Fin k₂, e₂ j = ∑ j ∈ Finset.univ.image (Fin.castLE hle), e₂ j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
        have hnot : ¬ j.val < k₁ := fun hj ↦
          hjnot (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        dsimp only [e₂]
        split_ifs
        rfl
      rw [hsub, Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hle hab]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [e₂]
      split_ifs with hj
      · rfl
      · exact (hj i.isLt).elim
    exact hsum.trans he₁
  obtain ⟨c₂, hc₂_dist, hc₂_rf⟩ := hN n hn e₂ he₂
  have hlt : ∀ edge : (⊤ : SimpleGraph (Fin n)).edgeSet, (c₂ edge).val < k₁ := by
    intro edge
    by_contra hnot
    have hzero : e₂ (c₂ edge) = 0 := by
      dsimp only [e₂]
      split_ifs
      rfl
    have hcard := hc₂_dist (c₂ edge)
    rw [hzero, Finset.card_eq_zero] at hcard
    have hmem : edge ∈ Finset.univ.filter
        fun edge' : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ @id (Fin k₂) (c₂ edge') = c₂ edge :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [hcard] at hmem
    exact Finset.notMem_empty edge hmem
  let proj : Fin k₂ → Fin k₁ := fun j ↦ if hj : j.val < k₁ then ⟨j.val, hj⟩ else ⟨0, hk₁⟩
  let c₁ : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k₁) := c₂.compRight proj
  have hc₁_eq : ∀ edge, c₁ edge = ⟨(c₂ edge).val, hlt edge⟩ := by
    intro edge
    dsimp only [c₁, proj, SimpleGraph.EdgeLabeling.compRight_apply]
    split_ifs with hj
    · rfl
    · exact (hj (hlt edge)).elim
  refine ⟨c₁, fun i ↦ ?_, ?_⟩
  · have hfilt :
        (Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k₁) (c₁ edge) = i) =
        Finset.univ.filter fun edge : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          @id (Fin k₂) (c₂ edge) = Fin.castLE hle i := by
      ext edge
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq, hc₁_eq edge, Fin.ext_iff,
        Fin.val_castLE]
    rw [hfilt, hc₂_dist (Fin.castLE hle i)]
    dsimp only [e₂]
    split_ifs with hj
    · rfl
    · exact (hj i.isLt).elim
  · rw [isRainbowFree_iff] at hc₂_rf ⊢
    intro f hinj
    exact hc₂_rf f fun e₁' e₂' heq ↦ hinj (congrArg proj heq)

/-- Subgraph monotonicity for `rainbowColorThreshold`: if `H₁` embeds as a copy in `H₂`, then
`g(H₂, k) ≤ g(H₁, k)`. -/
theorem rainbowColorThreshold_le_of_copy {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (f : H₁.Copy H₂) (k : ℕ) :
    rainbowColorThreshold H₂ k ≤ rainbowColorThreshold H₁ k :=
  le_iInf₂ fun _ hN ↦ rainbowColorThreshold_le_iff.mpr fun n hn e he ↦
    let ⟨c, hdist, hrf⟩ := hN n hn e he
    ⟨c, hdist, hrf.mono_left f⟩

/-- Subgraph monotonicity for `rainbowColorThreshold`: if `H₁ ≤ H₂`, then
`g(H₂, k) ≤ g(H₁, k)`. -/
theorem rainbowColorThreshold_le_of_le {W : Type*} {H₁ H₂ : SimpleGraph W}
    (hle : H₁ ≤ H₂) (k : ℕ) :
    rainbowColorThreshold H₂ k ≤ rainbowColorThreshold H₁ k :=
  rainbowColorThreshold_le_of_copy (SimpleGraph.Copy.ofLE H₁ H₂ hle) k

end RainbowColorThreshold

/-! ### 5. Non-Vacuity Witnesses and Benchmark Bounds -/

section Witnesses

/-- Non-vacuity witness: `![3, 2, 1]` is a `4`-good sequence realized by a `3`-edge-colouring of
`K_4`. -/
theorem exists_isNGoodSequence_witness :
    IsNGoodSequence 4 3 ![3, 2, 1] ∧
      ∃ c : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin 3), HasColorDistribution c ![3, 2, 1] := by
  have h : IsNGoodSequence 4 3 ![3, 2, 1] := by
    rw [isNGoodSequence_iff]
    decide
  exact ⟨h, exists_coloring_of_isNGoodSequence h⟩

/-- Benchmark bound for triangles with two colours: any `2`-edge-colouring of `K_n` is
rainbow-$K_3$-free by pigeonhole, so `triangleColorThreshold 2 ≤ 1`. -/
theorem triangleColorThreshold_two_le_one : triangleColorThreshold 2 ≤ 1 := by
  rw [triangleColorThreshold_def]
  change rainbowColorThreshold (⊤ : SimpleGraph (Fin 3)) 2 ≤ ((1 : ℕ) : ℕ∞)
  rw [rainbowColorThreshold_le_iff]
  intro n _ e he
  obtain ⟨c, hdist⟩ := exists_coloring_of_isNGoodSequence he
  refine ⟨c, hdist, ?_⟩
  rw [isRainbowFree_def, ← SimpleGraph.rainbowCliqueFree_def]
  exact SimpleGraph.rainbowCliqueFree_of_card_lt_choose (by decide)

/-- Benchmark values of `posDegeneracy` on `K_3` and the edgeless graph on `Fin 3`. -/
theorem posDegeneracy_witnesses :
    posDegeneracy (⊤ : SimpleGraph (Fin 3)) = 2 ∧
      posDegeneracy (⊥ : SimpleGraph (Fin 3)) = 1 := by
  rw [posDegeneracy_def, posDegeneracy_def, SimpleGraph.degeneracy_top_of_finite,
    SimpleGraph.degeneracy_bot, Nat.card_fin]
  decide

end Witnesses

end Papers.arxiv_2309_05606
