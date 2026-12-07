module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v2),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import TauCeti.Data.Finset.Basic

/-!
# Graph Codes and the Odd-Color-Class Variant of the Erdős–Gyárfás Problem

This module defines the graph-code extremal quantities $D_{\mathcal{H}}(n)$ and
$d_{\mathcal{H}}(n)$ together with the odd-color-class edge-coloring invariant $f(n, H)$
introduced in Section 1 of Ge, Xu, and Zhang (`arXiv:2306.14682v2`), proves Alon's parity
reduction lower-bounding $d_H(n)$ by $2^{-f(n, H)}$ for any nonempty-edge graph $H$, and states
the two open conjectures from Section 1 (Gowers's clique-difference conjecture and the
subpolynomial upper bound conjecture for $f(n, K_p)$ when $p \equiv 0, 1 \pmod 4$).

## Main declarations

- `Papers.«arxiv-2306.14682».IsGraphCode`, `Papers.«arxiv-2306.14682».IsGraphCopy`,
  `Papers.«arxiv-2306.14682».graphCodeExtremal`, `Papers.«arxiv-2306.14682».graphCodeDensity`,
  `Papers.«arxiv-2306.14682».graphCodeDensity_isGraphCopy_le_half`: $\mathcal{H}$-codes under
  graph symmetric difference, padded graph-copy predicates, extremal size and density, and the
  non-vacuity upper bound $d_H(n) \le 1/2$ for $n \ge |V(H)|$.
- `Papers.«arxiv-2306.14682».GowersCliqueDiffConjecture`: Gowers's conjecture on dense graph
  families avoiding clique differences.
- `Papers.«arxiv-2306.14682».colorClassEdgeCount`,
  `Papers.«arxiv-2306.14682».HasOddColorClassFor`,
  `Papers.«arxiv-2306.14682».oddColorRamseyNumber`: edge colorings of $K_V$ in which every
  subgraph copy of $H$ intersects some color class in an odd number of edges, and the minimum
  color count $f(n, H)$.
- `Papers.«arxiv-2306.14682».inv_two_pow_oddColorRamseyNumber_le_graphCodeDensity`: Alon's
  parity-fiber reduction $2^{-f(n, H)} \le d_H(n)$.
- `Papers.«arxiv-2306.14682».CliqueOddColorSubpolynomialConjecture`: the conjecture that
  $f(n, K_p) = n^{o(1)}$ for every $p \ge 4$ with $p \equiv 0, 1 \pmod 4$.

## Source correspondence

- `main.tex` (`arXiv:2306.14682v2`, Section 1):
  $\mathcal{H}$-codes, $D_{\mathcal{H}}(n)$, $d_{\mathcal{H}}(n)$, Conjecture 1,
  `ques:main` ($f(n, H)$), Alon's graph-code parity connection, and Conjecture 2 (`conj:cliques`).
-/

public section

namespace Papers.arxiv_2306_14682

open Finset SimpleGraph

/-! ### Graph codes and Gowers's conjecture -/

section GraphCodes

/-- A finite family $\mathcal{F}$ of simple graphs on `Fin n` is an **$\mathcal{H}$-code** if
no two distinct graphs $G_1, G_2 \in \mathcal{F}$ have symmetric difference $G_1 \triangle G_2$
isomorphic to a graph in $\mathcal{H}$. -/
def IsGraphCode {n : ℕ} (H : SimpleGraph (Fin n) → Prop)
    (F : Finset (SimpleGraph (Fin n))) : Prop :=
  ∀ G₁ ∈ F, ∀ G₂ ∈ F, G₁ ≠ G₂ → ∀ G : SimpleGraph (Fin n), H G → IsEmpty (symmDiff G₁ G₂ ≃g G)

/-- Definitional unfolding of `IsGraphCode`. -/
lemma isGraphCode_def {n : ℕ} (H : SimpleGraph (Fin n) → Prop)
    (F : Finset (SimpleGraph (Fin n))) :
    IsGraphCode H F =
      (∀ G₁ ∈ F, ∀ G₂ ∈ F, G₁ ≠ G₂ →
        ∀ G : SimpleGraph (Fin n), H G → IsEmpty (symmDiff G₁ G₂ ≃g G)) := by
  unfold IsGraphCode
  rfl

/-- Characterization of `IsGraphCode`. -/
theorem isGraphCode_iff {n : ℕ} {H : SimpleGraph (Fin n) → Prop}
    {F : Finset (SimpleGraph (Fin n))} :
    IsGraphCode H F ↔
      ∀ G₁ ∈ F, ∀ G₂ ∈ F, G₁ ≠ G₂ →
        ∀ G : SimpleGraph (Fin n), H G → IsEmpty (symmDiff G₁ G₂ ≃g G) := by
  unfold IsGraphCode
  rfl

/-- The empty family of graphs on `Fin n` is trivially an $\mathcal{H}$-code. -/
theorem isGraphCode_empty {n : ℕ} (H : SimpleGraph (Fin n) → Prop) :
    IsGraphCode H ∅ := by
  intro G₁ h1
  exact absurd h1 (Finset.notMem_empty G₁)

/-- The maximum cardinality $D_{\mathcal{H}}(n)$ of an $\mathcal{H}$-code on `Fin n`. -/
noncomputable def graphCodeExtremal (n : ℕ) (H : SimpleGraph (Fin n) → Prop) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (SimpleGraph (Fin n)), IsGraphCode H F ∧ F.card = k}

/-- Definitional unfolding of `graphCodeExtremal`. -/
lemma graphCodeExtremal_def (n : ℕ) (H : SimpleGraph (Fin n) → Prop) :
    graphCodeExtremal n H =
      sSup {k : ℕ | ∃ F : Finset (SimpleGraph (Fin n)), IsGraphCode H F ∧ F.card = k} := by
  unfold graphCodeExtremal
  rfl

/-- The maximum density $d_{\mathcal{H}}(n) = D_{\mathcal{H}}(n) / 2^{\binom{n}{2}}$ of an
$\mathcal{H}$-code on `Fin n`. -/
noncomputable def graphCodeDensity (n : ℕ) (H : SimpleGraph (Fin n) → Prop) : ℝ :=
  (graphCodeExtremal n H : ℝ) / (2 : ℝ) ^ (n.choose 2)

/-- Definitional unfolding of `graphCodeDensity`. -/
lemma graphCodeDensity_def (n : ℕ) (H : SimpleGraph (Fin n) → Prop) :
    graphCodeDensity n H = (graphCodeExtremal n H : ℝ) / (2 : ℝ) ^ (n.choose 2) := by
  unfold graphCodeDensity
  rfl

/-- Every $\mathcal{H}$-code on `Fin n` has cardinality at most `graphCodeExtremal n H`. -/
theorem card_le_graphCodeExtremal {n : ℕ} {H : SimpleGraph (Fin n) → Prop}
    {F : Finset (SimpleGraph (Fin n))} (hF : IsGraphCode H F) :
    F.card ≤ graphCodeExtremal n H := by
  classical
  refine le_csSup ?_ ⟨F, hF, rfl⟩
  refine ⟨Fintype.card (SimpleGraph (Fin n)), ?_⟩
  rintro k ⟨F', _, rfl⟩
  exact F'.card_le_univ

/-- A simple graph `G` on `Fin n` is a **copy of `H`** (padded with `n - |W|` isolated
vertices) if there is an injection `φ : W ↪ Fin n` whose edge image is precisely the edge set
of `G`. Every vertex outside `Set.range φ` is isolated in `G`, and when `n = |W|` this reduces
to graph isomorphism `G ≃g H`. -/
def IsGraphCopy {n : ℕ} {W : Type*} (H : SimpleGraph W) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ φ : W ↪ Fin n, ∀ x y : Fin n, G.Adj x y ↔ ∃ u v : W, H.Adj u v ∧ φ u = x ∧ φ v = y

/-- Being a padded copy of `H` is invariant under graph isomorphism on `Fin n`. -/
theorem IsGraphCopy.of_iso {n : ℕ} {W : Type*} {H : SimpleGraph W}
    {G₁ G₂ : SimpleGraph (Fin n)} (h : IsGraphCopy H G₁) (iso : G₁ ≃g G₂) :
    IsGraphCopy H G₂ := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.trans iso.toEquiv.toEmbedding, fun x y ↦ ?_⟩
  have h1 : G₂.Adj x y ↔ G₁.Adj (iso.symm x) (iso.symm y) := by
    simpa using (iso.symm.map_rel_iff (a := x) (b := y)).symm
  rw [h1, hφ]
  constructor
  · rintro ⟨u, v, huv, hu, hv⟩
    refine ⟨u, v, huv, ?_, ?_⟩
    · simpa [Function.Embedding.trans_apply] using congrArg iso hu
    · simpa [Function.Embedding.trans_apply] using congrArg iso hv
  · rintro ⟨u, v, huv, hu, hv⟩
    refine ⟨u, v, huv, ?_, ?_⟩
    · simpa [Function.Embedding.trans_apply] using congrArg iso.symm hu
    · simpa [Function.Embedding.trans_apply] using congrArg iso.symm hv

/-- An `IsGraphCopy H`-code is equivalently a family of graphs on `Fin n` no two distinct members
of which have symmetric difference forming a copy of `H`. -/
theorem isGraphCode_isGraphCopy_iff {n : ℕ} {W : Type*} {H : SimpleGraph W}
    {F : Finset (SimpleGraph (Fin n))} :
    IsGraphCode (IsGraphCopy H) F ↔
      ∀ G₁ ∈ F, ∀ G₂ ∈ F, G₁ ≠ G₂ → ¬ IsGraphCopy H (symmDiff G₁ G₂) := by
  rw [isGraphCode_iff]
  constructor
  · intro h G₁ h1 G₂ h2 hne hcopy
    exact (h G₁ h1 G₂ h2 hne _ hcopy).false SimpleGraph.Iso.refl
  · intro h G₁ h1 G₂ h2 hne G hG
    exact ⟨fun iso ↦ h G₁ h1 G₂ h2 hne (hG.of_iso iso.symm)⟩

/-- When `|W| = n`, a graph `G` on `Fin n` is a padded copy of `H` if and only if `G ≃g H`. -/
theorem isGraphCopy_iff_nonempty_iso {n : ℕ} {W : Type*} [Fintype W]
    (hcard : Fintype.card W = n) (H : SimpleGraph W) (G : SimpleGraph (Fin n)) :
    IsGraphCopy H G ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨φ.injective, by rw [hcard, Fintype.card_fin]⟩
    let e : W ≃ Fin n := Equiv.ofBijective φ hbij
    refine ⟨SimpleGraph.Iso.symm
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ by
          rw [hφ]
          constructor
          · rintro ⟨u', v', huv', hu, hv⟩
            have hu' : u' = u := φ.injective hu
            have hv' : v' = v := φ.injective hv
            rwa [← hu', ← hv']
          · intro huv
            exact ⟨u, v, huv, rfl, rfl⟩ }⟩
  · rintro ⟨iso⟩
    refine ⟨iso.symm.toEquiv.toEmbedding, fun x y ↦ ?_⟩
    constructor
    · intro hxy
      exact ⟨iso x, iso y, iso.map_rel_iff.mpr hxy, by simp, by simp⟩
    · rintro ⟨u, v, huv, rfl, rfl⟩
      exact iso.symm.map_rel_iff.mpr huv

/-- Non-vacuity of `IsGraphCopy H`: whenever `H` has at least one edge and `|W| ≤ n`, there
exists a nonempty padded copy of `H` on `Fin n`. -/
theorem exists_isGraphCopy_ne_bot {n : ℕ} {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hH : H.edgeSet.Nonempty) (hn : Fintype.card W ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsGraphCopy H G ∧ G ≠ ⊥ := by
  let φ : W ↪ Fin n := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb hn)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ ∃ u v : W, H.Adj u v ∧ φ u = x ∧ φ v = y
      symm := ⟨fun _ _ ⟨u, v, huv, hx, hy⟩ ↦ ⟨v, u, huv.symm, hy, hx⟩⟩
      loopless := ⟨fun _ ⟨u, v, huv, hx, hy⟩ ↦
        H.ne_of_adj huv (φ.injective (hx.trans hy.symm))⟩ }
  refine ⟨G, ⟨φ, fun _ _ ↦ Iff.rfl⟩, ?_⟩
  intro hbot
  obtain ⟨e, he⟩ := hH
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hadj : G.Adj (φ u) (φ v) := ⟨u, v, he, rfl, rfl⟩
    rw [hbot] at hadj
    exact hadj

private def graphOfEdgeBool {n : ℕ} (b : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ huv : u ≠ v, b ⟨s(u, v), huv⟩ = true
  symm := ⟨fun u v ⟨huv, hb⟩ ↦ by
    refine ⟨huv.symm, ?_⟩
    have hswap : (⟨s(v, u), huv.symm⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) = ⟨s(u, v), huv⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [hswap]
    exact hb⟩
  loopless := ⟨fun u ⟨huu, _⟩ ↦ huu rfl⟩

private noncomputable def edgeBoolOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).edgeSet → Bool := by
  classical
  exact fun e ↦ decide (e.1 ∈ G.edgeSet)

private noncomputable def edgeBoolEquivGraph {n : ℕ} :
    ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) ≃ SimpleGraph (Fin n) where
  toFun := graphOfEdgeBool
  invFun := edgeBoolOfGraph
  left_inv b := by
    classical
    funext ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : u ≠ v := he
      change decide ((graphOfEdgeBool b).Adj u v) = b ⟨s(u, v), he⟩
      simp only [graphOfEdgeBool]
      cases hb : b ⟨s(u, v), he⟩
      · simp [hb]
      · simp [huv, hb]
  right_inv G := by
    classical
    ext u v
    change (∃ huv : u ≠ v, decide (G.Adj u v) = true) ↔ G.Adj u v
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

private lemma card_simpleGraph_fin (n : ℕ) [Fintype (SimpleGraph (Fin n))] :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ (n.choose 2) := by
  classical
  rw [← Fintype.card_congr (@edgeBoolEquivGraph n), Fintype.card_fun, Fintype.card_bool,
    ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Anti-collapse upper bound on extremal code size: whenever `H` has at least one edge and
`|W| ≤ n`, every `IsGraphCopy H`-code on `Fin n` has size at most `2 ^ (n.choose 2) / 2`. -/
theorem two_mul_graphCodeExtremal_le {n : ℕ} {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hH : H.edgeSet.Nonempty) (hn : Fintype.card W ≤ n) :
    2 * graphCodeExtremal n (IsGraphCopy H) ≤ 2 ^ (n.choose 2) := by
  classical
  obtain ⟨G₀, hG₀_copy, hG₀_ne⟩ := exists_isGraphCopy_ne_bot H hH hn
  let S : Set ℕ :=
    {k : ℕ | ∃ F : Finset (SimpleGraph (Fin n)), IsGraphCode (IsGraphCopy H) F ∧ F.card = k}
  have hne : S.Nonempty := ⟨0, ∅, isGraphCode_empty _, Finset.card_empty⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card (SimpleGraph (Fin n)), ?_⟩
    rintro k ⟨F, _, rfl⟩
    exact F.card_le_univ
  obtain ⟨F, hF_code, hF_card⟩ := Nat.sSup_mem hne hbdd
  have hcode := isGraphCode_isGraphCopy_iff.mp hF_code
  let shift : SimpleGraph (Fin n) → SimpleGraph (Fin n) := fun G ↦ symmDiff G G₀
  have hshift_inj : Function.Injective shift := by
    intro G₁ G₂ h
    have h1 : symmDiff (symmDiff G₁ G₀) G₀ = symmDiff (symmDiff G₂ G₀) G₀ :=
      congrArg (fun G ↦ symmDiff G G₀) h
    simpa [symmDiff_symmDiff_cancel_right] using h1
  have hdisj : Disjoint F (F.image shift) := by
    rw [Finset.disjoint_left]
    intro G₁ hG₁ hG₁_im
    obtain ⟨G₂, hG₂, hG₂_eq⟩ := Finset.mem_image.mp hG₁_im
    have hsd : symmDiff G₁ G₂ = G₀ := by
      rw [← hG₂_eq, symmDiff_comm, symmDiff_symmDiff_cancel_left]
    have hne12 : G₁ ≠ G₂ := by
      intro heq
      rw [heq, symmDiff_self] at hsd
      exact hG₀_ne hsd.symm
    exact hcode G₁ hG₁ G₂ hG₂ hne12 (hsd ▸ hG₀_copy)
  have hle : 2 * F.card ≤ Fintype.card (SimpleGraph (Fin n)) := by
    calc
      2 * F.card = F.card + F.card := by omega
      _ = F.card + (F.image shift).card := by rw [Finset.card_image_of_injective F hshift_inj]
      _ = (F ∪ F.image shift).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card (SimpleGraph (Fin n)) := Finset.card_le_univ _
  rw [graphCodeExtremal_def, ← hF_card, ← card_simpleGraph_fin n]
  exact hle

/-- Anti-collapse density upper bound: whenever `H` has at least one edge and `|W| ≤ n`,
the extremal `IsGraphCopy H`-code density satisfies `d_H(n) ≤ 1 / 2`. -/
theorem graphCodeDensity_isGraphCopy_le_half {n : ℕ} {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hH : H.edgeSet.Nonempty) (hn : Fintype.card W ≤ n) :
    graphCodeDensity n (IsGraphCopy H) ≤ (1 : ℝ) / 2 := by
  have hnat := two_mul_graphCodeExtremal_le H hH hn
  have hreal : (2 : ℝ) * (graphCodeExtremal n (IsGraphCopy H) : ℝ) ≤ (2 : ℝ) ^ (n.choose 2) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n.choose 2) := by positivity
  rw [graphCodeDensity_def, div_le_div_iff₀ hpos (by positivity : (0 : ℝ) < 2)]
  linarith

/-- **Gowers's conjecture (2009)**: for every $\delta > 0$, there exists $n$ such that any family
of at least $\delta \cdot 2^{\binom{n}{2}}$ graphs on `Fin n` contains two distinct graphs
$G \le H$ whose edge difference $H \setminus G$ is a clique. -/
def GowersCliqueDiffConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ F : Finset (SimpleGraph (Fin n)),
    δ * (2 : ℝ) ^ (n.choose 2) ≤ (F.card : ℝ) →
      ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ G ≤ H ∧
        ∃ S : Finset (Fin n), ∀ u v : Fin n, (H \ G).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v

/-- Definitional unfolding of `GowersCliqueDiffConjecture`. -/
lemma gowersCliqueDiffConjecture_def :
    GowersCliqueDiffConjecture =
      (∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ F : Finset (SimpleGraph (Fin n)),
        δ * (2 : ℝ) ^ (n.choose 2) ≤ (F.card : ℝ) →
          ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ G ≤ H ∧
            ∃ S : Finset (Fin n), ∀ u v : Fin n, (H \ G).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v) := by
  unfold GowersCliqueDiffConjecture
  rfl

/-- Characterization of `GowersCliqueDiffConjecture`. -/
theorem gowersCliqueDiffConjecture_iff :
    GowersCliqueDiffConjecture ↔
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ F : Finset (SimpleGraph (Fin n)),
        δ * (2 : ℝ) ^ (n.choose 2) ≤ (F.card : ℝ) →
          ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ G ≤ H ∧
            ∃ S : Finset (Fin n), ∀ u v : Fin n, (H \ G).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  unfold GowersCliqueDiffConjecture
  rfl

end GraphCodes

/-! ### Odd-color-class edge colorings and $f(n, H)$ -/

section OddColorClass

/-- The number of edges of the subgraph copy $\varphi(H)$ in $K_V$ that receive color $\kappa$
under the edge coloring $C : \mathrm{TopEdgeLabeling}\;V\;K$. -/
noncomputable def colorClassEdgeCount {V W K : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (C : TopEdgeLabeling V K) (φ : H →g (⊤ : SimpleGraph V)) (κ : K) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : H.edgeSet ↦ C (φ.mapEdgeSet e) = κ)).card

/-- Definitional unfolding of `colorClassEdgeCount`. -/
lemma colorClassEdgeCount_def {V W K : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (C : TopEdgeLabeling V K) (φ : H →g (⊤ : SimpleGraph V)) (κ : K) :
    colorClassEdgeCount H C φ κ =
      (@Finset.filter H.edgeSet (fun e ↦ C (φ.mapEdgeSet e) = κ)
        (Classical.decPred _) Finset.univ).card := by
  unfold colorClassEdgeCount
  rfl

/-- An edge coloring $C$ of $K_V$ is **odd-intersecting for $H$** if every copy of $H$ in $K_V$
(given by an injective graph homomorphism $\varphi : H \to_g K_V$) intersects at least one color
class in an odd number of edges. -/
def HasOddColorClassFor {V W K : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (C : TopEdgeLabeling V K) : Prop :=
  ∀ φ : H →g (⊤ : SimpleGraph V), Function.Injective φ →
    ∃ κ : K, Odd (colorClassEdgeCount H C φ κ)

/-- Definitional unfolding of `HasOddColorClassFor`. -/
lemma hasOddColorClassFor_def {V W K : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (C : TopEdgeLabeling V K) :
    HasOddColorClassFor H C =
      (∀ φ : H →g (⊤ : SimpleGraph V), Function.Injective φ →
        ∃ κ : K, Odd (colorClassEdgeCount H C φ κ)) := by
  unfold HasOddColorClassFor
  rfl

/-- Characterization of `HasOddColorClassFor`. -/
theorem hasOddColorClassFor_iff {V W K : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {C : TopEdgeLabeling V K} :
    HasOddColorClassFor H C ↔
      ∀ φ : H →g (⊤ : SimpleGraph V), Function.Injective φ →
        ∃ κ : K, Odd (colorClassEdgeCount H C φ κ) := by
  unfold HasOddColorClassFor
  rfl

/-- Pulling back an odd-intersecting coloring along a complete-graph embedding
$f : K_{V'} \hookrightarrow_g K_V$ preserves `HasOddColorClassFor H`. -/
theorem HasOddColorClassFor.pullback {V V' W K : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {C : TopEdgeLabeling V K}
    (hC : HasOddColorClassFor H C) (f : (⊤ : SimpleGraph V') ↪g (⊤ : SimpleGraph V)) :
    HasOddColorClassFor H (EdgeLabeling.pullback C f.toHom) := by
  intro φ hφ
  obtain ⟨κ, hκ⟩ := hC (f.toHom.comp φ) (f.injective.comp hφ)
  refine ⟨κ, ?_⟩
  have heq : colorClassEdgeCount H (EdgeLabeling.pullback C f.toHom) φ κ =
      colorClassEdgeCount H C (f.toHom.comp φ) κ := by
    classical
    simp only [colorClassEdgeCount_def]
    congr 1
    ext ⟨e, he⟩
    induction e using Sym2.inductionOn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rwa [heq]

/-- Post-composing colors with an injective map $g : K \to K'$ preserves `HasOddColorClassFor H`. -/
theorem HasOddColorClassFor.compRight_of_injective {V W K K' : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {C : TopEdgeLabeling V K}
    (hC : HasOddColorClassFor H C) {g : K → K'} (hg : Function.Injective g) :
    HasOddColorClassFor H (EdgeLabeling.compRight C g) := by
  intro φ hφ
  obtain ⟨κ, hκ⟩ := hC φ hφ
  refine ⟨g κ, ?_⟩
  have heq : colorClassEdgeCount H (EdgeLabeling.compRight C g) φ (g κ) =
      colorClassEdgeCount H C φ κ := by
    classical
    simp only [colorClassEdgeCount_def, EdgeLabeling.compRight_apply]
    congr 1
    ext e
    simp [hg.eq_iff]
  rwa [heq]

/-- An injective coloring of all edges of $K_V$ satisfies `HasOddColorClassFor H` for every graph
$H$ with at least one edge, because every color appearing in $\varphi(H)$ appears once. -/
theorem HasOddColorClassFor.of_injective {V W K : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty)
    {C : TopEdgeLabeling V K} (hC : Function.Injective C) :
    HasOddColorClassFor H C := by
  classical
  intro φ hφ
  obtain ⟨e₀, he₀⟩ := hH
  let e₀' : H.edgeSet := ⟨e₀, he₀⟩
  refine ⟨C (φ.mapEdgeSet e₀'), ?_⟩
  have hsingleton :
      @Finset.filter H.edgeSet (fun e ↦ C (φ.mapEdgeSet e) = C (φ.mapEdgeSet e₀'))
        (Classical.decPred _) Finset.univ = {e₀'} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hmap : (φ.mapEdgeSet ⟨e, he⟩).1 = (φ.mapEdgeSet e₀').1 :=
      congrArg Subtype.val (hC heq)
    induction e using Sym2.inductionOn with
    | hf u v =>
      rcases e₀' with ⟨e₀, he₀⟩
      induction e₀ using Sym2.inductionOn with
      | hf u₀ v₀ =>
        change s(φ u, φ v) = s(φ u₀, φ v₀) at hmap
        rw [Sym2.eq_iff] at hmap
        apply Subtype.ext
        rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [hφ h1, hφ h2]
        · simp [hφ h1, hφ h2, Sym2.eq_swap]
  rw [colorClassEdgeCount_def, hsingleton, Finset.card_singleton]
  exact odd_one

/-- For every finite vertex set $V$ and every graph $H$ with at least one edge, there exists $t$
and an odd-intersecting coloring of $K_V$ into `Fin t`. -/
theorem exists_topEdgeLabeling_hasOddColorClassFor (V : Type*) [Finite V]
    {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH : H.edgeSet.Nonempty) :
    ∃ t : ℕ, ∃ C : TopEdgeLabeling V (Fin t), HasOddColorClassFor H C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let eEquiv : (⊤ : SimpleGraph V).edgeSet ≃ Fin ((Fintype.card V).choose 2) :=
    Fintype.equivFinOfCardEq (by
      rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two])
  exact ⟨(Fintype.card V).choose 2, ⇑eEquiv, HasOddColorClassFor.of_injective hH eEquiv.injective⟩

/-- The generalized Erdős–Gyárfás odd-color-class number $f(n, H)$: the minimum number of colors
$t$ in an edge coloring of $K_n$ such that every copy of $H$ intersects at least one color class
in an odd number of edges (totalized to `0` if $H$ has no edges). -/
noncomputable def oddColorRamseyNumber (n : ℕ) {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : ℕ := by
  classical
  exact if hH : H.edgeSet.Nonempty then
    Nat.find (exists_topEdgeLabeling_hasOddColorClassFor (Fin n) H hH)
  else 0

/-- For every graph $H$ with at least one edge, there exists an edge coloring of $K_n$ using
`oddColorRamseyNumber n H` colors that is odd-intersecting for $H$. -/
theorem oddColorRamseyNumber_spec (n : ℕ) {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty) :
    ∃ C : TopEdgeLabeling (Fin n) (Fin (oddColorRamseyNumber n H)), HasOddColorClassFor H C := by
  classical
  unfold oddColorRamseyNumber
  rw [dite_eq_left]
  · exact Nat.find_spec (exists_topEdgeLabeling_hasOddColorClassFor (Fin n) H hH)
  · exact hH

/-- Upper bound criterion: if any finite vertex set $V$ of cardinality $n$ admits an
odd-intersecting coloring for $H$ into any finite color type $K$, then
`oddColorRamseyNumber n H ≤ Fintype.card K`. -/
theorem oddColorRamseyNumber_le_of_exists {n : ℕ} {V W K : Type*}
    [Fintype V] [Fintype W] [Fintype K]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty)
    (hV : Fintype.card V = n) {C : TopEdgeLabeling V K} (hC : HasOddColorClassFor H C) :
    oddColorRamseyNumber n H ≤ Fintype.card K := by
  classical
  let eV : Fin n ≃ V := (Fintype.equivFinOfCardEq hV).symm
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let fEmb : (⊤ : SimpleGraph (Fin n)) ↪g (⊤ : SimpleGraph V) :=
    (SimpleGraph.Iso.completeGraph eV).toEmbedding
  have hC' : HasOddColorClassFor H
      (EdgeLabeling.compRight (EdgeLabeling.pullback C fEmb.toHom) eK) :=
    (hC.pullback fEmb).compRight_of_injective eK.injective
  unfold oddColorRamseyNumber
  rw [dite_eq_left]
  · exact Nat.find_min' (exists_topEdgeLabeling_hasOddColorClassFor (Fin n) H hH) ⟨_, hC'⟩
  · exact hH

/-- Trivial upper bound: $f(n, H) \le \binom{n}{2}$ whenever $H$ has at least one edge. -/
theorem oddColorRamseyNumber_le_choose_two (n : ℕ) {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty) :
    oddColorRamseyNumber n H ≤ n.choose 2 := by
  classical
  let eEquiv : (⊤ : SimpleGraph (Fin n)).edgeSet ≃ Fin (n.choose 2) :=
    Fintype.equivFinOfCardEq (by
      rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
  have hle := oddColorRamseyNumber_le_of_exists hH (Fintype.card_fin n)
    (HasOddColorClassFor.of_injective hH eEquiv.injective)
  simpa using hle

/-- Monotonicity of $f(n, H)$ in the host clique size $n$: if $n \le m$, then
$f(n, H) \le f(m, H)$. -/
theorem oddColorRamseyNumber_mono {n m : ℕ} (hnm : n ≤ m) {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty) :
    oddColorRamseyNumber n H ≤ oddColorRamseyNumber m H := by
  obtain ⟨C, hC⟩ := oddColorRamseyNumber_spec m H hH
  let emb : (⊤ : SimpleGraph (Fin n)) ↪g (⊤ : SimpleGraph (Fin m)) :=
    SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hnm)
  have hle := oddColorRamseyNumber_le_of_exists hH (Fintype.card_fin n) (hC.pullback emb)
  simpa using hle

/-- Lower bound criterion: if no $t$-coloring of $K_n$ is odd-intersecting for $H$ for any
$t < k$, then $k \le f(n, H)$. -/
theorem le_oddColorRamseyNumber_of_forall {n k : ℕ} {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.edgeSet.Nonempty)
    (hfor : ∀ t < k, ∀ C : TopEdgeLabeling (Fin n) (Fin t), ¬ HasOddColorClassFor H C) :
    k ≤ oddColorRamseyNumber n H := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := oddColorRamseyNumber_spec n H hH
  exact hfor (oddColorRamseyNumber n H) hlt C hC

/-- Non-vacuity benchmark: $f(4, K_4) \ge 2$, since any $1$-coloring of $K_4$ assigns all $6$
edges the same color and $6$ is even. -/
theorem two_le_oddColorRamseyNumber_k4 :
    2 ≤ oddColorRamseyNumber 4 (⊤ : SimpleGraph (Fin 4)) := by
  have hH : (⊤ : SimpleGraph (Fin 4)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  let idHom : (⊤ : SimpleGraph (Fin 4)) →g (⊤ : SimpleGraph (Fin 4)) := SimpleGraph.Hom.id
  refine le_oddColorRamseyNumber_of_forall _ hH fun t ht C hC ↦ ?_
  interval_cases t
  · obtain ⟨κ, _⟩ := hC idHom Function.injective_id
    exact Fin.elim0 κ
  · obtain ⟨κ, hκ⟩ := hC idHom Function.injective_id
    have hcount : colorClassEdgeCount (⊤ : SimpleGraph (Fin 4)) C idHom κ = 6 := by
      classical
      simp only [colorClassEdgeCount_def]
      have hfilt : @Finset.filter (⊤ : SimpleGraph (Fin 4)).edgeSet
          (fun e ↦ C (idHom.mapEdgeSet e) = κ)
          (Classical.decPred _) Finset.univ = Finset.univ := by
        ext e
        simp [Subsingleton.elim (C _) κ]
      rw [hfilt, Finset.card_univ, ← edgeFinset_card,
        card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    rw [hcount] at hκ
    revert hκ
    decide

/-- Non-vacuity benchmark: $f(5, K_5) \ge 2$, since any $1$-coloring of $K_5$ assigns all $10$
edges the same color and $10$ is even. -/
theorem two_le_oddColorRamseyNumber_k5 :
    2 ≤ oddColorRamseyNumber 5 (⊤ : SimpleGraph (Fin 5)) := by
  have hH : (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  let idHom : (⊤ : SimpleGraph (Fin 5)) →g (⊤ : SimpleGraph (Fin 5)) := SimpleGraph.Hom.id
  refine le_oddColorRamseyNumber_of_forall _ hH fun t ht C hC ↦ ?_
  interval_cases t
  · obtain ⟨κ, _⟩ := hC idHom Function.injective_id
    exact Fin.elim0 κ
  · obtain ⟨κ, hκ⟩ := hC idHom Function.injective_id
    have hcount : colorClassEdgeCount (⊤ : SimpleGraph (Fin 5)) C idHom κ = 10 := by
      classical
      simp only [colorClassEdgeCount_def]
      have hfilt : @Finset.filter (⊤ : SimpleGraph (Fin 5)).edgeSet
          (fun e ↦ C (idHom.mapEdgeSet e) = κ)
          (Classical.decPred _) Finset.univ = Finset.univ := by
        ext e
        simp [Subsingleton.elim (C _) κ]
      rw [hfilt, Finset.card_univ, ← edgeFinset_card,
        card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    rw [hcount] at hκ
    revert hκ
    decide

/-! ### Alon's parity reduction from odd-color-class colorings to graph codes -/

private lemma graphOfEdgeBool_injective {n : ℕ} :
    Function.Injective (@graphOfEdgeBool n) :=
  (@edgeBoolEquivGraph n).injective

private lemma symmDiff_graphOfEdgeBool_adj {n : ℕ}
    (b₁ b₂ : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) {u v : Fin n} (huv : u ≠ v) :
    (symmDiff (graphOfEdgeBool b₁) (graphOfEdgeBool b₂)).Adj u v ↔
      b₁ ⟨s(u, v), huv⟩ ≠ b₂ ⟨s(u, v), huv⟩ := by
  rw [_root_.symmDiff_def]
  simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, graphOfEdgeBool]
  constructor
  · rintro (⟨⟨_, h1⟩, hnot2⟩ | ⟨⟨_, h2⟩, hnot1⟩)
    · exact fun heq ↦ hnot2 ⟨huv, heq ▸ h1⟩
    · exact fun heq ↦ hnot1 ⟨huv, heq.symm ▸ h2⟩
  · intro hne
    cases hb₁ : b₁ ⟨s(u, v), huv⟩
    · cases hb₂ : b₂ ⟨s(u, v), huv⟩
      · exact absurd (hb₁.trans hb₂.symm) hne
      · exact Or.inr ⟨⟨huv, hb₂⟩, fun ⟨_, h1⟩ ↦ by simp [hb₁] at h1⟩
    · cases hb₂ : b₂ ⟨s(u, v), huv⟩
      · exact Or.inl ⟨⟨huv, hb₁⟩, fun ⟨_, h2⟩ ↦ by simp [hb₂] at h2⟩
      · exact absurd (hb₁.trans hb₂.symm) hne

private noncomputable def edgeParitySig {n t : ℕ} (C : TopEdgeLabeling (Fin n) (Fin t))
    (b : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) : Fin t → Bool := by
  classical
  exact fun κ ↦ decide (Odd ((Finset.univ.filter (fun e ↦ b e = true ∧ C e = κ)).card))

private lemma isGraphCode_parityFiber {n t : ℕ} {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {C : TopEdgeLabeling (Fin n) (Fin t)} (hC : HasOddColorClassFor H C)
    (p : Fin t → Bool) :
    IsGraphCode (IsGraphCopy H)
      ((Finset.univ.filter (fun b : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool ↦
        edgeParitySig C b = p)).map
        ⟨graphOfEdgeBool, graphOfEdgeBool_injective⟩) := by
  intro G₁ hG₁ G₂ hG₂ _ G hG
  refine ⟨fun isoSG ↦ ?_⟩
  obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_map.mp hG₁
  obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_map.mp hG₂
  have hp₁ : edgeParitySig C b₁ = p := (Finset.mem_filter.mp hb₁).2
  have hp₂ : edgeParitySig C b₂ = p := (Finset.mem_filter.mp hb₂).2
  have hsig : edgeParitySig C b₁ = edgeParitySig C b₂ := hp₁.trans hp₂.symm
  have hcopy : IsGraphCopy H (symmDiff (graphOfEdgeBool b₁) (graphOfEdgeBool b₂)) :=
    hG.of_iso isoSG.symm
  obtain ⟨emb, hemb⟩ := hcopy
  let φ : H →g (⊤ : SimpleGraph (Fin n)) :=
    { toFun := emb
      map_rel' := fun hadj ↦ emb.injective.ne (H.ne_of_adj hadj) }
  obtain ⟨κ, hκ_odd⟩ := hC φ emb.injective
  classical
  let E₁ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
    Finset.univ.filter (fun e ↦ b₁ e = true ∧ C e = κ)
  let E₂ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet :=
    Finset.univ.filter (fun e ↦ b₂ e = true ∧ C e = κ)
  have hbij : colorClassEdgeCount H C φ κ = (symmDiff E₁ E₂).card := by
    have hconv : @Finset.filter H.edgeSet (fun e ↦ C (φ.mapEdgeSet e) = κ)
        (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun e : H.edgeSet ↦ C (φ.mapEdgeSet e) = κ) := by
      congr
    rw [colorClassEdgeCount_def, hconv]
    refine Finset.card_bij (fun e _ ↦ φ.mapEdgeSet e) ?_ ?_ ?_
    · intro ⟨e, he⟩ hmem
      have hcol : C (φ.mapEdgeSet ⟨e, he⟩) = κ := (Finset.mem_filter.mp hmem).2
      induction e using Sym2.inductionOn with
      | hf u v =>
        have huv_top : φ u ≠ φ v := emb.injective.ne (H.ne_of_adj he)
        have hadj_sd : (symmDiff (graphOfEdgeBool b₁) (graphOfEdgeBool b₂)).Adj (φ u) (φ v) :=
          (hemb (φ u) (φ v)).mpr ⟨u, v, he, rfl, rfl⟩
        have hb_ne : b₁ ⟨s(φ u, φ v), huv_top⟩ ≠ b₂ ⟨s(φ u, φ v), huv_top⟩ :=
          (symmDiff_graphOfEdgeBool_adj b₁ b₂ huv_top).mp hadj_sd
        have hmap_eq : φ.mapEdgeSet ⟨s(u, v), he⟩ = ⟨s(φ u, φ v), huv_top⟩ := Subtype.ext rfl
        rw [hmap_eq] at hcol ⊢
        rw [Finset.mem_symmDiff]
        simp only [E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and, hcol, and_true]
        cases hb₁_val : b₁ ⟨s(φ u, φ v), huv_top⟩
        · cases hb₂_val : b₂ ⟨s(φ u, φ v), huv_top⟩
          · exact absurd (hb₁_val.trans hb₂_val.symm) hb_ne
          · simp
        · cases hb₂_val : b₂ ⟨s(φ u, φ v), huv_top⟩
          · simp
          · exact absurd (hb₁_val.trans hb₂_val.symm) hb_ne
    · intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq
      have hval : (φ.mapEdgeSet ⟨e₁, he₁⟩).1 = (φ.mapEdgeSet ⟨e₂, he₂⟩).1 :=
        congrArg Subtype.val heq
      induction e₁ using Sym2.inductionOn with
      | hf u₁ v₁ =>
        induction e₂ using Sym2.inductionOn with
        | hf u₂ v₂ =>
          change s(φ u₁, φ v₁) = s(φ u₂, φ v₂) at hval
          rw [Sym2.eq_iff] at hval
          apply Subtype.ext
          rcases hval with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · simp [emb.injective hu, emb.injective hv]
          · simp [emb.injective hu, emb.injective hv, Sym2.eq_swap]
    · intro ⟨e', hne'⟩ hmem
      rw [Finset.mem_symmDiff] at hmem
      induction e' using Sym2.inductionOn with
      | hf x y =>
        have hcol_and_ne : b₁ ⟨s(x, y), hne'⟩ ≠ b₂ ⟨s(x, y), hne'⟩ ∧ C ⟨s(x, y), hne'⟩ = κ := by
          simp only [E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨⟨h1, hc⟩, hnot2⟩ | ⟨⟨h2, hc⟩, hnot1⟩
          · refine ⟨fun h ↦ hnot2 ⟨h ▸ h1, hc⟩, hc⟩
          · refine ⟨fun h ↦ hnot1 ⟨h.symm ▸ h2, hc⟩, hc⟩
        have hadj_sd : (symmDiff (graphOfEdgeBool b₁) (graphOfEdgeBool b₂)).Adj x y :=
          (symmDiff_graphOfEdgeBool_adj b₁ b₂ hne').mpr hcol_and_ne.1
        obtain ⟨u, v, huv, hx, hy⟩ := (hemb x y).mp hadj_sd
        have hmap_eq : φ.mapEdgeSet ⟨s(u, v), huv⟩ = ⟨s(x, y), hne'⟩ := by
          apply Subtype.ext
          change s(emb u, emb v) = s(x, y)
          rw [hx, hy]
        refine ⟨⟨s(u, v), huv⟩, ?_, hmap_eq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hmap_eq]
        exact hcol_and_ne.2
  have hodd_iff : Odd E₁.card ↔ Odd E₂.card := by
    have h := congrFun hsig κ
    simpa [edgeParitySig, E₁, E₂] using h
  have hsum := Finset.card_symmDiff_add_two_mul_card_inter E₁ E₂
  have heven : Even (symmDiff E₁ E₂).card := by
    rw [Nat.even_iff]
    by_cases h1 : Odd E₁.card
    · have h2 : Odd E₂.card := hodd_iff.mp h1
      rw [Nat.odd_iff] at h1 h2
      omega
    · have h2 : ¬ Odd E₂.card := fun h ↦ h1 (hodd_iff.mpr h)
      rw [Nat.not_odd_iff] at h1 h2
      omega
  rw [hbij] at hκ_odd
  exact (Nat.not_even_iff_odd.mpr hκ_odd) heven

/-- **Alon's parity-fiber bound**: any $t$-coloring of $K_n$ that is odd-intersecting for $H$
produces an `IsGraphCopy H`-code of size at least $2^{\binom{n}{2}} / 2^t$, i.e.,
$2^{\binom{n}{2}} \le 2^t \cdot D_H(n)$. -/
theorem two_pow_choose_two_le_mul_graphCodeExtremal {n t : ℕ} {W : Type*}
    [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {C : TopEdgeLabeling (Fin n) (Fin t)} (hC : HasOddColorClassFor H C) :
    2 ^ (n.choose 2) ≤ 2 ^ t * graphCodeExtremal n (IsGraphCopy H) := by
  have huniv_card : (Finset.univ : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool)).card =
      2 ^ (n.choose 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ← edgeFinset_card,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hfiber_le : ∀ p ∈ (Finset.univ : Finset (Fin t → Bool)),
      (Finset.univ.filter (fun b : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool ↦
        edgeParitySig C b = p)).card ≤
      graphCodeExtremal n (IsGraphCopy H) := by
    intro p _
    rw [← Finset.card_map ⟨graphOfEdgeBool, graphOfEdgeBool_injective⟩]
    exact card_le_graphCodeExtremal (isGraphCode_parityFiber hC p)
  calc
    2 ^ (n.choose 2)
      = (Finset.univ : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool)).card :=
        huniv_card.symm
    _ = ∑ p ∈ (Finset.univ : Finset (Fin t → Bool)),
          (Finset.univ.filter (fun b : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool ↦
            edgeParitySig C b = p)).card := by
        exact (Finset.card_eq_sum_card_fiberwise
          (f := edgeParitySig C) (fun _ _ ↦ Finset.mem_univ _))
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin t → Bool)),
          graphCodeExtremal n (IsGraphCopy H) :=
        Finset.sum_le_sum hfiber_le
    _ = 2 ^ t * graphCodeExtremal n (IsGraphCopy H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, smul_eq_mul]

/-- **Alon's graph-code density lower bound**: for every graph $H$ with at least one edge,
$2^{-f(n, H)} \le d_H(n)$. -/
theorem inv_two_pow_oddColorRamseyNumber_le_graphCodeDensity (n : ℕ) {W : Type*}
    [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH : H.edgeSet.Nonempty) :
    ((2 : ℝ) ^ oddColorRamseyNumber n H)⁻¹ ≤
      graphCodeDensity n (IsGraphCopy H) := by
  obtain ⟨C, hC⟩ := oddColorRamseyNumber_spec n H hH
  have hnat := two_pow_choose_two_le_mul_graphCodeExtremal hC
  have hreal : ((2 : ℝ) ^ (n.choose 2)) ≤
      ((2 : ℝ) ^ oddColorRamseyNumber n H) *
        (graphCodeExtremal n (IsGraphCopy H) : ℝ) := by
    exact_mod_cast hnat
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ oddColorRamseyNumber n H := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n.choose 2) := by positivity
  rw [graphCodeDensity_def, inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]
  linarith

/-- **Conjecture 2 (`conj:cliques`)**: for every integer $p \ge 4$ with $p \equiv 0, 1 \pmod 4$,
$f(n, K_p) = n^{o(1)}$ as $n \to \infty$. -/
def CliqueOddColorSubpolynomialConjecture : Prop :=
  ∀ p : ℕ, 4 ≤ p → (p % 4 = 0 ∨ p % 4 = 1) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin p)) : ℝ) ≤ (n : ℝ) ^ ε

/-- Definitional unfolding of `CliqueOddColorSubpolynomialConjecture`. -/
lemma cliqueOddColorSubpolynomialConjecture_def :
    CliqueOddColorSubpolynomialConjecture =
      (∀ p : ℕ, 4 ≤ p → (p % 4 = 0 ∨ p % 4 = 1) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
          (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin p)) : ℝ) ≤ (n : ℝ) ^ ε) := by
  unfold CliqueOddColorSubpolynomialConjecture
  rfl

/-- Characterization of `CliqueOddColorSubpolynomialConjecture`. -/
theorem cliqueOddColorSubpolynomialConjecture_iff :
    CliqueOddColorSubpolynomialConjecture ↔
      ∀ p : ℕ, 4 ≤ p → (p % 4 = 0 ∨ p % 4 = 1) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
          (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin p)) : ℝ) ≤ (n : ℝ) ^ ε := by
  unfold CliqueOddColorSubpolynomialConjecture
  rfl

end OddColorClass

end Papers.arxiv_2306_14682
