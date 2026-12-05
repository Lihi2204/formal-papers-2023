module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fabian, Patrick Morris, Tibor Szabó,
   "Slow graph bootstrap percolation II: Accelerating properties", arXiv:2311.18786,
   https://arxiv.org/abs/2311.18786. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Structural
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Standalone Examples in Graph Bootstrap Percolation

This module formalizes three standalone examples illustrating the role of degree-one vertices,
sharpness for star targets, and the necessity of connectedness in graph bootstrap percolation:

1. **Clique with a pendant edge** (`SimpleGraph.cliquePendantGraph`): for every `k ≥ 3`, the
   `(k + 1)`-vertex graph formed by attaching a single pendant edge to `K_k` satisfies
   `maxBootstrapTime (cliquePendantGraph k) n ≤ 3`.
2. **Exact extremal running time for stars**: for every `t ≥ 1` (`[NeZero t]`) and every
   `n ≥ t.choose 2 + 1`, `maxBootstrapTime (starGraph (0 : Fin t)) n = t - 1`, matching the upper
   bound `SimpleGraph.maxBootstrapTime_starGraph_le`.
3. **Disconnected triangle-bridge counterexample** (`SimpleGraph.trianglesCounterexampleGraph`):
   the `9`-vertex disconnected graph `K_3 ⊔ (K_3 - K_3)` has minimum degree `2`, maximum degree
   `3`, and satisfies `maxBootstrapTime trianglesCounterexampleGraph n ≤ 4`.

## Main declarations

- `SimpleGraph.cliquePendantGraph`, `SimpleGraph.cliquePendantGraph_def`,
  `SimpleGraph.cliquePendantGraph_adj`, `SimpleGraph.maxBootstrapTime_cliquePendantGraph_le`
- `SimpleGraph.maxBootstrapTime_starGraph_eq_of_le`,
  `SimpleGraph.maxBootstrapTime_starGraph_eq_eventually`
- `SimpleGraph.trianglesCounterexampleGraph`, `SimpleGraph.trianglesCounterexampleGraph_def`,
  `SimpleGraph.trianglesCounterexampleGraph_adj`,
  `SimpleGraph.trianglesCounterexampleGraph_minDegree`,
  `SimpleGraph.trianglesCounterexampleGraph_maxDegree`,
  `SimpleGraph.not_connected_trianglesCounterexampleGraph`,
  `SimpleGraph.maxBootstrapTime_trianglesCounterexampleGraph_le`

## Source correspondence

Corresponds to `Paper_II.tex` (`ex:clique pendent edge`, `ex:star`,
`ex:triangles`, and `fig:23counterexample`).

## Formalization Notes

- In the proof of `ex:star` in `Paper_II.tex`, the prose states
  that for every `1 ≤ i ≤ t - 2`, exactly one vertex becomes universal at step `i` and each
  isolated vertex in `W` gains `1` neighbour. In fact, at step `i = t - 2` both vertices of the
  `K_{1, 1}` component simultaneously reach degree `t - 2` and become universal, so the degree of
  each vertex in `W` increases from `t - 3` to `t - 1`. The set `W` remains edgeless at time
  `t - 2` and gains internal edges at time `t - 1`, so the stated equality `M_{K_{1, t-1}}(n) =
  t - 1` holds unconditionally for all `n ≥ t.choose 2 + 1`.
-/

@[expose] public section

namespace SimpleGraph

private lemma exists_copy_of_ne_bootstrapStep {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hne : G ≠ G.bootstrapStep H) :
    ∃ φ : W ↪ V, ∀ ⦃x y : W⦄, H.Adj x y → (G.bootstrapStep H).Adj (φ x) (φ y) := by
  obtain ⟨u, v, huv1, huv0⟩ : ∃ u v, (G.bootstrapStep H).Adj u v ∧ ¬ G.Adj u v := by
    by_contra! hall
    exact hne (le_antisymm (le_bootstrapStep G H) fun u v h ↦ hall u v h)
  rw [bootstrapStep_adj] at huv1
  rcases huv1 with h | ⟨a, b, hab, φ, rfl, rfl, hφ⟩
  · exact absurd h huv0
  refine ⟨φ, fun x y hxy ↦ ?_⟩
  by_cases heq : s(x, y) = s(a, b)
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bootstrapStep_adj.mpr (.inr ⟨x, y, hab, φ, rfl, rfl, hφ⟩)
    · exact (bootstrapStep_adj.mpr (.inr ⟨y, x, hab, φ, rfl, rfl, hφ⟩)).symm
  · exact le_bootstrapStep G H (hφ hxy heq)

/-! ### 1. Clique with a Pendant Edge -/

section CliquePendant

/-- The `(k + 1)`-vertex graph formed by a clique on `{i : Fin (k + 1) | i.1 < k}` together with
a single pendant edge joining `0` and `Fin.last k`. -/
def cliquePendantGraph (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj u v := u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ (u.1 = 0 ∧ v.1 = k) ∨ (u.1 = k ∧ v.1 = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.cliquePendantGraph`. -/
lemma cliquePendantGraph_def (k : ℕ) :
    cliquePendantGraph k =
      { Adj := fun u v ↦
          u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ (u.1 = 0 ∧ v.1 = k) ∨ (u.1 = k ∧ v.1 = 0))
        symm := (cliquePendantGraph k).symm
        loopless := (cliquePendantGraph k).loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.cliquePendantGraph`. -/
@[simp, grind =]
theorem cliquePendantGraph_adj {k : ℕ} {u v : Fin (k + 1)} :
    (cliquePendantGraph k).Adj u v ↔
      u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ (u.1 = 0 ∧ v.1 = k) ∨ (u.1 = k ∧ v.1 = 0)) := Iff.rfl

/-- Decidability of adjacency for `SimpleGraph.cliquePendantGraph`. -/
instance (k : ℕ) : DecidableRel (cliquePendantGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    ((u.1 < k ∧ v.1 < k) ∨ (u.1 = 0 ∧ v.1 = k) ∨ (u.1 = k ∧ v.1 = 0))))

private lemma cliquePendant_universal_at_step {V : Type*} {k : ℕ} (hk : 3 ≤ k)
    {G₁ : SimpleGraph V} (ι : Fin k ↪ V)
    (hcl : ∀ i j : Fin k, i ≠ j → G₁.Adj (ι i) (ι j)) (i : Fin k) :
    ∀ w : V, w ≠ ι i → (G₁.bootstrapStep (cliquePendantGraph k)).Adj (ι i) w := by
  intro w hw
  by_cases hmem : w ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hmem
    exact le_bootstrapStep _ _ (hcl i j fun h ↦ hw (congrArg ι h.symm))
  have h0k : 0 < k := by omega
  let e : Fin k ≃ Fin k := Equiv.swap ⟨0, h0k⟩ i
  let ψFun : Fin (k + 1) → V := fun x ↦ if hx : x.1 < k then ι (e ⟨x.1, hx⟩) else w
  have hψ_lt : ∀ {x : Fin (k + 1)} (hx : x.1 < k), ψFun x = ι (e ⟨x.1, hx⟩) := fun hx ↦ by
    simp [ψFun, hx]
  have hψ_last : ψFun (Fin.last k) = w := by simp [ψFun]
  have hψ_inj : Function.Injective ψFun := fun x y hxy ↦ by
    by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
    · rw [hψ_lt hx, hψ_lt hy] at hxy
      have hval := congrArg Fin.val (e.injective (ι.injective hxy))
      exact Fin.ext hval
    · rw [hψ_lt hx] at hxy
      have hyw : ψFun y = w := by simp [ψFun, hy]
      rw [hyw] at hxy
      exact absurd ⟨e ⟨x.1, hx⟩, hxy⟩ hmem
    · rw [hψ_lt hy] at hxy
      have hxw : ψFun x = w := by simp [ψFun, hx]
      rw [hxw] at hxy
      exact absurd ⟨e ⟨y.1, hy⟩, hxy.symm⟩ hmem
    · exact Fin.ext (by omega)
  have hadj0 : (cliquePendantGraph k).Adj 0 (Fin.last k) := by
    rw [cliquePendantGraph_adj]
    refine ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, .inr (.inl ⟨rfl, rfl⟩)⟩
  refine bootstrapStep_adj.mpr (.inr ⟨0, Fin.last k, hadj0, ⟨ψFun, hψ_inj⟩, ?_, hψ_last, ?_⟩)
  · change ψFun 0 = ι i; rw [hψ_lt (x := 0) h0k]; simp [e]
  · intro x y hxy hne
    dsimp only [Function.Embedding.coeFn_mk]
    rw [cliquePendantGraph_adj] at hxy
    have hxy_lt : x.1 < k ∧ y.1 < k := by
      rcases hxy.2 with h | ⟨hx0, hyk⟩ | ⟨hxk, hy0⟩
      · exact h
      · have h1 : x = 0 := Fin.ext hx0; have h2 : y = Fin.last k := Fin.ext hyk
        exact absurd (by rw [h1, h2]) hne
      · have h1 : x = Fin.last k := Fin.ext hxk; have h2 : y = 0 := Fin.ext hy0
        exact absurd (by rw [h1, h2, Sym2.eq_swap]) hne
    rw [hψ_lt hxy_lt.1, hψ_lt hxy_lt.2]
    exact hcl _ _ (e.injective.ne fun h ↦ by
      have hval := congrArg Fin.val h; exact hxy.1 (Fin.ext hval))

private lemma cliquePendant_top_of_universal_clique {V : Type*} {k : ℕ} (hk : 3 ≤ k)
    {G₂ : SimpleGraph V} (ι : Fin k ↪ V)
    (huniv : ∀ i : Fin k, ∀ w : V, w ≠ ι i → G₂.Adj (ι i) w) :
    G₂.bootstrapStep (cliquePendantGraph k) = ⊤ := by
  refine eq_top_iff.mpr fun u v huv ↦ ?_
  by_cases hu : u ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hu; exact le_bootstrapStep _ _ (huniv i v huv.symm)
  by_cases hv : v ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hv; exact le_bootstrapStep _ _ (huniv i u huv).symm
  let ψFun : Fin (k + 1) → V := fun x ↦
    if h0 : x.1 = 0 then ι ⟨0, by omega⟩
    else if h1 : x.1 = 1 then u
    else if h2 : x.1 = 2 then v
    else ι ⟨x.1 - 2, by omega⟩
  have hψ_mem : ∀ x : Fin (k + 1), x.1 ≠ 1 → x.1 ≠ 2 → ψFun x ∈ Set.range ι := fun x h1 h2 ↦ by
    dsimp only [ψFun]; simp only [h1, h2, ↓reduceDIte]
    split_ifs
    exacts [⟨⟨0, by omega⟩, rfl⟩, ⟨⟨x.1 - 2, by omega⟩, rfl⟩]
  have hψ1 : ψFun ⟨1, by omega⟩ = u := by simp [ψFun]
  have hψ2 : ψFun ⟨2, by omega⟩ = v := by simp [ψFun]
  have hψ_inj : Function.Injective ψFun := fun x y hxy ↦ by
    dsimp only [ψFun] at hxy
    split_ifs at hxy with hx0 hy0 hy1 hy2 hx1 hy0' hy1' hy2' hx2 hy0'' hy1'' hy2''
    · exact Fin.ext (by omega)
    · exact absurd ⟨⟨0, by omega⟩, hxy⟩ hu
    · exact absurd ⟨⟨0, by omega⟩, hxy⟩ hv
    · have := congrArg Fin.val (ι.injective hxy); simp at this; omega
    · exact absurd ⟨⟨0, by omega⟩, hxy.symm⟩ hu
    · exact Fin.ext (by omega)
    · exact absurd hxy huv
    · exact absurd ⟨⟨y.1 - 2, by omega⟩, hxy.symm⟩ hu
    · exact absurd ⟨⟨0, by omega⟩, hxy.symm⟩ hv
    · exact absurd hxy.symm huv
    · exact Fin.ext (by omega)
    · exact absurd ⟨⟨y.1 - 2, by omega⟩, hxy.symm⟩ hv
    · have := congrArg Fin.val (ι.injective hxy); simp at this; omega
    · exact absurd ⟨⟨x.1 - 2, by omega⟩, hxy⟩ hu
    · exact absurd ⟨⟨x.1 - 2, by omega⟩, hxy⟩ hv
    · have := congrArg Fin.val (ι.injective hxy); simp at this; exact Fin.ext (by omega)
  let a : Fin (k + 1) := ⟨1, by omega⟩
  let b : Fin (k + 1) := ⟨2, by omega⟩
  have hab : (cliquePendantGraph k).Adj a b := by
    rw [cliquePendantGraph_adj]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [a, b] at this,
      .inl ⟨by simp [a]; omega, by simp [b]; omega⟩⟩
  refine bootstrapStep_adj.mpr (.inr ⟨a, b, hab, ⟨ψFun, hψ_inj⟩, hψ1, hψ2, fun x y hxy hne ↦ ?_⟩)
  dsimp only [Function.Embedding.coeFn_mk]
  by_cases hx : x.1 ≠ 1 ∧ x.1 ≠ 2
  · obtain ⟨i, hi⟩ := hψ_mem x hx.1 hx.2
    rw [← hi]; exact huniv i (ψFun y) (hi.symm ▸ hψ_inj.ne hxy.ne.symm)
  · by_cases hy : y.1 ≠ 1 ∧ y.1 ≠ 2
    · obtain ⟨i, hi⟩ := hψ_mem y hy.1 hy.2
      rw [← hi]; exact (huniv i (ψFun x) (hi.symm ▸ hψ_inj.ne hxy.ne)).symm
    · exfalso; apply hne
      have hxa : x = a ∨ x = b := by
        rcases not_and_or.mp hx with h | h <;> simp only [not_not] at h
        exacts [.inl (Fin.ext h), .inr (Fin.ext h)]
      have hyb : y = a ∨ y = b := by
        rcases not_and_or.mp hy with h | h <;> simp only [not_not] at h
        exacts [.inl (Fin.ext h), .inr (Fin.ext h)]
      rcases hxa with rfl | rfl <;> rcases hyb with rfl | rfl
      · exact absurd rfl hxy.ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy.ne

/-- For `k ≥ 3`, the `(k + 1)`-vertex graph formed by a `k`-clique plus a single pendant edge has
extremal bootstrap running time at most `3`. -/
theorem maxBootstrapTime_cliquePendantGraph_le {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    maxBootstrapTime (cliquePendantGraph k) n ≤ 3 := by
  rw [maxBootstrapTime_le_iff]; intro G
  let H := cliquePendantGraph k
  by_cases h0 : G = G.bootstrapStep H
  · exact (bootstrapTime_le_of_iter_eq (i := 0) h0).trans (Nat.zero_le 3)
  obtain ⟨φ, hφ⟩ := exists_copy_of_ne_bootstrapStep h0
  let ι : Fin k ↪ Fin n := Fin.castSuccEmb.trans φ
  have hcl : ∀ i j : Fin k, i ≠ j → (G.bootstrapIter H 1).Adj (ι i) (ι j) := fun i j hij ↦
    hφ (cliquePendantGraph_adj.mpr ⟨Fin.castSucc_injective k |>.ne hij, .inl ⟨i.2, j.2⟩⟩)
  have huniv : ∀ i : Fin k, ∀ w : Fin n, w ≠ ι i → (G.bootstrapIter H 2).Adj (ι i) w :=
    cliquePendant_universal_at_step hk ι hcl
  have htop : G.bootstrapIter H 3 = ⊤ :=
    cliquePendant_top_of_universal_clique hk ι huniv
  exact bootstrapTime_le_of_iter_eq (i := 3) (by
    change G.bootstrapIter H 3 = (G.bootstrapIter H 3).bootstrapStep H
    rw [htop, bootstrapStep_top])

end CliquePendant

/-! ### 2. Exact Extremal Running Time for Stars -/

section StarExample

private lemma bootstrapStep_starGraph_adj_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} [NeZero t] (ht : 2 ≤ t) {u v : V} :
    (G.bootstrapStep (starGraph (0 : Fin t))).Adj u v ↔
      G.Adj u v ∨ (u ≠ v ∧ (t - 2 ≤ G.degree u ∨ t - 2 ≤ G.degree v)) := by
  classical
  have aux_deg : ∀ {a b : Fin t} {φ : Fin t ↪ V}, (starGraph (0 : Fin t)).Adj a b → a = 0 →
      (∀ ⦃x y : Fin t⦄, (starGraph (0 : Fin t)).Adj x y → s(x, y) ≠ s(a, b) →
        G.Adj (φ x) (φ y)) → t - 2 ≤ G.degree (φ a) := by
    intro a b φ hab ha hφ; subst ha
    have hb0 : b ≠ 0 := hab.ne.symm
    let S : Finset (Fin t) := (Finset.univ.erase (0 : Fin t)).erase b
    have hScard : S.card = t - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hsub : S.image φ ⊆ G.neighborFinset (φ 0) := by
      intro w hw; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      rw [mem_neighborFinset]
      refine hφ (starGraph_center_adj hy0.symm) fun heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
      exacts [hyb h, hy0 h]
    calc t - 2 = S.card := hScard.symm
      _ = (S.image φ).card := (Finset.card_image_of_injective S φ.injective).symm
      _ ≤ (G.neighborFinset (φ 0)).card := Finset.card_le_card hsub
      _ = G.degree (φ 0) := G.card_neighborFinset_eq_degree (φ 0)
  have aux_step : ∀ {x y : V}, x ≠ y → t - 2 ≤ G.degree x →
      (G.bootstrapStep (starGraph (0 : Fin t))).Adj x y := by
    intro x y hxy hdeg
    by_cases hadj : G.Adj x y
    · exact le_bootstrapStep _ _ hadj
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hdeg
    have hxA : x ∉ A := fun h ↦ G.notMem_neighborFinset_self x (hAsub h)
    have hyA : y ∉ A := fun h ↦ hadj ((G.mem_neighborFinset x y).mp (hAsub h))
    let b : Fin t := ⟨1, by omega⟩
    have hb0 : b ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [b] at this
    let rem : Finset (Fin t) := (Finset.univ.erase (0 : Fin t)).erase b
    have hrem_card : rem.card = t - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let eA : rem ≃ A := Fintype.equivOfCardEq (by simp [hrem_card, hAcard])
    let φFun : Fin t → V := fun z ↦
      if h0 : z = 0 then x else if hb : z = b then y
      else (eA ⟨z, Finset.mem_erase.mpr ⟨hb, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ z⟩⟩⟩).1
    have hφ0 : φFun 0 = x := by simp [φFun]
    have hφb : φFun b = y := by simp [φFun, hb0]
    have hφ_mem : ∀ z : Fin t, z ≠ 0 → z ≠ b → φFun z ∈ A := fun z h0 hb ↦ by
      dsimp only [φFun]; simp only [h0, hb, ↓reduceDIte]; exact (eA _).2
    have hφ_inj : Function.Injective φFun := fun z₁ z₂ heq ↦ by
      by_cases h1 : z₁ = 0 <;> by_cases h2 : z₂ = 0
      · exact h1.trans h2.symm
      · rw [h1, hφ0] at heq; by_cases hb₂ : z₂ = b
        exacts [absurd (heq.trans (hb₂ ▸ hφb)) hxy, absurd (heq ▸ hφ_mem z₂ h2 hb₂) hxA]
      · rw [h2, hφ0] at heq; by_cases hb₁ : z₁ = b
        exacts [absurd (heq.symm.trans (hb₁ ▸ hφb)) hxy, absurd (heq.symm ▸ hφ_mem z₁ h1 hb₁) hxA]
      · by_cases hb₁ : z₁ = b <;> by_cases hb₂ : z₂ = b
        · exact hb₁.trans hb₂.symm
        · rw [hb₁, hφb] at heq; exact absurd (heq ▸ hφ_mem z₂ h2 hb₂) hyA
        · rw [hb₂, hφb] at heq; exact absurd (heq.symm ▸ hφ_mem z₁ h1 hb₁) hyA
        · dsimp only [φFun] at heq; simp only [h1, h2, hb₁, hb₂, ↓reduceDIte] at heq
          exact congrArg Subtype.val (eA.injective (Subtype.ext heq))
    refine bootstrapStep_adj.mpr (.inr ⟨0, b, starGraph_center_adj hb0.symm, ⟨φFun, hφ_inj⟩,
      hφ0, hφb, fun z₁ z₂ hz hne ↦ ?_⟩)
    dsimp only [Function.Embedding.coeFn_mk]
    rcases (starGraph_adj.mp hz).2 with rfl | rfl
    · rw [hφ0]
      exact (G.mem_neighborFinset x _).mp (hAsub (hφ_mem z₂ hz.1.symm fun h ↦ hne (by simp [h])))
    · rw [hφ0]
      exact ((G.mem_neighborFinset x _).mp
        (hAsub (hφ_mem z₁ hz.1 fun h ↦ hne (by simp [h, Sym2.eq_swap])))).symm
  constructor
  · rw [bootstrapStep_adj]
    rintro (hG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
    · exact .inl hG
    · refine .inr ⟨φ.injective.ne hab.ne, ?_⟩
      rcases (starGraph_adj.mp hab).2 with rfl | rfl
      · exact .inl (aux_deg hab rfl hφ)
      · exact .inr (aux_deg hab.symm rfl fun x y hxy hne ↦
          hφ hxy (by simpa [Sym2.eq_swap] using hne))
  · rintro (hG | ⟨huv, hdu | hdv⟩)
    · exact le_bootstrapStep _ _ hG
    · exact aux_step huv hdu
    · exact (aux_step huv.symm hdv).symm

private abbrev StarUnionVert (t m : ℕ) : Type :=
  (Σ s : Fin (t - 2), Fin (s.1 + 2)) ⊕ Fin m

private def starUnionGraph (t m : ℕ) : SimpleGraph (StarUnionVert t m) where
  Adj
    | .inl ⟨s₁, x⟩, .inl ⟨s₂, y⟩ => s₁ = s₂ ∧ x.1 ≠ y.1 ∧ (x.1 = 0 ∨ y.1 = 0)
    | _, _ => False
  symm := ⟨by
    rintro (⟨s₁, x⟩ | w₁) (⟨s₂, y⟩ | w₂) h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (⟨s, x⟩ | w) h
    · exact h.2.1 rfl
    · exact h⟩

private instance (t m : ℕ) : DecidableRel (starUnionGraph t m).Adj := fun u v ↦ by
  cases u with
  | inl a => cases v with
    | inl b => exact inferInstanceAs (Decidable (a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧
        (a.2.1 = 0 ∨ b.2.1 = 0)))
    | inr _ => exact instDecidableFalse
  | inr _ => exact instDecidableFalse

private def starUnionAddUniv (t m : ℕ) (U : Finset (StarUnionVert t m)) :
    SimpleGraph (StarUnionVert t m) where
  Adj u v := (starUnionGraph t m).Adj u v ∨ (u ≠ v ∧ (u ∈ U ∨ v ∈ U))
  symm := ⟨fun _ _ h ↦ h.imp (fun h' ↦ h'.symm) (fun ⟨hne, hu⟩ ↦ ⟨hne.symm, hu.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h' ↦ (starUnionGraph t m).loopless.irrefl _ h')
    (fun ⟨hne, _⟩ ↦ hne rfl)⟩

private lemma starUnionAddUniv_adj {t m : ℕ} {U : Finset (StarUnionVert t m)}
    {u v : StarUnionVert t m} :
    (starUnionAddUniv t m U).Adj u v ↔
      (starUnionGraph t m).Adj u v ∨ (u ≠ v ∧ (u ∈ U ∨ v ∈ U)) := Iff.rfl

private instance (t m : ℕ) (U : Finset (StarUnionVert t m)) :
    DecidableRel (starUnionAddUniv t m U).Adj := fun u v ↦
  inferInstanceAs (Decidable ((starUnionGraph t m).Adj u v ∨ (u ≠ v ∧ (u ∈ U ∨ v ∈ U))))

private def isStarUnionActive (t m j : ℕ) : StarUnionVert t m → Bool
  | .inl ⟨s, x⟩ => decide (x.1 = 0 ∧ t - 2 - j ≤ s.1)
  | .inr _ => false

private def starUnionActive (t m j : ℕ) : Finset (StarUnionVert t m) :=
  Finset.univ.filter fun v ↦ isStarUnionActive t m j v = true

private lemma mem_starUnionActive {t m j : ℕ} {v : StarUnionVert t m} :
    v ∈ starUnionActive t m j ↔
      ∃ (s : Fin (t - 2)) (x : Fin (s.1 + 2)), v = .inl ⟨s, x⟩ ∧ x.1 = 0 ∧ t - 2 - j ≤ s.1 := by
  simp only [starUnionActive, Finset.mem_filter, Finset.mem_univ, true_and]
  cases v with
  | inl p =>
    rcases p with ⟨s, x⟩
    simp only [isStarUnionActive, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨s, x, rfl, h⟩
    · rintro ⟨s', x', heq, hx, hs⟩
      cases heq; exact ⟨hx, hs⟩
  | inr w => simp [isStarUnionActive]

private lemma fin_heq_of_val_eq {a b : ℕ} (hab : a = b) {x : Fin a} {y : Fin b}
    (hxy : x.1 = y.1) : x ≍ y := by
  subst hab; exact heq_of_eq (Fin.ext hxy)

private lemma card_starUnionActive {t m j : ℕ} (hj : j ≤ t - 2) :
    (starUnionActive t m j).card = j := by
  let f : Fin j → StarUnionVert t m := fun i ↦
    .inl ⟨⟨t - 2 - j + i.1, by omega⟩, ⟨0, by omega⟩⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    have h1 := Sigma.mk.inj_iff.mp (Sum.inl.inj h)
    have h2 := congrArg Fin.val h1.1
    dsimp only at h2; exact Fin.ext (by omega)
  have hEq : starUnionActive t m j = Finset.univ.image f := by
    ext v; rw [mem_starUnionActive, Finset.mem_image]; constructor
    · rintro ⟨s, x, rfl, hx, hs⟩
      refine ⟨⟨s.1 - (t - 2 - j), by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [f]
      have hs' : (⟨t - 2 - j + (s.1 - (t - 2 - j)), by omega⟩ : Fin (t - 2)) = s :=
        Fin.ext (by dsimp only; omega)
      congr 1; exact Sigma.ext hs' (fin_heq_of_val_eq (by dsimp only; omega) (by dsimp only; omega))
    · rintro ⟨i, -, rfl⟩
      exact ⟨⟨t - 2 - j + i.1, by omega⟩, ⟨0, by omega⟩, rfl, rfl, by dsimp only; omega⟩
  rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma sum_fin_add_two (k : ℕ) :
    ∑ s : Fin k, (s.1 + 2) = (k + 2).choose 2 - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hch : (k + 1 + 2).choose 2 = (k + 2).choose 2 + (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ,
        Nat.choose_one_right, add_comm]
    have h1 : 1 ≤ (k + 2).choose 2 := by
      calc 1 = (2).choose 2 := rfl
        _ ≤ (k + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
    omega

private lemma card_starUnionVert {t : ℕ} (ht : 3 ≤ t) (m : ℕ) :
    Fintype.card (StarUnionVert t m) = t.choose 2 - 1 + m := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  simp only [Fintype.card_fin, sum_fin_add_two, show t - 2 + 2 = t by omega]

private lemma card_neighborFinset_starUnion_center {t m : ℕ} (s : Fin (t - 2)) :
    ((starUnionGraph t m).neighborFinset (.inl ⟨s, ⟨0, by omega⟩⟩)).card = s.1 + 1 := by
  let f : Fin (s.1 + 1) → StarUnionVert t m := fun i ↦ .inl ⟨s, ⟨i.1 + 1, by omega⟩⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    have h1 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2
    have h2 := congrArg Fin.val h1; dsimp only at h2; exact Fin.ext (by omega)
  have hEq :
      (starUnionGraph t m).neighborFinset (.inl ⟨s, ⟨0, by omega⟩⟩) = Finset.univ.image f := by
    ext v; rw [mem_neighborFinset, Finset.mem_image]
    cases v with
    | inl p =>
      rcases p with ⟨s', y⟩
      simp only [starUnionGraph, ne_eq, true_or, and_true, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨rfl, hy⟩
        exact ⟨⟨y.1 - 1, by omega⟩, by congr 2; exact Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨i, heq⟩
        have h1 := Sigma.mk.inj_iff.mp (Sum.inl.inj heq)
        rcases h1 with ⟨rfl, hy⟩
        have hy' := congrArg Fin.val (eq_of_heq hy); dsimp only at hy'
        exact ⟨rfl, by omega⟩
    | inr w => simp [starUnionGraph, f]
  rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma neighborFinset_starUnion_leaf {t m : ℕ} (s : Fin (t - 2)) (x : Fin (s.1 + 2))
    (hx : x.1 ≠ 0) :
    (starUnionGraph t m).neighborFinset (.inl ⟨s, x⟩) = {.inl ⟨s, ⟨0, by omega⟩⟩} := by
  ext v; rw [mem_neighborFinset, Finset.mem_singleton]
  cases v with
  | inl p =>
    rcases p with ⟨s', y⟩
    simp only [starUnionGraph, hx, false_or, Sum.inl.injEq, Sigma.mk.inj_iff]
    constructor
    · rintro ⟨rfl, -, hy⟩; exact ⟨rfl, heq_of_eq (Fin.ext hy)⟩
    · rintro ⟨rfl, hy⟩; have hy' := eq_of_heq hy; rw [hy']; exact ⟨rfl, hx, rfl⟩
  | inr w => simp [starUnionGraph]

private lemma starUnionAddUniv_degree_ge_of_mem {t m : ℕ} (ht : 3 ≤ t) (hm : 2 ≤ m)
    (U : Finset (StarUnionVert t m)) {v : StarUnionVert t m} (hv : v ∈ U) :
    t - 2 ≤ (starUnionAddUniv t m U).degree v := by
  have hsub : Finset.univ.erase v ⊆ (starUnionAddUniv t m U).neighborFinset v := fun w hw ↦ by
    rw [mem_neighborFinset]; exact .inr ⟨(Finset.mem_erase.mp hw).1.symm, .inl hv⟩
  have hcard : Fintype.card (StarUnionVert t m) - 1 ≤ (starUnionAddUniv t m U).degree v := by
    rw [← card_neighborFinset_eq_degree]
    calc Fintype.card (StarUnionVert t m) - 1 = (Finset.univ.erase v).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      _ ≤ ((starUnionAddUniv t m U).neighborFinset v).card := Finset.card_le_card hsub
  rw [card_starUnionVert ht m] at hcard
  have hch : t ≤ t.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * t ≤ t * (t - 1) := by
      calc 2 * t = t * 2 := Nat.mul_comm 2 t
        _ ≤ t * (t - 1) := Nat.mul_le_mul_left t (by omega)
    omega
  omega

private lemma starUnionAddUniv_neighborFinset_of_notMem {t m : ℕ}
    (U : Finset (StarUnionVert t m)) {v : StarUnionVert t m} (hv : v ∉ U) :
    (starUnionAddUniv t m U).neighborFinset v = (starUnionGraph t m).neighborFinset v ∪ U := by
  ext w; simp only [mem_neighborFinset, Finset.mem_union, starUnionAddUniv_adj]
  constructor
  · rintro (h | ⟨-, hU | hU⟩)
    exacts [.inl h, absurd hU hv, .inr hU]
  · rintro (h | hU)
    exacts [.inl h, .inr ⟨fun heq ↦ hv (heq ▸ hU), .inr hU⟩]

private lemma starUnionAddUniv_degree_active_cases {t m j : ℕ} (ht : 3 ≤ t) (hm : 2 ≤ m)
    (hj : j ≤ t - 3) (v : StarUnionVert t m) :
    t - 2 ≤ (starUnionAddUniv t m (starUnionActive t m j)).degree v ↔
      v ∈ starUnionActive t m (j + 1) ∨
        (j = t - 3 ∧ ∃ x : Fin 2, v = .inl ⟨⟨0, by omega⟩, x⟩) := by
  set U := starUnionActive t m j
  have hUcard : U.card = j := card_starUnionActive (by omega)
  by_cases hvU : v ∈ U
  · have hmem1 : v ∈ starUnionActive t m (j + 1) := by
      rw [mem_starUnionActive] at hvU ⊢
      obtain ⟨s, x, rfl, hx, hs⟩ := hvU; exact ⟨s, x, rfl, hx, by omega⟩
    exact iff_of_true (starUnionAddUniv_degree_ge_of_mem ht hm U hvU) (.inl hmem1)
  rw [← card_neighborFinset_eq_degree, starUnionAddUniv_neighborFinset_of_notMem U hvU]
  cases v with
  | inl p =>
    rcases p with ⟨s, x⟩
    by_cases hx : x.1 = 0
    · have hs_lt : s.1 < t - 2 - j := by
        by_contra! hge
        exact hvU (mem_starUnionActive.mpr ⟨s, x, rfl, hx, hge⟩)
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext hx
      rw [hx0]
      have hdisj : Disjoint ((starUnionGraph t m).neighborFinset (.inl ⟨s, ⟨0, by omega⟩⟩)) U := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rw [mem_neighborFinset] at hw1
        obtain ⟨s', y, rfl, hy, -⟩ := mem_starUnionActive.mp hw2
        exact hw1.2.1 hy.symm
      rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_starUnion_center, hUcard]
      constructor
      · intro hge
        have hs_eq : s.1 = t - 2 - (j + 1) := by omega
        exact .inl (mem_starUnionActive.mpr ⟨s, ⟨0, by omega⟩, rfl, rfl, by omega⟩)
      · rintro (hmem | ⟨rfl, x', heq⟩)
        · obtain ⟨s', y, heq, -, hs'⟩ := mem_starUnionActive.mp hmem
          have hs_eq : s = s' := (Sigma.mk.inj_iff.mp (Sum.inl.inj heq)).1
          subst hs_eq; omega
        · omega
    · rw [neighborFinset_starUnion_leaf s x hx]
      by_cases hmemc : (.inl ⟨s, ⟨0, by omega⟩⟩ : StarUnionVert t m) ∈ U
      · have hunion : ({.inl ⟨s, ⟨0, by omega⟩⟩} : Finset (StarUnionVert t m)) ∪ U = U :=
          Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hmemc)
        rw [hunion, hUcard]
        have hs_ge : t - 2 - j ≤ s.1 := by
          obtain ⟨s', y, heq, -, hs'⟩ := mem_starUnionActive.mp hmemc
          have : s = s' := (Sigma.mk.inj_iff.mp (Sum.inl.inj heq)).1; subst this; exact hs'
        refine iff_of_false (by omega) ?_
        rintro (hmem | ⟨rfl, x', heq⟩)
        · obtain ⟨s', y, heq, hy, -⟩ := mem_starUnionActive.mp hmem
          rcases Sigma.mk.inj_iff.mp (Sum.inl.inj heq) with ⟨rfl, hxy⟩
          exact hx ((congrArg Fin.val (eq_of_heq hxy)).trans hy)
        · have hs0 : s = ⟨0, by omega⟩ := (Sigma.mk.inj_iff.mp (Sum.inl.inj heq)).1
          rw [hs0] at hs_ge; simp at hs_ge; omega
      · have hdisj : Disjoint ({.inl ⟨s, ⟨0, by omega⟩⟩} : Finset (StarUnionVert t m)) U :=
          Finset.disjoint_singleton_left.mpr hmemc
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hUcard]
        have hs_lt : s.1 < t - 2 - j := by
          by_contra! hge
          exact hmemc (mem_starUnionActive.mpr ⟨s, ⟨0, by omega⟩, rfl, rfl, hge⟩)
        constructor
        · intro hge
          have hj_eq : j = t - 3 := by omega
          have hs0_val : s.1 = 0 := by omega
          have hs0 : s = ⟨0, by omega⟩ := Fin.ext hs0_val
          refine .inr ⟨hj_eq, ⟨x.1, by have := x.2; omega⟩, ?_⟩
          congr 1; exact Sigma.ext hs0 (fin_heq_of_val_eq (by dsimp only; omega) rfl)
        · rintro (hmem | ⟨rfl, -, -⟩)
          · obtain ⟨s', y, heq, hy, -⟩ := mem_starUnionActive.mp hmem
            rcases Sigma.mk.inj_iff.mp (Sum.inl.inj heq) with ⟨rfl, hxy⟩
            exact absurd ((congrArg Fin.val (eq_of_heq hxy)).trans hy) hx
          · omega
  | inr w =>
    have hempty : (starUnionGraph t m).neighborFinset (.inr w) = ∅ := by
      ext z; rw [mem_neighborFinset]; simp [starUnionGraph]
    rw [hempty, Finset.empty_union, hUcard]
    refine iff_of_false (by omega) ?_
    rintro (hmem | ⟨-, _, heq⟩)
    · obtain ⟨_, _, heq, _, _⟩ := mem_starUnionActive.mp hmem; cases heq
    · cases heq

private lemma starUnionGraph_bootstrapIter_eq {t m : ℕ} [NeZero t] (ht : 3 ≤ t) (hm : 2 ≤ m) :
    ∀ j ≤ t - 3,
      (starUnionGraph t m).bootstrapIter (starGraph (0 : Fin t)) j =
        starUnionAddUniv t m (starUnionActive t m j) := by
  intro j hj
  induction j with
  | zero =>
    have hU0 : starUnionActive t m 0 = ∅ := by
      ext v; simp only [mem_starUnionActive, Finset.notMem_empty, iff_false]
      rintro ⟨s, _, _, _, hs⟩; omega
    ext u v; simp [starUnionAddUniv_adj, hU0]
  | succ j ih =>
    rw [bootstrapIter_succ, ih (by omega)]
    ext u v
    rw [bootstrapStep_starGraph_adj_iff _ (by omega),
      starUnionAddUniv_degree_active_cases (j := j) ht hm (by omega),
      starUnionAddUniv_degree_active_cases (j := j) ht hm (by omega)]
    simp only [starUnionAddUniv_adj]
    have hlt : j ≠ t - 3 := by omega
    simp only [hlt, false_and, or_false]
    have hsub : starUnionActive t m j ⊆ starUnionActive t m (j + 1) := fun z hz ↦ by
      rw [mem_starUnionActive] at hz ⊢
      obtain ⟨s, x, rfl, hx, hs⟩ := hz; exact ⟨s, x, rfl, hx, by omega⟩
    constructor
    · rintro ((h | ⟨hne, hu | hv⟩) | ⟨hne, hu | hv⟩)
      exacts [.inl h, .inr ⟨hne, .inl (hsub hu)⟩, .inr ⟨hne, .inr (hsub hv)⟩,
        .inr ⟨hne, .inl hu⟩, .inr ⟨hne, .inr hv⟩]
    · rintro (h | ⟨hne, hu | hv⟩)
      exacts [.inl (.inl h), .inr ⟨hne, .inl hu⟩, .inr ⟨hne, .inr hv⟩]

private lemma starUnionGraph_bootstrapTime_ge {t m : ℕ} [NeZero t] (ht : 3 ≤ t) (hm : 2 ≤ m) :
    t - 1 ≤ (starUnionGraph t m).bootstrapTime (starGraph (0 : Fin t)) := by
  let H := starGraph (0 : Fin t)
  let G := starUnionGraph t m
  let s0 : Fin (t - 2) := ⟨0, by omega⟩
  let Uf : Finset (StarUnionVert t m) :=
    starUnionActive t m (t - 3) ∪ {.inl ⟨s0, ⟨0, by omega⟩⟩, .inl ⟨s0, ⟨1, by omega⟩⟩}
  have hiter_prev :
      G.bootstrapIter H (t - 3) = starUnionAddUniv t m (starUnionActive t m (t - 3)) :=
    starUnionGraph_bootstrapIter_eq ht hm (t - 3) le_rfl
  have hiter_penult : G.bootstrapIter H (t - 2) = starUnionAddUniv t m Uf := by
    rw [show t - 2 = (t - 3) + 1 by omega, bootstrapIter_succ, hiter_prev]
    ext u v
    rw [bootstrapStep_starGraph_adj_iff _ (by omega),
      starUnionAddUniv_degree_active_cases (j := t - 3) ht hm le_rfl,
      starUnionAddUniv_degree_active_cases (j := t - 3) ht hm le_rfl]
    simp only [starUnionAddUniv_adj, true_and]
    have hmem_iff : ∀ z : StarUnionVert t m,
        z ∈ starUnionActive t m (t - 3 + 1) ∨
          (∃ x : Fin 2, z = .inl ⟨⟨0, by omega⟩, x⟩) ↔ z ∈ Uf := by
      intro z
      simp only [Uf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_starUnionActive]
      constructor
      · rintro (⟨s, x, rfl, hx, hs⟩ | ⟨x, rfl⟩)
        · by_cases hs0 : s.1 = 0
          · have hss : s = s0 := Fin.ext hs0
            subst hss
            exact .inr (.inl (by congr 2; exact Fin.ext hx))
          · exact .inl ⟨s, x, rfl, hx, by omega⟩
        · fin_cases x
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
      · rintro (⟨s, x, rfl, hx, hs⟩ | rfl | rfl)
        · exact .inl ⟨s, x, rfl, hx, by omega⟩
        · exact .inr ⟨0, rfl⟩
        · exact .inr ⟨1, rfl⟩
    simp only [hmem_iff]
    have hsub : starUnionActive t m (t - 3) ⊆ Uf := Finset.subset_union_left
    constructor
    · rintro ((h | ⟨hne, hu | hv⟩) | ⟨hne, hu | hv⟩)
      exacts [.inl h, .inr ⟨hne, .inl (hsub hu)⟩, .inr ⟨hne, .inr (hsub hv)⟩,
        .inr ⟨hne, .inl hu⟩, .inr ⟨hne, .inr hv⟩]
    · rintro (h | ⟨hne, hu | hv⟩)
      exacts [.inl (.inl h), .inr ⟨hne, .inl hu⟩, .inr ⟨hne, .inr hv⟩]
  let w₀ : StarUnionVert t m := .inr ⟨0, by omega⟩
  let w₁ : StarUnionVert t m := .inr ⟨1, by omega⟩
  have hw_not_Uf : ∀ w : Fin m, (.inr w : StarUnionVert t m) ∉ Uf := fun w hw ↦ by
    simp only [Uf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_starUnionActive] at hw
    rcases hw with ⟨_, _, h, _, _⟩ | h | h <;> cases h
  have hnot_adj : ¬ (G.bootstrapIter H (t - 2)).Adj w₀ w₁ := by
    rw [hiter_penult, starUnionAddUniv_adj]
    simp [starUnionGraph, w₀, w₁, hw_not_Uf]
  have hUf_card : Uf.card = t - 1 := by
    have hdisj : Disjoint (starUnionActive t m (t - 3))
        ({.inl ⟨s0, ⟨0, by omega⟩⟩, .inl ⟨s0, ⟨1, by omega⟩⟩} : Finset (StarUnionVert t m)) := by
      rw [Finset.disjoint_right]; intro z hz hmem
      obtain ⟨s, x, heq, -, hs⟩ := mem_starUnionActive.mp hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · have hs0 : s0 = s := (Sigma.mk.inj_iff.mp (Sum.inl.inj heq)).1
        rw [← hs0] at hs; simp [s0] at hs; omega
      · have hs0 : s0 = s := (Sigma.mk.inj_iff.mp (Sum.inl.inj heq)).1
        rw [← hs0] at hs; simp [s0] at hs; omega
    have hne01 : (.inl ⟨s0, ⟨0, by omega⟩⟩ : StarUnionVert t m) ≠ .inl ⟨s0, ⟨1, by omega⟩⟩ := by
      intro h
      have h1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)
      simp at h1
    rw [Finset.card_union_of_disjoint hdisj, card_starUnionActive (by omega),
      Finset.card_pair hne01]
    omega
  have hdeg_w0 : t - 2 ≤ (starUnionAddUniv t m Uf).degree w₀ := by
    rw [← card_neighborFinset_eq_degree,
      starUnionAddUniv_neighborFinset_of_notMem Uf (hw_not_Uf _)]
    calc t - 2 ≤ Uf.card := by omega
      _ ≤ ((starUnionGraph t m).neighborFinset w₀ ∪ Uf).card :=
        Finset.card_le_card Finset.subset_union_right
  have hadj_next : (G.bootstrapIter H (t - 2 + 1)).Adj w₀ w₁ := by
    rw [bootstrapIter_succ, hiter_penult, bootstrapStep_starGraph_adj_iff _ (by omega)]
    exact .inr ⟨fun h ↦ by have := congrArg Fin.val (Sum.inr.inj h); simp at this, .inl hdeg_w0⟩
  change t - 1 ≤ G.bootstrapTime H
  by_contra! hlt
  have hstab := bootstrapTime_le_iff.mp (by omega : G.bootstrapTime H ≤ t - 2)
  exact hnot_adj (hstab ▸ hadj_next)

/-- For `t ≥ 1` (`[NeZero t]`) and every `n ≥ t.choose 2 + 1`, the extremal bootstrap running time
of the `t`-vertex star `starGraph (0 : Fin t)` equals `t - 1`. -/
theorem maxBootstrapTime_starGraph_eq_of_le {t n : ℕ} [NeZero t] (hn : t.choose 2 + 1 ≤ n) :
    maxBootstrapTime (starGraph (0 : Fin t)) n = t - 1 := by
  refine le_antisymm (maxBootstrapTime_starGraph_le n) ?_
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero (NeZero.ne t)
  rcases (by omega : t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | ht3
  · exact Nat.zero_le _
  · have hn2 : 2 ≤ n := by simpa using hn
    refine le_maxBootstrapTime_iff.mpr ⟨(⊥ : SimpleGraph (Fin n)), ?_⟩
    by_contra! hlt
    have hstab : (⊥ : SimpleGraph (Fin n)) =
        (⊥ : SimpleGraph (Fin n)).bootstrapStep (starGraph (0 : Fin 2)) := by
      simpa using bootstrapTime_le_iff.mp (by omega :
        (⊥ : SimpleGraph (Fin n)).bootstrapTime (starGraph (0 : Fin 2)) ≤ 0)
    have hadj : ((⊥ : SimpleGraph (Fin n)).bootstrapStep (starGraph (0 : Fin 2))).Adj
        ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [bootstrapStep_starGraph_adj_iff _ le_rfl]
      exact .inr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, .inl (Nat.zero_le _)⟩
    rw [← hstab] at hadj; exact hadj
  · have hch1 : 1 ≤ t.choose 2 := by
      calc 1 = (2).choose 2 := rfl
        _ ≤ t.choose 2 := Nat.choose_le_choose 2 (by omega)
    let m : ℕ := n - (t.choose 2 - 1)
    have hm : 2 ≤ m := by omega
    have hcard : Nat.card (StarUnionVert t m) = n := by
      rw [Nat.card_eq_fintype_card, card_starUnionVert ht3 m]; omega
    exact (starUnionGraph_bootstrapTime_ge ht3 hm).trans
      (bootstrapTime_le_maxBootstrapTime_of_card hcard (starUnionGraph t m) _)

/-- For `t ≥ 1` (`[NeZero t]`), the extremal bootstrap running time of the `t`-vertex star
`starGraph (0 : Fin t)` equals `t - 1` for all sufficiently large `n`. -/
theorem maxBootstrapTime_starGraph_eq_eventually {t : ℕ} [NeZero t] :
    ∀ᶠ n in Filter.atTop, maxBootstrapTime (starGraph (0 : Fin t)) n = t - 1 :=
  Filter.eventually_atTop.mpr ⟨t.choose 2 + 1, fun _ hn ↦ maxBootstrapTime_starGraph_eq_of_le hn⟩

end StarExample

/-! ### 3. Disconnected Triangle-Bridge Counterexample -/

section TrianglesCounterexample

/-- The `9`-vertex disconnected graph `K_3 ⊔ (K_3 - K_3)`: triangles on `{0, 1, 2}`, `{3, 4, 5}`,
and `{6, 7, 8}` together with the single bridge edge between `3` and `6`. -/
def trianglesCounterexampleGraph : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ (u.1 / 3 = v.1 / 3 ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.trianglesCounterexampleGraph`. -/
lemma trianglesCounterexampleGraph_def :
    trianglesCounterexampleGraph =
      { Adj := fun u v ↦ u ≠ v ∧ (u.1 / 3 = v.1 / 3 ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3))
        symm := trianglesCounterexampleGraph.symm
        loopless := trianglesCounterexampleGraph.loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.trianglesCounterexampleGraph`. -/
@[simp, grind =]
theorem trianglesCounterexampleGraph_adj {u v : Fin 9} :
    trianglesCounterexampleGraph.Adj u v ↔
      u ≠ v ∧ (u.1 / 3 = v.1 / 3 ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3)) := Iff.rfl

/-- Decidability of adjacency for `SimpleGraph.trianglesCounterexampleGraph`. -/
instance : DecidableRel trianglesCounterexampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u.1 / 3 = v.1 / 3 ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3))))

private lemma trianglesCounterexampleGraph_degree (v : Fin 9) :
    trianglesCounterexampleGraph.degree v = if v = 3 ∨ v = 6 then 3 else 2 := by
  fin_cases v <;> decide

/-- The minimum degree of `SimpleGraph.trianglesCounterexampleGraph` equals `2`. -/
theorem trianglesCounterexampleGraph_minDegree :
    trianglesCounterexampleGraph.minDegree = 2 := by
  refine le_antisymm ?_ ?_
  · calc trianglesCounterexampleGraph.minDegree
      _ ≤ trianglesCounterexampleGraph.degree 0 :=
        trianglesCounterexampleGraph.minDegree_le_degree 0
      _ = 2 := by simp [trianglesCounterexampleGraph_degree]
  · obtain ⟨v, hv⟩ := trianglesCounterexampleGraph.exists_minimal_degree_vertex
    rw [hv, trianglesCounterexampleGraph_degree]; split_ifs <;> omega

/-- The maximum degree of `SimpleGraph.trianglesCounterexampleGraph` equals `3`. -/
theorem trianglesCounterexampleGraph_maxDegree :
    trianglesCounterexampleGraph.maxDegree = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := trianglesCounterexampleGraph.exists_maximal_degree_vertex
    rw [hv, trianglesCounterexampleGraph_degree]; split_ifs <;> omega
  · calc 3 = trianglesCounterexampleGraph.degree 3 := by simp [trianglesCounterexampleGraph_degree]
      _ ≤ trianglesCounterexampleGraph.maxDegree :=
        trianglesCounterexampleGraph.degree_le_maxDegree 3

/-- The graph `SimpleGraph.trianglesCounterexampleGraph` is disconnected (the triangle `{0, 1, 2}`
is isolated from the rest of the graph). -/
theorem not_connected_trianglesCounterexampleGraph :
    ¬ trianglesCounterexampleGraph.Connected := by
  intro hconn
  have hwalk : ∀ {u v : Fin 9}, trianglesCounterexampleGraph.Walk u v →
      u.1 / 3 = 0 → v.1 / 3 = 0 := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      rw [trianglesCounterexampleGraph_adj] at hab
      rcases hab.2 with hdiv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · simp at ha
      · simp at ha
  obtain ⟨p⟩ := hconn 0 3
  have h3 := hwalk p (by decide)
  exact absurd h3 (by decide)

private lemma trianglesCounterexampleGraph_div_eq_of_ne_bridge {x y : Fin 9}
    (hxy : trianglesCounterexampleGraph.Adj x y) (hne : s(x, y) ≠ s(3, 6)) :
    x.1 / 3 = y.1 / 3 := by
  rw [trianglesCounterexampleGraph_adj] at hxy
  rcases hxy.2 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact absurd rfl hne
  · exact absurd Sym2.eq_swap hne

private lemma trianglesCounterexampleGraph_edge_avoid_02 {x y : Fin 9}
    (hxy : trianglesCounterexampleGraph.Adj x y) (hne : s(x, y) ≠ s(0, 2)) :
    s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ (3 ≤ x.1 ∧ 3 ≤ y.1) := by
  rw [trianglesCounterexampleGraph_adj] at hxy
  rcases hxy.2 with hdiv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hx : x.1 < 3
    · have hy : y.1 < 3 := by omega
      have hne_val : x.1 ≠ y.1 := fun h ↦ hxy.1 (Fin.ext h)
      have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 := by
        rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h | h | h
        exacts [.inl (Fin.ext h), .inr (.inl (Fin.ext h)), .inr (.inr (Fin.ext h))]
      have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 := by
        rcases (by omega : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2) with h | h | h
        exacts [.inl (Fin.ext h), .inr (.inl (Fin.ext h)), .inr (.inr (Fin.ext h))]
      rcases hx_cases with rfl | rfl | rfl <;> rcases hy_cases with rfl | rfl | rfl
      · exact absurd rfl hxy.1
      · exact .inl rfl
      · exact absurd rfl hne
      · exact .inl Sym2.eq_swap
      · exact absurd rfl hxy.1
      · exact .inr (.inl rfl)
      · exact absurd Sym2.eq_swap hne
      · exact .inr (.inl Sym2.eq_swap)
      · exact absurd rfl hxy.1
    · exact .inr (.inr ⟨by omega, by omega⟩)
  · exact .inr (.inr ⟨by decide, by decide⟩)
  · exact .inr (.inr ⟨by decide, by decide⟩)

private lemma trianglesCounterexampleGraph_exists_path2_avoiding {a b : Fin 9}
    (hab : trianglesCounterexampleGraph.Adj a b) :
    ∃ c d : Fin 9, trianglesCounterexampleGraph.Adj a c ∧ s(a, c) ≠ s(a, b) ∧
      trianglesCounterexampleGraph.Adj c d ∧ s(c, d) ≠ s(a, b) ∧ d ≠ a := by
  rw [trianglesCounterexampleGraph_adj] at hab
  rcases hab.2 with hdiv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hne_val : a.1 ≠ b.1 := fun h ↦ hab.1 (Fin.ext h)
    let c : Fin 9 := ⟨3 * (a.1 / 3) + (3 - a.1 % 3 - b.1 % 3), by omega⟩
    have hc_div : c.1 / 3 = a.1 / 3 := by dsimp only [c]; omega
    have hca : c ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp only [c] at this; omega
    have hcb : c ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp only [c] at this; omega
    refine ⟨c, b, trianglesCounterexampleGraph_adj.mpr ⟨hca.symm, .inl hc_div.symm⟩, ?_,
      trianglesCounterexampleGraph_adj.mpr ⟨hcb, .inl (hc_div.trans hdiv)⟩, ?_, hab.1.symm⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
      exacts [hcb h', hca h']
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      exacts [hca h', hcb h']
  · exact ⟨4, 5, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 8, by decide, by decide, by decide, by decide, by decide⟩

private lemma bootstrapStep_triangles_of_three_triangles {V : Type*} {L : SimpleGraph V}
    (ψ : Fin 9 ↪ V)
    (hψ : ∀ x y : Fin 9, x ≠ y → x.1 / 3 = y.1 / 3 → L.Adj (ψ x) (ψ y)) :
    (L.bootstrapStep trianglesCounterexampleGraph).Adj (ψ 3) (ψ 6) :=
  bootstrapStep_adj.mpr (.inr ⟨3, 6, by decide, ψ, rfl, rfl, fun x y hxy hne ↦
    hψ x y hxy.ne (trianglesCounterexampleGraph_div_eq_of_ne_bridge hxy hne)⟩)

private lemma triangles_perm_block_swap (i j : Fin 9) (hij : i.1 / 3 ≠ j.1 / 3) :
    ∃ σ : Fin 9 ↪ Fin 9, σ 3 = i ∧ σ 6 = j ∧
      ∀ x y : Fin 9, x.1 / 3 = y.1 / 3 → (σ x).1 / 3 = (σ y).1 / 3 := by
  let b₁ : Fin 3 := ⟨i.1 / 3, by omega⟩
  let r₁ : Fin 3 := ⟨i.1 % 3, by omega⟩
  let b₂ : Fin 3 := ⟨j.1 / 3, by omega⟩
  let r₂ : Fin 3 := ⟨j.1 % 3, by omega⟩
  let b₃ : Fin 3 := ⟨3 - i.1 / 3 - j.1 / 3, by omega⟩
  let bp : Fin 3 → Fin 3 := ![b₃, b₁, b₂]
  have hbp_inj : Function.Injective bp := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | (have h := congrArg Fin.val hab; simp [bp, b₁, b₂, b₃] at h; omega)
  let rmap : Fin 3 → Fin 3 → Fin 3 := fun q r ↦
    if q = 1 then Equiv.swap 0 r₁ r else if q = 2 then Equiv.swap 0 r₂ r else r
  have hrmap_inj : ∀ q : Fin 3, Function.Injective (rmap q) := fun q ↦ by
    dsimp only [rmap]; split_ifs
    exacts [(Equiv.swap 0 r₁).injective, (Equiv.swap 0 r₂).injective, Function.injective_id]
  let σFun : Fin 9 → Fin 9 := fun x ↦
    ⟨3 * (bp ⟨x.1 / 3, by omega⟩).1 + (rmap ⟨x.1 / 3, by omega⟩ ⟨x.1 % 3, by omega⟩).1, by
      have h1 := (bp ⟨x.1 / 3, by omega⟩).2
      have h2 := (rmap ⟨x.1 / 3, by omega⟩ ⟨x.1 % 3, by omega⟩).2
      omega⟩
  have hdiv : ∀ x : Fin 9, (σFun x).1 / 3 = (bp ⟨x.1 / 3, by omega⟩).1 := fun x ↦ by
    dsimp only [σFun]
    have h2 := (rmap ⟨x.1 / 3, by omega⟩ ⟨x.1 % 3, by omega⟩).2
    omega
  have hmod : ∀ x : Fin 9,
      (σFun x).1 % 3 = (rmap ⟨x.1 / 3, by omega⟩ ⟨x.1 % 3, by omega⟩).1 := fun x ↦ by
    dsimp only [σFun]
    have h2 := (rmap ⟨x.1 / 3, by omega⟩ ⟨x.1 % 3, by omega⟩).2
    omega
  have hσ_inj : Function.Injective σFun := fun x y hxy ↦ by
    have hq : (⟨x.1 / 3, by omega⟩ : Fin 3) = ⟨y.1 / 3, by omega⟩ :=
      hbp_inj (Fin.ext (by rw [← hdiv x, ← hdiv y, hxy]))
    have hr : (⟨x.1 % 3, by omega⟩ : Fin 3) = ⟨y.1 % 3, by omega⟩ := by
      apply hrmap_inj ⟨x.1 / 3, by omega⟩
      apply Fin.ext
      rw [← hmod x, hq, ← hmod y, hxy]
    have hq' := congrArg Fin.val hq; have hr' := congrArg Fin.val hr
    dsimp only at hq' hr'
    exact Fin.ext (by omega)
  refine ⟨⟨σFun, hσ_inj⟩, ?_, ?_, fun x y hxy ↦ ?_⟩
  · apply Fin.ext
    change 3 * (bp 1).1 + (rmap 1 0).1 = i.1
    have hbp1 : bp 1 = b₁ := rfl
    have hrm1 : rmap 1 0 = r₁ := by simp [rmap]
    rw [hbp1, hrm1]; dsimp only [b₁, r₁]; omega
  · apply Fin.ext
    change 3 * (bp 2).1 + (rmap 2 0).1 = j.1
    have hbp2 : bp 2 = b₂ := rfl
    have hrm2 : rmap 2 0 = r₂ := by simp [rmap]
    rw [hbp2, hrm2]; dsimp only [b₂, r₂]; omega
  · dsimp only [Function.Embedding.coeFn_mk]
    rw [hdiv x, hdiv y]
    have hq : (⟨x.1 / 3, by omega⟩ : Fin 3) = ⟨y.1 / 3, by omega⟩ := Fin.ext hxy
    rw [hq]

private lemma triangles_clique_at_step_of_copy {V : Type*} {G₁ : SimpleGraph V}
    (φ : Fin 9 ↪ V)
    (hφ : ∀ ⦃x y : Fin 9⦄, trianglesCounterexampleGraph.Adj x y → G₁.Adj (φ x) (φ y)) :
    (G₁.bootstrapStep trianglesCounterexampleGraph).IsClique (Set.range φ) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (congrArg φ h)
  by_cases hdiv : i.1 / 3 = j.1 / 3
  · exact le_bootstrapStep _ _ (hφ (trianglesCounterexampleGraph_adj.mpr ⟨hij, .inl hdiv⟩))
  obtain ⟨σ, hσ3, hσ6, hσ_div⟩ := triangles_perm_block_swap i j hdiv
  have hadj := bootstrapStep_triangles_of_three_triangles (L := G₁) (σ.trans φ) fun x y hxy hd ↦
    hφ (trianglesCounterexampleGraph_adj.mpr ⟨σ.injective.ne hxy, .inl (hσ_div x y hd)⟩)
  simpa [hσ3, hσ6] using hadj

private lemma triangles_p3_closure {V : Type*} {L : SimpleGraph V} {K : Finset V}
    (hKcl : L.IsClique (K : Set V)) (hKcard : K.card = 9) {u x v : V}
    (hux : L.Adj u x) (hxv : L.Adj x v) (huv : u ≠ v) :
    (L.bootstrapStep trianglesCounterexampleGraph).Adj u v := by
  classical
  let T : Finset V := {u, x, v}
  have hTcard : T.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (by simp))))
  have hrem_card : 6 ≤ (K \ T).card := by
    have := Finset.le_card_sdiff T K; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrem_card
  let eB : Fin 6 ≃ B := Fintype.equivOfCardEq (by simp [hBcard])
  have hB_not_T : ∀ z : Fin 6, (eB z).1 ∉ T := fun z ↦ (Finset.mem_sdiff.mp (hBsub (eB z).2)).2
  have hB_in_K : ∀ z : Fin 6, (eB z).1 ∈ K := fun z ↦ (Finset.mem_sdiff.mp (hBsub (eB z).2)).1
  let ψFun : Fin 9 → V := fun i ↦
    if i.1 = 0 then u else if i.1 = 1 then x else if i.1 = 2 then v
    else (eB ⟨i.1 - 3, by omega⟩).1
  have hψ0 : ψFun 0 = u := by simp [ψFun]
  have hψ1 : ψFun 1 = x := by simp [ψFun]
  have hψ2 : ψFun 2 = v := by simp [ψFun]
  have hψ_ge : ∀ i : Fin 9, (hi : 3 ≤ i.1) → ψFun i = (eB ⟨i.1 - 3, by omega⟩).1 := fun i hi ↦ by
    dsimp only [ψFun]; split_ifs <;> first | omega | rfl
  have hu_mem : u ∈ T := Finset.mem_insert_self u _
  have hx_mem : x ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self x _)
  have hv_mem : v ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hψ_inj : Function.Injective ψFun := fun i j hij ↦ by
    dsimp only [ψFun] at hij
    split_ifs at hij with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1'' hj2''
    · exact Fin.ext (by omega)
    · exact absurd hij hux.ne
    · exact absurd hij huv
    · exact absurd (hij ▸ hu_mem) (hB_not_T _)
    · exact absurd hij.symm hux.ne
    · exact Fin.ext (by omega)
    · exact absurd hij hxv.ne
    · exact absurd (hij ▸ hx_mem) (hB_not_T _)
    · exact absurd hij.symm huv
    · exact absurd hij.symm hxv.ne
    · exact Fin.ext (by omega)
    · exact absurd (hij ▸ hv_mem) (hB_not_T _)
    · exact absurd (hij.symm ▸ hu_mem) (hB_not_T _)
    · exact absurd (hij.symm ▸ hx_mem) (hB_not_T _)
    · exact absurd (hij.symm ▸ hv_mem) (hB_not_T _)
    · have := congrArg Fin.val (eB.injective (Subtype.ext hij)); simp at this
      exact Fin.ext (by omega)
  refine bootstrapStep_adj.mpr
    (.inr ⟨0, 2, by decide, ⟨ψFun, hψ_inj⟩, hψ0, hψ2, fun p q hpq hne ↦ ?_⟩)
  dsimp only [Function.Embedding.coeFn_mk]
  rcases trianglesCounterexampleGraph_edge_avoid_02 hpq hne with h01 | h12 | ⟨hp3, hq3⟩
  · rcases Sym2.eq_iff.mp h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hψ0.symm ▸ hψ1.symm ▸ hux, hψ1.symm ▸ hψ0.symm ▸ hux.symm]
  · rcases Sym2.eq_iff.mp h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hψ1.symm ▸ hψ2.symm ▸ hxv, hψ2.symm ▸ hψ1.symm ▸ hxv.symm]
  · rw [hψ_ge p hp3, hψ_ge q hq3]
    exact hKcl (hB_in_K _) (hB_in_K _) (by
      rw [← hψ_ge p hp3, ← hψ_ge q hq3]; exact hψ_inj.ne hpq.ne)

private lemma triangles_merge_disjoint_triangles {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {K : Finset V} (hKcl : L.IsClique (K : Set V)) (hKcard : K.card = 9)
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : L.Adj u₀ u₁) (hu02 : L.Adj u₀ u₂) (hu12 : L.Adj u₁ u₂)
    (hv01 : L.Adj v₀ v₁) (hv02 : L.Adj v₀ v₂) (hv12 : L.Adj v₁ v₂)
    (hdisj : Disjoint ({u₀, u₁, u₂} : Finset V) ({v₀, v₁, v₂} : Finset V)) :
    (L.bootstrapStep trianglesCounterexampleGraph).Adj u₀ v₀ := by
  let U3 : Finset V := {u₀, u₁, u₂}
  let V3 : Finset V := {v₀, v₁, v₂}
  let fU : Fin 3 → V := ![u₀, u₁, u₂]
  let fV : Fin 3 → V := ![v₀, v₁, v₂]
  have hfU_mem : ∀ a : Fin 3, fU a ∈ U3 := fun a ↦ by fin_cases a <;> simp [fU, U3]
  have hfV_mem : ∀ a : Fin 3, fV a ∈ V3 := fun a ↦ by fin_cases a <;> simp [fV, V3]
  have hfU_adj : ∀ a b : Fin 3, a ≠ b → L.Adj (fU a) (fU b) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [fU] <;>
      first | exact absurd rfl hab | exact hu01 | exact hu01.symm | exact hu02 | exact hu02.symm |
        exact hu12 | exact hu12.symm
  have hfV_adj : ∀ a b : Fin 3, a ≠ b → L.Adj (fV a) (fV b) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [fV] <;>
      first | exact absurd rfl hab | exact hv01 | exact hv01.symm | exact hv02 | exact hv02.symm |
        exact hv12 | exact hv12.symm
  have hfU_inj : Function.Injective fU := fun a b hab ↦ by
    by_contra hne; exact (hfU_adj a b hne).ne hab
  have hfV_inj : Function.Injective fV := fun a b hab ↦ by
    by_contra hne; exact (hfV_adj a b hne).ne hab
  let S6 : Finset V := U3 ∪ V3
  have hS6_le : S6.card ≤ 6 := by
    have hU : U3.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))
    have hV : V3.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))
    exact (Finset.card_union_le U3 V3).trans (by omega)
  have hrem_card : 3 ≤ (K \ S6).card := by
    have := Finset.le_card_sdiff S6 K; omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hrem_card
  let eA : Fin 3 ≃ A := Fintype.equivOfCardEq (by simp [hAcard])
  have hA_not : ∀ z : Fin 3, (eA z).1 ∉ S6 := fun z ↦ (Finset.mem_sdiff.mp (hAsub (eA z).2)).2
  have hA_in : ∀ z : Fin 3, (eA z).1 ∈ K := fun z ↦ (Finset.mem_sdiff.mp (hAsub (eA z).2)).1
  let ψFun : Fin 9 → V := fun i ↦
    if h1 : i.1 < 3 then (eA ⟨i.1, h1⟩).1
    else if h2 : i.1 < 6 then fU ⟨i.1 - 3, by omega⟩
    else fV ⟨i.1 - 6, by omega⟩
  have hψ_0 : ∀ i : Fin 9, (hi : i.1 < 3) → ψFun i = (eA ⟨i.1, hi⟩).1 := fun i hi ↦ by
    simp [ψFun, hi]
  have hψ_1 : ∀ i : Fin 9, 3 ≤ i.1 → (h2 : i.1 < 6) → ψFun i = fU ⟨i.1 - 3, by omega⟩ :=
    fun i h1 h2 ↦ by
      have hn : ¬ i.1 < 3 := by omega
      simp [ψFun, hn, h2]
  have hψ_2 : ∀ i : Fin 9, 6 ≤ i.1 → ψFun i = fV ⟨i.1 - 6, by omega⟩ := fun i h1 ↦ by
    have hn1 : ¬ i.1 < 3 := by omega
    have hn2 : ¬ i.1 < 6 := by omega
    simp [ψFun, hn1, hn2]
  have hψ_inj : Function.Injective ψFun := fun i j hij ↦ by
    by_cases hi1 : i.1 < 3 <;> by_cases hj1 : j.1 < 3
    · rw [hψ_0 i hi1, hψ_0 j hj1] at hij
      have hval := congrArg Fin.val (eA.injective (Subtype.ext hij))
      exact Fin.ext hval
    · rw [hψ_0 i hi1] at hij
      by_cases hj2 : j.1 < 6
      · rw [hψ_1 j (by omega) hj2] at hij
        exact absurd (hij ▸ Finset.mem_union_left V3 (hfU_mem _)) (hA_not _)
      · rw [hψ_2 j (by omega)] at hij
        exact absurd (hij ▸ Finset.mem_union_right U3 (hfV_mem _)) (hA_not _)
    · rw [hψ_0 j hj1] at hij
      by_cases hi2 : i.1 < 6
      · rw [hψ_1 i (by omega) hi2] at hij
        exact absurd (hij.symm ▸ Finset.mem_union_left V3 (hfU_mem _)) (hA_not _)
      · rw [hψ_2 i (by omega)] at hij
        exact absurd (hij.symm ▸ Finset.mem_union_right U3 (hfV_mem _)) (hA_not _)
    · by_cases hi2 : i.1 < 6 <;> by_cases hj2 : j.1 < 6
      · rw [hψ_1 i (by omega) hi2, hψ_1 j (by omega) hj2] at hij
        have := congrArg Fin.val (hfU_inj hij); simp at this; exact Fin.ext (by omega)
      · rw [hψ_1 i (by omega) hi2, hψ_2 j (by omega)] at hij
        exact absurd (hij ▸ hfU_mem _) (Finset.disjoint_right.mp hdisj (hfV_mem _))
      · rw [hψ_2 i (by omega), hψ_1 j (by omega) hj2] at hij
        exact absurd (hij.symm ▸ hfU_mem _) (Finset.disjoint_right.mp hdisj (hfV_mem _))
      · rw [hψ_2 i (by omega), hψ_2 j (by omega)] at hij
        have := congrArg Fin.val (hfV_inj hij); simp at this; exact Fin.ext (by omega)
  have hadj :=
    bootstrapStep_triangles_of_three_triangles (L := L) ⟨ψFun, hψ_inj⟩ fun x y hxy hd ↦ by
      dsimp only [Function.Embedding.coeFn_mk]
      by_cases hx1 : x.1 < 3
      · have hy1 : y.1 < 3 := by omega
        rw [hψ_0 x hx1, hψ_0 y hy1]
        exact hKcl (hA_in _) (hA_in _)
          (by rw [← hψ_0 x hx1, ← hψ_0 y hy1]; exact hψ_inj.ne hxy)
      · by_cases hx2 : x.1 < 6
        · have hy1 : 3 ≤ y.1 := by omega
          have hy2 : y.1 < 6 := by omega
          rw [hψ_1 x (by omega) hx2, hψ_1 y hy1 hy2]
          exact hfU_adj _ _ fun h ↦
            hxy (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        · have hy1 : 6 ≤ y.1 := by omega
          rw [hψ_2 x (by omega), hψ_2 y hy1]
          exact hfV_adj _ _ fun h ↦
            hxy (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
  have h3 : ψFun 3 = u₀ := by rw [hψ_1 3 (by decide) (by decide)]; rfl
  have h6 : ψFun 6 = v₀ := by rw [hψ_2 6 (by decide)]; rfl
  simpa [h3, h6] using hadj

private lemma triangles_bootstrapTime_le_four {V : Type*} (G : SimpleGraph V) :
    G.bootstrapTime trianglesCounterexampleGraph ≤ 4 := by
  classical
  let H := trianglesCounterexampleGraph
  by_cases h0 : G = G.bootstrapStep H
  · exact (bootstrapTime_le_of_iter_eq (i := 0) h0).trans (Nat.zero_le 4)
  obtain ⟨φ, hφ⟩ := exists_copy_of_ne_bootstrapStep h0
  let G₂ := G.bootstrapIter H 2
  let G₃ := G.bootstrapIter H 3
  let G₄ := G.bootstrapIter H 4
  let K : Finset V := Finset.univ.image φ
  have hKcard : K.card = 9 := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
  have hKcl₂ : G₂.IsClique (K : Set V) := by
    have hcoe : (K : Set V) = Set.range φ := by ext z; simp [K]
    rw [hcoe]
    exact triangles_clique_at_step_of_copy φ hφ
  have hKcl₃ : G₃.IsClique (K : Set V) := hKcl₂.mono (le_bootstrapStep G₂ H)
  let S : Set V := {v | ∃ a b : V, v ≠ b ∧ a ≠ b ∧
    ((G₂.Adj v a ∧ G₂.Adj v b) ∨ (G₂.Adj v a ∧ G₂.Adj a b))}
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ G₂.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S)
      symm := ⟨fun _ _ h ↦ h.imp (fun h' ↦ h'.symm) (fun ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun h' ↦ G₂.loopless.irrefl _ h') (fun ⟨hne, _⟩ ↦ hne rfl)⟩ }
  have hG₂F : G₂ ≤ F := fun _ _ h ↦ .inl h
  have hnotS_adj : ∀ {x y : V}, x ∉ S → F.Adj x y → G₂.Adj x y ∧ y ∉ S := by
    intro x y hx hxy
    have hG₂xy : G₂.Adj x y := hxy.elim id fun ⟨_, hx', _⟩ ↦ absurd hx' hx
    refine ⟨hG₂xy, fun hy ↦ hx ?_⟩
    obtain ⟨a, b, hyb, hab, ⟨hya, hyb'⟩ | ⟨hya, hab'⟩⟩ := hy
    · by_cases hax : a = x
      · subst hax; exact ⟨y, b, hab, hyb'.ne, .inr ⟨hG₂xy, hyb'⟩⟩
      · exact ⟨y, a, fun h ↦ hax h.symm, hya.ne, .inr ⟨hG₂xy, hya⟩⟩
    · by_cases hax : a = x
      · subst hax; exact ⟨y, b, hab'.ne, hyb, .inl ⟨hG₂xy, hab'⟩⟩
      · exact ⟨y, a, fun h ↦ hax h.symm, hya.ne, .inr ⟨hG₂xy, hya⟩⟩
  have hnotS_no_path2 : ∀ {x c d : V}, x ∉ S → F.Adj x c → F.Adj c d → d ≠ x → False := by
    intro x c d hx hxc hcd hdx
    obtain ⟨hGxc, hc⟩ := hnotS_adj hx hxc
    obtain ⟨hGcd, -⟩ := hnotS_adj hc hcd
    exact hx ⟨c, d, hdx.symm, hGcd.ne, .inr ⟨hGxc, hGcd⟩⟩
  have hF_stable : F.IsBootstrapStable H := by
    rw [isBootstrapStable_iff]
    refine le_antisymm ?_ (le_bootstrapStep F H)
    intro u v huv
    by_cases hFuv : F.Adj u v
    · exact hFuv
    rw [bootstrapStep_adj] at huv
    rcases huv with h | ⟨a, b, hab, ψ, rfl, rfl, hψ⟩
    · exact absurd h hFuv
    exfalso
    have hnot_both : ¬ (ψ a ∈ S ∧ ψ b ∈ S) := fun ⟨ha, hb⟩ ↦
      hFuv (.inr ⟨ψ.injective.ne hab.ne, ha, hb⟩)
    by_cases ha : ψ a ∈ S
    · have hb : ψ b ∉ S := fun hb ↦ hnot_both ⟨ha, hb⟩
      obtain ⟨c, d, hbc, hne1, hcd, hne2, hdb⟩ :=
        trianglesCounterexampleGraph_exists_path2_avoiding hab.symm
      exact hnotS_no_path2 hb (hψ hbc (by simpa [Sym2.eq_swap] using hne1))
        (hψ hcd (by simpa [Sym2.eq_swap] using hne2)) (ψ.injective.ne hdb)
    · obtain ⟨c, d, hac, hne1, hcd, hne2, hda⟩ :=
        trianglesCounterexampleGraph_exists_path2_avoiding hab
      exact hnotS_no_path2 ha (hψ hac hne1) (hψ hcd hne2) (ψ.injective.ne hda)
  have hS_tri : ∀ v ∈ S, ∃ a b : V, G₃.Adj v a ∧ G₃.Adj v b ∧ G₃.Adj a b := by
    intro v hv
    obtain ⟨a, b, hvb, hab, ⟨hva, hvb'⟩ | ⟨hva, hab'⟩⟩ := hv
    · exact ⟨a, b, le_bootstrapStep _ _ hva, le_bootstrapStep _ _ hvb',
        triangles_p3_closure hKcl₂ hKcard hva.symm hvb' hab⟩
    · exact ⟨a, b, le_bootstrapStep _ _ hva,
        triangles_p3_closure hKcl₂ hKcard hva hab' hvb, le_bootstrapStep _ _ hab'⟩
  have hFG₄ : F ≤ G₄ := by
    intro u v huv
    rcases huv with hG₂uv | ⟨huv, hu, hv⟩
    · exact G.bootstrapIter_mono_nat H (by decide : 2 ≤ 4) hG₂uv
    obtain ⟨a₁, b₁, hua₁, hub₁, ha₁b₁⟩ := hS_tri u hu
    obtain ⟨a₂, b₂, hva₂, hvb₂, ha₂b₂⟩ := hS_tri v hv
    by_cases hdisj : Disjoint ({u, a₁, b₁} : Finset V) ({v, a₂, b₂} : Finset V)
    · exact triangles_merge_disjoint_triangles hKcl₃ hKcard hua₁ hub₁ ha₁b₁ hva₂ hvb₂ ha₂b₂ hdisj
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨w, hw1, hw2⟩ := hdisj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    by_cases hwu : w = u
    · subst hwu
      rcases hw2 with rfl | rfl | rfl
      exacts [absurd rfl huv, le_bootstrapStep _ _ hva₂.symm, le_bootstrapStep _ _ hvb₂.symm]
    by_cases hwv : w = v
    · subst hwv
      rcases hw1 with rfl | rfl | rfl
      exacts [absurd rfl huv, le_bootstrapStep _ _ hua₁, le_bootstrapStep _ _ hub₁]
    have huw : G₃.Adj u w := by
      rcases hw1 with rfl | rfl | rfl
      exacts [absurd rfl hwu, hua₁, hub₁]
    have hwv' : G₃.Adj w v := by
      rcases hw2 with rfl | rfl | rfl
      exacts [absurd rfl hwv, hva₂.symm, hvb₂.symm]
    exact triangles_p3_closure hKcl₃ hKcard huw hwv' huv
  have hG₅F : G.bootstrapIter H 5 ≤ F := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, bootstrapIter_add]
    exact bootstrapIter_le_of_isBootstrapStable hG₂F hF_stable 3
  exact bootstrapTime_le_of_iter_eq (le_antisymm (le_bootstrapStep G₄ H) (hG₅F.trans hFG₄))

/-- The disconnected `9`-vertex graph `SimpleGraph.trianglesCounterexampleGraph` has extremal
bootstrap running time at most `4`. -/
theorem maxBootstrapTime_trianglesCounterexampleGraph_le (n : ℕ) :
    maxBootstrapTime trianglesCounterexampleGraph n ≤ 4 :=
  maxBootstrapTime_le_iff.mpr fun G ↦ triangles_bootstrapTime_le_four G

end TrianglesCounterexample

end SimpleGraph
