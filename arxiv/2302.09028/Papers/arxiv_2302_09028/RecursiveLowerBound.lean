module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Fractional colorings of
   partial t-trees with no large clique", arXiv:2302.09028, https://arxiv.org/abs/2302.09028,
   DOI: https://doi.org/10.1016/j.disc.2025.114495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_09028/README.md.
-/

public import Papers.arxiv_2302_09028.GameEquivalence

/-!
# Recursive Lower Bounds for Fractional Colorings of Partial $t$-Trees (`arXiv:2302.09028`)

This module formalizes the extremal fractional chromatic function $f(t, \omega)$ on graphs of
treewidth $t$ and clique number at most $\omega$, the vertex-intersection measure bound inside
Bob's online strategy, the recursive lower bound for $f(t, \omega)$ when
$\frac{t+1}{2} \le \omega \le t$, and the harmonic-sum lower bound from Section 4 of Peter
Bradshaw, *Fractional colorings of partial $t$-trees with no large clique*
(`Fractional.tex`, `arXiv:2302.09028`), under standard Lean axioms.

## Main declarations

- **Extremal function $f(t, \omega)$**: `maxFracChrom`, `maxFracChrom_def`,
  `fractionalChromaticNumber_le_maxFracChrom`, `maxFracChrom_le_iff`, `maxFracChrom_nonneg`,
  `maxFracChrom_le_add_one`, `maxFracChrom_zero_of_one_le`, `natCast_le_maxFracChrom`,
  `maxFracChrom_succ_self`, `exists_graph_treewidth_eq_cliqueNum_eq_gt`,
  `not_exists_treewidth_one_cliqueNum_le_one`, `maxFracChrom_one_one`.
- **Bob's game strategy & lower bounds**: `exists_vertex_volume_inter_le`,
  `exists_turn_bound_of_bob_strategy`, `maxFracChrom_ge_recursion`,
  `maxFracChrom_ge_recursion_of_div_le`, `exists_graph_fractionalChromaticNumber_ge_harmonic`,
  `maxFracChrom_ge_harmonic`.

## Source correspondence

Corresponds to Section 4 of `Fractional.tex`:
$f(t, \omega)$ (`maxFracChrom`), Claim 4.3 (`exists_vertex_volume_inter_le`),
`\label{thm:recursion}` (`exists_turn_bound_of_bob_strategy`, `maxFracChrom_ge_recursion`,
`maxFracChrom_ge_recursion_of_div_le`), and `\label{cor:fixed_r}`
(`exists_graph_fractionalChromaticNumber_ge_harmonic`, `maxFracChrom_ge_harmonic`).

## Formalization Notes

At $(t, \omega) = (1, 1)$, every finite graph with clique number at most $1$ is edgeless and hence
has treewidth $0 \ne 1$, so $\mathcal{G}_{1,1} = \emptyset$
(`not_exists_treewidth_one_cliqueNum_le_one`, `maxFracChrom_one_one`). Adding $2 \le \omega$ —
equivalently $2 \le t$ under $\frac{t+1}{2} \le \omega \le t$, matching Section 2's game domain —
repairs `\label{thm:recursion}` and `\label{cor:fixed_r}`, while defining `maxFracChrom` for all
$t : \mathbb{N}$ covers the boundary summand $f(0, 1) = 1$ (`maxFracChrom_zero_of_one_le`) when
$2\omega = t + 1$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_09028

open MeasureTheory

/-- Supremum $f(t, \omega)$ of the fractional chromatic number over all finite simple graphs of
treewidth `t` and clique number at most `ω`. -/
noncomputable def maxFracChrom (t ω : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.treewidth = t ∧ G.cliqueNum ≤ ω ∧ G.fractionalChromaticNumber = x}

/-- Definitional expansion of `maxFracChrom`. -/
theorem maxFracChrom_def (t ω : ℕ) :
    maxFracChrom t ω = sSup {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.treewidth = t ∧ G.cliqueNum ≤ ω ∧ G.fractionalChromaticNumber = x} := by rfl

private lemma exists_fin_graph_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (G' : SimpleGraph (Fin (Fintype.card V))), G'.treewidth = G.treewidth ∧
      G'.cliqueNum = G.cliqueNum ∧ G'.fractionalChromaticNumber = G.fractionalChromaticNumber := by
  let iso : G ≃g G.comap (Fintype.equivFin V).symm :=
    { toEquiv := Fintype.equivFin V, map_rel_iff' := by simp }
  exact ⟨_, iso.treewidth_eq.symm, (SimpleGraph.cliqueNum_congr iso).symm,
    iso.fractionalChromaticNumber_eq.symm⟩
private lemma fracChrom_le_add_one_of_treewidth_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (htw : G.treewidth = t) : G.fractionalChromaticNumber ≤ (t : ℝ) + 1 :=
  (G.fractionalChromaticNumber_le_natCast_of_colorable
    (htw ▸ G.colorable_treewidth_add_one)).trans_eq (by push_cast; ring)
private lemma bddAbove_fracChromSet (t ω : ℕ) :
    BddAbove {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.treewidth = t ∧ G.cliqueNum ≤ ω ∧ G.fractionalChromaticNumber = x} :=
  ⟨(t : ℝ) + 1, fun _ ⟨_, _, htw, _, hx⟩ ↦ hx ▸ fracChrom_le_add_one_of_treewidth_eq htw⟩
private lemma nonempty_fracChromSet {t ω : ℕ} (h : t = 0 ∨ (1 ≤ t ∧ 2 ≤ ω)) :
    {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.treewidth = t ∧ G.cliqueNum ≤ ω ∧ G.fractionalChromaticNumber = x}.Nonempty := by
  rcases h with rfl | ⟨ht, hω⟩
  · exact ⟨_, 0, ⊤, by simp [SimpleGraph.treewidth_top], by simp, rfl⟩
  · have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    obtain ⟨G', htw, hcl, _⟩ := exists_fin_graph_eq (completeBipartiteGraph (Fin t) (Fin t))
    rw [SimpleGraph.treewidth_completeBipartiteGraph_fin, min_self] at htw
    rw [SimpleGraph.cliqueNum_completeBipartiteGraph] at hcl
    exact ⟨G'.fractionalChromaticNumber, _, G', htw, hcl.trans_le hω, rfl⟩

/-- Every finite graph `G` of treewidth `t` and clique number at most `ω` has fractional chromatic
number at most `maxFracChrom t ω`. -/
theorem fractionalChromaticNumber_le_maxFracChrom {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t ω : ℕ} (htw : G.treewidth = t) (hcl : G.cliqueNum ≤ ω) :
    G.fractionalChromaticNumber ≤ maxFracChrom t ω := by
  obtain ⟨G', htw', hcl', hχ⟩ := exists_fin_graph_eq G
  exact hχ ▸ le_csSup (bddAbove_fracChromSet t ω) ⟨_, G', htw'.trans htw, hcl'.le.trans hcl, rfl⟩

/-- When `t = 0` or `1 ≤ t ∧ 2 ≤ ω`, `maxFracChrom t ω ≤ B` holds if and only if every graph of
treewidth `t` and clique number at most `ω` has fractional chromatic number at most `B`. -/
theorem maxFracChrom_le_iff {t ω : ℕ} (hne : t = 0 ∨ (1 ≤ t ∧ 2 ≤ ω)) {B : ℝ} :
    maxFracChrom t ω ≤ B ↔ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.treewidth = t → G.cliqueNum ≤ ω → G.fractionalChromaticNumber ≤ B := by
  rw [maxFracChrom_def, csSup_le_iff (bddAbove_fracChromSet t ω) (nonempty_fracChromSet hne)]
  exact ⟨fun h n G htw hcl ↦ h _ ⟨n, G, htw, hcl, rfl⟩,
    fun h _ ⟨n, G, htw, hcl, hx⟩ ↦ hx ▸ h n G htw hcl⟩

/-- `maxFracChrom t ω` is nonnegative for all `t, ω : ℕ`. -/
theorem maxFracChrom_nonneg (t ω : ℕ) : 0 ≤ maxFracChrom t ω :=
  Real.sSup_nonneg fun _ ⟨_, G, _, _, hx⟩ ↦ hx ▸ G.fractionalChromaticNumber_nonneg

/-- Every graph of treewidth `t` is `(t + 1)`-colorable, so `maxFracChrom t ω ≤ t + 1`. -/
theorem maxFracChrom_le_add_one (t ω : ℕ) : maxFracChrom t ω ≤ (t : ℝ) + 1 :=
  Real.sSup_le (fun _ ⟨_, _, htw, _, hx⟩ ↦ hx ▸ fracChrom_le_add_one_of_treewidth_eq htw)
    (by positivity)

/-- For `1 ≤ ω`, edgeless graphs have treewidth `0` and attain `maxFracChrom 0 ω = 1`. -/
theorem maxFracChrom_zero_of_one_le {ω : ℕ} (hω : 1 ≤ ω) : maxFracChrom 0 ω = 1 := by
  refine le_antisymm (by simpa using maxFracChrom_le_add_one 0 ω) ?_
  have hbot := fractionalChromaticNumber_le_maxFracChrom (G := (⊥ : SimpleGraph (Fin 1)))
    (t := 0) (ω := ω) SimpleGraph.treewidth_bot (by simpa [SimpleGraph.cliqueNum_bot] using hω)
  rwa [SimpleGraph.fractionalChromaticNumber_bot_of_nonempty] at hbot

/-- For `1 ≤ t` and `2 ≤ ω ≤ t + 1`, `K_{t,t} ⊕g K_ω` witnesses `(ω : ℝ) ≤ maxFracChrom t ω`. -/
theorem natCast_le_maxFracChrom {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (hωt : ω ≤ t + 1) :
    (ω : ℝ) ≤ maxFracChrom t ω := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let G := completeBipartiteGraph (Fin t) (Fin t) ⊕g (⊤ : SimpleGraph (Fin ω))
  have htw : G.treewidth = t := by
    rw [SimpleGraph.treewidth_sum, SimpleGraph.treewidth_completeBipartiteGraph_fin, min_self,
      SimpleGraph.treewidth_top, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  have hcl : G.cliqueNum ≤ ω := by
    rw [SimpleGraph.cliqueNum_sum_eq_max_of_finite, SimpleGraph.cliqueNum_completeBipartiteGraph,
      SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact max_le hω le_rfl
  have hle := fractionalChromaticNumber_le_maxFracChrom htw hcl
  rw [SimpleGraph.fractionalChromaticNumber_sum, SimpleGraph.fractionalChromaticNumber_top,
    Fintype.card_fin] at hle
  exact (le_max_right _ _).trans hle

/-- `K_{t+1}` has treewidth `t` and clique number `t + 1`, so `maxFracChrom t (t + 1) = t + 1`. -/
theorem maxFracChrom_succ_self (t : ℕ) : maxFracChrom t (t + 1) = (t : ℝ) + 1 := by
  refine le_antisymm (maxFracChrom_le_add_one t (t + 1)) ?_
  have hle := fractionalChromaticNumber_le_maxFracChrom (G := (⊤ : SimpleGraph (Fin (t + 1))))
    (t := t) (ω := t + 1) (by simp [SimpleGraph.treewidth_top])
    (by simp [SimpleGraph.cliqueNum_top])
  simpa [SimpleGraph.fractionalChromaticNumber_top] using hle

/-- No finite simple graph simultaneously has treewidth `1` and clique number at most `1`, because
every `K_2`-free graph is edgeless and therefore has treewidth `0`. -/
theorem not_exists_treewidth_one_cliqueNum_le_one :
    ¬ ∃ (V : Type*) (_ : Fintype V) (G : SimpleGraph V), G.treewidth = 1 ∧ G.cliqueNum ≤ 1 := by
  classical
  rintro ⟨V, _, G, htw, hcl⟩
  have hbot : G = ⊥ := by
    ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
    have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair (G.ne_of_adj hadj)
    have hcl2 : G.IsClique (({u, v} : Finset V) : Set V) := by
      simp [SimpleGraph.isClique_iff, Set.Pairwise, hadj, hadj.symm]
    have := hcl2.card_le_cliqueNum; omega
  rw [hbot, SimpleGraph.treewidth_bot] at htw; exact Nat.zero_ne_one htw

/-- At `(t, ω) = (1, 1)`, the defining set of `maxFracChrom 1 1` is empty, so
`maxFracChrom 1 1 = 0`. -/
theorem maxFracChrom_one_one : maxFracChrom 1 1 = 0 := by
  have hemp : {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.treewidth = 1 ∧ G.cliqueNum ≤ 1 ∧ G.fractionalChromaticNumber = x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨n, G, htw, hcl, _⟩ ↦
      not_exists_treewidth_one_cliqueNum_le_one ⟨Fin n, inferInstance, G, htw, hcl⟩
  rw [maxFracChrom_def, hemp, Real.sSup_empty]

/-- For `1 ≤ t`, `2 ≤ ω ≤ t + 1`, and `0 < ε`, there exists a finite graph on `Fin n` with exact
treewidth `t`, exact clique number `ω`, and fractional chromatic number strictly exceeding
`maxFracChrom t ω - ε`. -/
theorem exists_graph_treewidth_eq_cliqueNum_eq_gt {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω)
    (hωt : ω ≤ t + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.treewidth = t ∧ G.cliqueNum = ω ∧
      maxFracChrom t ω - ε < G.fractionalChromaticNumber := by
  obtain ⟨_, ⟨n₀, G₀, htw₀, hcl₀, rfl⟩, hgt⟩ :=
    exists_lt_of_lt_csSup (nonempty_fracChromSet (Or.inr ⟨ht, hω⟩))
      (by rw [← maxFracChrom_def]; linarith : maxFracChrom t ω - ε < _)
  obtain ⟨G, htw, hcl, hχ⟩ := exists_fin_graph_eq (G₀ ⊕g (⊤ : SimpleGraph (Fin ω)))
  refine ⟨_, G, ?_, ?_, ?_⟩
  · rw [htw, SimpleGraph.treewidth_sum, htw₀, SimpleGraph.treewidth_top,
      Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  · rw [hcl, SimpleGraph.cliqueNum_sum_eq_max_of_finite, SimpleGraph.cliqueNum_top,
      Nat.card_eq_fintype_card, Fintype.card_fin]; exact max_eq_right hcl₀
  · rw [hχ, SimpleGraph.fractionalChromaticNumber_sum]; exact hgt.trans_le (le_max_left _ _)

/-- If `H` is a nonempty finite simple graph, `φ` assigns measurable subsets of `ℝ` to vertices of
`H` that are pairwise disjoint across edges of `H`, and `A` is a measurable set of Lebesgue measure
`1`, then some vertex `u` satisfies `(volume (φ u ∩ A)).toReal ≤ 1 / H.fractionalChromaticNumber`.
-/
theorem exists_vertex_volume_inter_le {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) {φ : W → Set ℝ} {A : Set ℝ} (hφ : ∀ w : W, MeasurableSet (φ w))
    (hdisj : ∀ ⦃w w' : W⦄, H.Adj w w' → Disjoint (φ w) (φ w'))
    (hA : MeasurableSet A) (hvolA : volume A = 1) :
    ∃ u : W, (volume (φ u ∩ A)).toReal ≤ 1 / H.fractionalChromaticNumber := by
  by_contra! hgt
  have hχ_pos : 0 < H.fractionalChromaticNumber :=
    lt_of_lt_of_le zero_lt_one (H.one_le_hallRatio.trans H.hallRatio_le_fractionalChromaticNumber)
  let S : W → Set ℝ := fun w ↦ φ w ∩ A
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun w ↦ (volume (S w)).toReal)
  have hm_gt : 1 / H.fractionalChromaticNumber < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hgt w
  have hc_pos : 0 < m⁻¹ := inv_pos.mpr ((div_pos one_pos hχ_pos).trans hm_gt)
  have hc_lt : m⁻¹ < H.fractionalChromaticNumber := by
    simpa [one_div] using inv_strictAnti₀ (div_pos one_pos hχ_pos) hm_gt
  have hvol_S : ∀ w : W, ENNReal.ofReal m⁻¹⁻¹ ≤ volume (S w) := fun w ↦ by
    have hfin : volume (S w) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt (by simp [hvolA])).ne
    rw [inv_inv, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (Finset.inf'_le _ (Finset.mem_univ w))
  have hU_le : volume (⋃ w : W, S w) ≤ 1 :=
    (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)).trans_eq hvolA
  have hU_toReal : (volume (⋃ w : W, S w)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hU_le
  have hscaled := H.fractionalChromaticNumber_le_of_scaled hc_pos (fun w ↦ (hφ w).inter hA) hvol_S
    (fun _ _ hadj ↦ (hdisj hadj).mono Set.inter_subset_left Set.inter_subset_left)
    (hU_le.trans_lt ENNReal.one_lt_top).ne
  linarith [hscaled.trans ((mul_le_mul_of_nonneg_left hU_toReal hc_pos.le).trans_eq (mul_one _))]

private def snocEmb {p n : ℕ} (f : Fin p ↪ Fin n) : Fin (p + 1) ↪ Fin (n + 1) where
  toFun := Fin.lastCases (Fin.last n) (fun q ↦ (f q).castSucc)
  inj' a b hab := by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
    · rfl
    · exact False.elim ((Fin.castSucc_lt_last _).ne hab.symm)
    · exact False.elim ((Fin.castSucc_lt_last _).ne hab)
    · exact congrArg Fin.castSucc (f.injective ((Fin.castSucc_injective n).eq_iff.mp hab))
@[simp] private lemma snocEmb_last {p n : ℕ} (f : Fin p ↪ Fin n) :
    snocEmb f (Fin.last p) = Fin.last n := Fin.lastCases_last (motive := fun _ ↦ _)
@[simp] private lemma snocEmb_castSucc {p n : ℕ} (f : Fin p ↪ Fin n) (q : Fin p) :
    snocEmb f q.castSucc = (f q).castSucc := Fin.lastCases_castSucc (motive := fun _ ↦ _) q

private lemma play_smallClique_step {t ω : ℕ} {C : Set ℝ} {i rem : ℕ}
    {H B : SimpleGraph (Fin (t + i))} {φ : Fin (t + i) → Set ℝ} {K S : Finset (Fin (t + i))}
    (hpos : IsValidGamePosition t ω i C H B φ) (hwin : AliceWinsFrom t ω C i (rem + 1) H B φ)
    (hK : H.IsClique (K : Set (Fin (t + i)))) (hKcard : K.card ≤ t) (hSK : S ⊆ K)
    (hScf : ∀ T : Finset (Fin (t + i)), T ⊆ S → ¬ B.IsNClique ω T) :
    ∃ (H' B' : SimpleGraph (Fin (t + (i + 1)))) (φ' : Fin (t + (i + 1)) → Set ℝ),
      IsValidGamePosition t ω (i + 1) C H' B' φ' ∧ AliceWinsFrom t ω C (i + 1) rem H' B' φ' ∧
      (∀ u v, H'.Adj u.castSucc v.castSucc ↔ H.Adj u v) ∧
      (∀ u v, B'.Adj u.castSucc v.castSucc ↔ B.Adj u v) ∧
      (∀ u ∈ K, H'.Adj u.castSucc (Fin.last (t + i))) ∧
      (∀ u, B'.Adj u.castSucc (Fin.last (t + i)) ↔ u ∈ S) ∧ (∀ u, φ' u.castSucc = φ u) := by
  have hcf := attachFinCliqueGraph_cliqueFree_iff.mpr ⟨hpos.cliqueFree, hScf⟩
  obtain ⟨K', hKK', hK', A, hA, hnext⟩ :=
    aliceWinsFrom_of_smallClique hwin hpos.isTTree hK hKcard hSK hcf
  exact ⟨attachFinCliqueGraph H K', attachFinCliqueGraph B S, Fin.snoc φ A,
    isValidGamePosition_attachFinCliqueGraph hpos
      ((isLegalBobMove_iff _ _ _ _ _ _).mpr ⟨hK', hSK.trans hKK', hcf⟩) hA,
    hnext, fun _ _ ↦ attachFinCliqueGraph_adj_castSucc_castSucc,
    fun _ _ ↦ attachFinCliqueGraph_adj_castSucc_castSucc,
    fun _ hu ↦ attachFinCliqueGraph_adj_castSucc_last.mpr (hKK' hu),
    fun _ ↦ attachFinCliqueGraph_adj_castSucc_last, fun _ ↦ by simp [Fin.snoc_castSucc]⟩

private lemma exists_ordered_tTree_supergraph {n₀ t₀ ω₀ : ℕ} {H_sub : SimpleGraph (Fin n₀)}
    (hω₀ : 1 ≤ ω₀) (htw : H_sub.treewidth ≤ t₀) (hcl : H_sub.cliqueNum ≤ ω₀) :
    ∃ (d : ℕ) (T₁ G₁ : SimpleGraph (Fin d)) (emb₀ : Fin n₀ ↪ Fin d), G₁ ≤ T₁ ∧
      G₁.CliqueFree (ω₀ + 1) ∧ (∀ w w', H_sub.Adj w w' → G₁.Adj (emb₀ w) (emb₀ w')) ∧
      ∀ (p : ℕ) (hp : p < d), ∃ back : Finset (Fin p),
        (∀ q : Fin p, q ∈ back ↔ T₁.Adj ⟨q.1, by omega⟩ ⟨p, hp⟩) ∧ back.card ≤ t₀ ∧
        ∀ a ∈ back, ∀ b ∈ back, a ≠ b → T₁.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
  classical
  obtain ⟨n_T, T₀, hT₀, ⟨f_copy⟩⟩ := SimpleGraph.isPartialTTree_iff_treewidth_le.mpr htw
  obtain ⟨m₀, σ, hinit, hback⟩ := hT₀.exists_construction_ordering
  let emb₀ : Fin n₀ ↪ Fin (t₀ + m₀) :=
    ⟨fun w ↦ σ.symm (f_copy w), fun _ _ hab ↦ f_copy.injective (σ.symm.injective hab)⟩
  let T₁ := T₀.comap σ; let G₁ := H_sub.map emb₀
  have hGT : G₁ ≤ T₁ := fun x y hadj ↦ by
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj emb₀ H_sub x y).mp hadj
    change T₀.Adj (σ (σ.symm (f_copy u))) (σ (σ.symm (f_copy v)))
    rw [σ.apply_symm_apply, σ.apply_symm_apply]; exact f_copy.toHom.map_adj huv
  have hG₁_cf : G₁.CliqueFree (ω₀ + 1) := fun s hs ↦ by
    obtain ⟨s₀, hs₀, _⟩ := (SimpleGraph.isNClique_map_iff (by omega : 1 < ω₀ + 1)).mp hs
    have hle := hs₀.isClique.card_le_cliqueNum; rw [hs₀.card_eq] at hle; omega
  refine ⟨t₀ + m₀, T₁, G₁, emb₀, hGT, hG₁_cf,
    fun w w' hww' ↦ (SimpleGraph.map_adj emb₀ H_sub _ _).mpr ⟨w, w', hww', rfl, rfl⟩, fun p hp ↦ ?_⟩
  let back : Finset (Fin p) := Finset.univ.filter fun q : Fin p ↦ T₁.Adj ⟨q.1, by omega⟩ ⟨p, hp⟩
  refine ⟨back, fun q ↦ by simp [back], ?_⟩
  by_cases hpt : p < t₀
  · exact ⟨(Finset.card_le_univ back).trans (by simp; omega), fun a _ b _ hne ↦
      hinit (by dsimp; omega) (by dsimp; omega)
        (Fin.ne_of_val_ne (by dsimp; exact Fin.val_ne_of_ne hne))⟩
  · obtain ⟨S_r, _, hS_card, hS_adj, hS_cl⟩ := hback ⟨p - t₀, by omega⟩
    have hmem : ∀ q : Fin p, q ∈ back ↔ (⟨q.1, by omega⟩ : Fin (t₀ + m₀)) ∈ S_r := fun q ↦ by
      simp only [back, Finset.mem_filter, Finset.mem_univ, true_and]
      have hp_eq : (⟨p, hp⟩ : Fin (t₀ + m₀)) = ⟨t₀ + (⟨p - t₀, by omega⟩ : Fin m₀).1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hp_eq]; exact hS_adj ⟨q.1, by omega⟩ (by dsimp; omega)
    have hcard_le : back.card ≤ S_r.card :=
      Finset.card_le_card_of_injOn (fun q : Fin p ↦ (⟨q.1, lt_trans q.isLt hp⟩ : Fin (t₀ + m₀)))
        (fun q hq ↦ (hmem q).mp hq)
        (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    exact ⟨hcard_le.trans_eq hS_card, fun a ha b hb hne ↦ hS_cl.isClique
      (Finset.mem_map_of_mem _ ((hmem a).mp ha)) (Finset.mem_map_of_mem _ ((hmem b).mp hb))
      (σ.injective.ne (Fin.ne_of_val_ne (by dsimp; exact Fin.val_ne_of_ne hne)))⟩

private lemma play_embed_over_clique {t ω m t₀ ω₀ d : ℕ} {C : Set ℝ} {i₀ : ℕ}
    {H₀ B₀ : SimpleGraph (Fin (t + i₀))} {φ₀ : Fin (t + i₀) → Set ℝ}
    {U K₀ : Finset (Fin (t + i₀))} {T₁ G₁ : SimpleGraph (Fin d)}
    (ht_sum : 0 < d → K₀.card + t₀ ≤ t) (hω_sum : m + ω₀ = ω)
    (hpos₀ : IsValidGamePosition t ω i₀ C H₀ B₀ φ₀) (hUK₀ : U ⊆ K₀)
    (hK₀_Hcl : H₀.IsClique (K₀ : Set (Fin (t + i₀))))
    (hU_Bmax : ∀ Q : Finset (Fin (t + i₀)), Q ⊆ U → B₀.IsClique (Q : Set _) → Q.card ≤ m)
    (hGT : G₁ ≤ T₁) (hG₁_cf : G₁.CliqueFree (ω₀ + 1))
    (hT₁_back : ∀ (p : ℕ) (hp : p < d), ∃ back : Finset (Fin p),
      (∀ q : Fin p, q ∈ back ↔ T₁.Adj ⟨q.1, by omega⟩ ⟨p, hp⟩) ∧ back.card ≤ t₀ ∧
      ∀ a ∈ back, ∀ b ∈ back, a ≠ b → T₁.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) :
    ∀ (p : ℕ) (hp : p ≤ d) {rem : ℕ}, d ≤ rem → AliceWinsFrom t ω C i₀ rem H₀ B₀ φ₀ →
      ∃ (i_p : ℕ) (H B : SimpleGraph (Fin (t + i_p))) (φ : Fin (t + i_p) → Set ℝ)
        (old : Fin (t + i₀) ↪ Fin (t + i_p)) (sub : Fin p ↪ Fin (t + i_p)),
        IsValidGamePosition t ω i_p C H B φ ∧ AliceWinsFrom t ω C i_p (rem - p) H B φ ∧
        (∀ x y, H.Adj (old x) (old y) ↔ H₀.Adj x y) ∧
        (∀ x y, B.Adj (old x) (old y) ↔ B₀.Adj x y) ∧ (∀ x, φ (old x) = φ₀ x) ∧
        (∀ x q, old x ≠ sub q) ∧ (∀ x ∈ K₀, ∀ q : Fin p, H.Adj (old x) (sub q)) ∧
        (∀ x, ∀ q : Fin p, B.Adj (old x) (sub q) ↔ x ∈ U) ∧
        (∀ q₁ q₂ : Fin p, T₁.Adj (q₁.castLE hp) (q₂.castLE hp) → H.Adj (sub q₁) (sub q₂)) ∧
        (∀ q₁ q₂ : Fin p, B.Adj (sub q₁) (sub q₂) ↔ G₁.Adj (q₁.castLE hp) (q₂.castLE hp)) := by
  classical
  intro p; induction p with
  | zero =>
    intro _ _ _ hwin₀
    exact ⟨i₀, H₀, B₀, φ₀, Function.Embedding.refl _, ⟨Fin.elim0, fun q ↦ q.elim0⟩, hpos₀,
      by simpa using hwin₀, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl, fun _ q ↦ q.elim0,
      fun _ _ q ↦ q.elim0, fun _ q ↦ q.elim0, fun q₁ ↦ q₁.elim0, fun q₁ ↦ q₁.elim0⟩
  | succ p ih =>
    intro hp1 rem hd_rem hwin₀; have hp : p < d := by omega
    obtain ⟨i_p, H, B, φ, old, sub, hpos, hwin, holdH, holdB, holdφ, hdisj,
      hcrossH, hcrossB, hsubH, hsubB⟩ := ih hp.le hd_rem hwin₀
    obtain ⟨backT, hbackT_mem, hbackT_card, hbackT_cl⟩ := hT₁_back p hp
    let backG : Finset (Fin p) := Finset.univ.filter fun q : Fin p ↦ G₁.Adj ⟨q.1, by omega⟩ ⟨p, hp⟩
    let K_p := K₀.map old ∪ backT.map sub; let S_p := U.map old ∪ backG.map sub
    have hK_cl : H.IsClique (K_p : Set (Fin (t + i_p))) := by
      intro z₁ hz₁ z₂ hz₂ hne
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_map, K_p] at hz₁ hz₂
      rcases hz₁ with ⟨x₁, hx₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩ <;>
        rcases hz₂ with ⟨x₂, hx₂, rfl⟩ | ⟨q₂, hq₂, rfl⟩
      · exact (holdH x₁ x₂).mpr (hK₀_Hcl hx₁ hx₂ fun h ↦ hne (congrArg old h))
      · exact hcrossH x₁ hx₁ q₂
      · exact (hcrossH x₂ hx₂ q₁).symm
      · exact hsubH q₁ q₂ (hbackT_cl q₁ hq₁ q₂ hq₂ fun h ↦ hne (congrArg sub h))
    have hK_card : K_p.card ≤ t := by
      have := ht_sum (by omega)
      exact (Finset.card_union_le _ _).trans (by rw [Finset.card_map, Finset.card_map]; omega)
    have hSK : S_p ⊆ K_p := Finset.union_subset_union (Finset.map_subset_map.mpr hUK₀)
      (Finset.map_subset_map.mpr fun q hq ↦ (hbackT_mem q).mpr (hGT (Finset.mem_filter.mp hq).2))
    have hScf : ∀ Q : Finset (Fin (t + i_p)), Q ⊆ S_p → ¬ B.IsNClique ω Q := by
      intro Q hQS hQ
      let Q₁ := U.filter fun x ↦ old x ∈ Q; let Q₂ := backG.filter fun q ↦ sub q ∈ Q
      have hQ_sub : Q ⊆ Q₁.map old ∪ Q₂.map sub := fun z hz ↦ by
        rcases Finset.mem_union.mp (hQS hz) with hz₁ | hz₂
        · obtain ⟨x, hxU, rfl⟩ := Finset.mem_map.mp hz₁
          exact Finset.mem_union_left _
            (Finset.mem_map_of_mem old (Finset.mem_filter.mpr ⟨hxU, hz⟩))
        · obtain ⟨q, hqB, rfl⟩ := Finset.mem_map.mp hz₂
          exact Finset.mem_union_right _
            (Finset.mem_map_of_mem sub (Finset.mem_filter.mpr ⟨hqB, hz⟩))
      have hQ₁_le : Q₁.card ≤ m := hU_Bmax Q₁ (Finset.filter_subset _ _) fun a ha b hb hne ↦
        (holdB a b).mp (hQ.isClique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          (old.injective.ne hne))
      let emb_d : Fin p ↪ Fin d := Fin.castLEEmb hp.le
      let Q₂' : Finset (Fin d) := insert ⟨p, hp⟩ (Q₂.map emb_d)
      have hp_notMem : (⟨p, hp⟩ : Fin d) ∉ Q₂.map emb_d := by
        simp only [Finset.mem_map, emb_d, Fin.castLEEmb_apply, not_exists, not_and]
        exact fun q _ hqp ↦ (ne_of_lt q.isLt) (congrArg Fin.val hqp)
      have hQ₂'_cl : G₁.IsClique (Q₂' : Set (Fin d)) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert]; refine ⟨?_, fun z hz _ ↦ ?_⟩
        · rw [Finset.coe_map]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
          exact (hsubB a b).mp (hQ.isClique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            fun h ↦ hne (congrArg emb_d (sub.injective h)))
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.symm
      have hQ₂'_le : Q₂.card + 1 ≤ ω₀ := by
        simpa [Q₂', Finset.card_insert_of_notMem hp_notMem] using
          hQ₂'_cl.card_le_cliqueNum.trans (cliqueNum_le_of_cliqueFree_succ hG₁_cf)
      have hcard := (Finset.card_le_card hQ_sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_map, Finset.card_map, hQ.card_eq] at hcard; omega
    have hwin_s : AliceWinsFrom t ω C i_p ((rem - (p + 1)) + 1) H B φ := by
      convert hwin using 2; omega
    obtain ⟨H', B', φ', hpos', hwin', hH_cs, hB_cs, hH_last, hB_last, hφ_cs⟩ :=
      play_smallClique_step hpos hwin_s hK_cl hK_card hSK hScf
    refine ⟨i_p + 1, H', B', φ', old.trans Fin.castSuccEmb, snocEmb (n := t + i_p) sub,
      hpos', hwin', fun x y ↦ (hH_cs _ _).trans (holdH x y),
      fun x y ↦ (hB_cs _ _).trans (holdB x y), fun x ↦ (hφ_cs _).trans (holdφ x),
      fun x q ↦ ?_, fun x hx q ↦ ?_, fun x q ↦ ?_, fun q₁ q₂ hadj ↦ ?_, fun q₁ q₂ ↦ ?_⟩
    · induction q using Fin.lastCases <;>
        simp [(Fin.castSucc_lt_last _).ne, (Fin.castSucc_injective _).ne (hdisj x _)]
    · induction q using Fin.lastCases with
      | last => simpa using hH_last (old x) (Finset.mem_union_left _ (Finset.mem_map_of_mem old hx))
      | cast q₀ => simpa using (hH_cs _ _).mpr (hcrossH x hx q₀)
    · induction q using Fin.lastCases with
      | last =>
        rw [Function.Embedding.trans_apply, Fin.coe_castSuccEmb, snocEmb_last, hB_last]
        simp only [S_p, Finset.mem_union, Finset.mem_map]
        exact ⟨fun h ↦ h.elim (fun ⟨a, ha, hax⟩ ↦ old.injective hax ▸ ha)
          fun ⟨q₀, _, hxq⟩ ↦ False.elim (hdisj x q₀ hxq.symm), fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
      | cast q₀ => simpa using (hB_cs _ _).trans (hcrossB x q₀)
    · induction q₁ using Fin.lastCases <;> induction q₂ using Fin.lastCases
      · exact False.elim (T₁.loopless.irrefl _ hadj)
      · rename_i q₂; have hmem := Finset.mem_map_of_mem sub ((hbackT_mem q₂).mpr hadj.symm)
        simpa using (hH_last (sub q₂) (Finset.mem_union_right _ hmem)).symm
      · rename_i q₁; have hmem := Finset.mem_map_of_mem sub ((hbackT_mem q₁).mpr hadj)
        simpa using hH_last (sub q₁) (Finset.mem_union_right _ hmem)
      · rename_i q₁ q₂; simpa using (hH_cs _ _).mpr (hsubH q₁ q₂ hadj)
    · induction q₁ using Fin.lastCases <;> induction q₂ using Fin.lastCases
      · simp [SimpleGraph.irrefl]
      · rename_i q₂; rw [snocEmb_last, snocEmb_castSucc, B'.adj_comm, hB_last]
        simp only [S_p, backG, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim (fun ⟨x, _, hxq⟩ ↦ False.elim (hdisj x q₂ hxq))
          fun ⟨a, ha, haq⟩ ↦ (sub.injective haq ▸ ha).symm, fun hadj ↦ Or.inr ⟨q₂, hadj.symm, rfl⟩⟩
      · rename_i q₁; rw [snocEmb_castSucc, snocEmb_last, hB_last]
        simp only [S_p, backG, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim (fun ⟨x, _, hxq⟩ ↦ False.elim (hdisj x q₁ hxq))
          fun ⟨a, ha, haq⟩ ↦ sub.injective haq ▸ ha, fun hadj ↦ Or.inr ⟨q₁, hadj, rfl⟩⟩
      · rename_i q₁ q₂; simpa using (hB_cs _ _).trans (hsubB q₁ q₂)

private def pairSet {k n : ℕ} (pair : Fin k → Bool → Fin n) : Finset (Fin n) :=
  Finset.univ.image fun p : Fin k × Bool ↦ pair p.1 p.2
private lemma mem_pairSet {k n : ℕ} (pair : Fin k → Bool → Fin n) (r : Fin k) (b : Bool) :
    pair r b ∈ pairSet pair :=
  Finset.mem_image_of_mem (fun p : Fin k × Bool ↦ pair p.1 p.2) (Finset.mem_univ (r, b))
private lemma pair_uncurry_injective {k n : ℕ} {H B : SimpleGraph (Fin n)}
    {pair : Fin k → Bool → Fin n} (hpH : ∀ r, H.Adj (pair r true) (pair r false))
    (hpB : ∀ r₁ r₂ b₁ b₂, B.Adj (pair r₁ b₁) (pair r₂ b₂) ↔ r₁ ≠ r₂) :
    Function.Injective (fun p : Fin k × Bool ↦ pair p.1 p.2) := by
  rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ heq
  have hr : r₁ = r₂ := by by_contra hne; exact B.ne_of_adj ((hpB r₁ r₂ b₁ b₂).mpr hne) heq
  subst hr; cases b₁ <;> cases b₂
  · rfl
  · exact False.elim (H.ne_of_adj (hpH r₁).symm heq)
  · exact False.elim (H.ne_of_adj (hpH r₁) heq)
  · rfl
private lemma card_pairSet {k n : ℕ} {H B : SimpleGraph (Fin n)} {pair : Fin k → Bool → Fin n}
    (hpH : ∀ r, H.Adj (pair r true) (pair r false))
    (hpB : ∀ r₁ r₂ b₁ b₂, B.Adj (pair r₁ b₁) (pair r₂ b₂) ↔ r₁ ≠ r₂) :
    (pairSet pair).card = 2 * k := by
  rw [pairSet, Finset.card_image_of_injective _ (pair_uncurry_injective hpH hpB), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
private lemma isClique_pairSet {k n : ℕ} {H B : SimpleGraph (Fin n)} (hBH : B ≤ H)
    {pair : Fin k → Bool → Fin n} (hpH : ∀ r, H.Adj (pair r true) (pair r false))
    (hpB : ∀ r₁ r₂ b₁ b₂, B.Adj (pair r₁ b₁) (pair r₂ b₂) ↔ r₁ ≠ r₂) :
    H.IsClique (pairSet pair : Set (Fin n)) := by
  rw [pairSet, Finset.coe_image]; rintro _ ⟨⟨r₁, b₁⟩, _, rfl⟩ _ ⟨⟨r₂, b₂⟩, _, rfl⟩ hne
  by_cases hr : r₁ = r₂
  · subst hr; cases b₁ <;> cases b₂
    · exact False.elim (hne rfl)
    · exact (hpH r₁).symm
    · exact hpH r₁
    · exact False.elim (hne rfl)
  · exact hBH ((hpB r₁ r₂ b₁ b₂).mpr hr)
private lemma blue_clique_card_le_of_pair {k n : ℕ} {H B : SimpleGraph (Fin n)}
    {pair : Fin k → Bool → Fin n} (hpH : ∀ r, H.Adj (pair r true) (pair r false))
    (hpB : ∀ r₁ r₂ b₁ b₂, B.Adj (pair r₁ b₁) (pair r₂ b₂) ↔ r₁ ≠ r₂)
    {Q : Finset (Fin n)} (hQU : Q ⊆ pairSet pair)
    (hQcl : B.IsClique (Q : Set (Fin n))) : Q.card ≤ k := by
  classical
  have hinj := pair_uncurry_injective hpH hpB
  let Q₀ : Finset (Fin k × Bool) := Finset.univ.filter fun p ↦ pair p.1 p.2 ∈ Q
  have hQ₀_img : (Q₀.image fun p ↦ pair p.1 p.2) = Q := by
    ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Q₀]
    exact ⟨fun ⟨_, hp, heq⟩ ↦ heq ▸ hp,
      fun hz ↦ let ⟨p, _, hp⟩ := Finset.mem_image.mp (hQU hz); ⟨p, hp.symm ▸ hz, hp⟩⟩
  have hinj_fst : Set.InjOn Prod.fst (Q₀ : Set (Fin k × Bool)) := fun p₁ hp₁ p₂ hp₂ hf ↦ by
    by_contra hne
    exact ((hpB p₁.1 p₂.1 p₁.2 p₂.2).mp
      (hQcl (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 (hinj.ne hne))) hf
  rw [← hQ₀_img, Finset.card_image_of_injective _ hinj, ← Finset.card_image_of_injOn hinj_fst]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)

private lemma play_bob_iterations {t ω : ℕ} (hωt : ω ≤ t) (htω : t + 1 ≤ 2 * ω)
    {n : Fin (t - ω + 1) → ℕ} (hn : ∀ r, 0 < n r)
    {H_fam : ∀ r : Fin (t - ω + 1), SimpleGraph (Fin (n r))}
    (htw : ∀ r : Fin (t - ω + 1), (H_fam r).treewidth ≤ t - 1 - 2 * r.1)
    (hcl : ∀ r : Fin (t - ω + 1), (H_fam r).cliqueNum ≤ ω - r.1) :
    ∀ (k : ℕ) (hk : k ≤ t - ω + 1), ∃ M_k : ℕ, ∀ {C : Set ℝ} {rem : ℕ},
      M_k ≤ rem → AliceHasWinningStrategy t ω rem C →
      ∃ (i_k : ℕ) (H B : SimpleGraph (Fin (t + i_k))) (φ : Fin (t + i_k) → Set ℝ)
        (pair : Fin k → Bool → Fin (t + i_k)),
        IsValidGamePosition t ω i_k C H B φ ∧ AliceWinsFrom t ω C i_k (rem - M_k) H B φ ∧
        (∀ r : Fin k, H.Adj (pair r true) (pair r false)) ∧
        (∀ (r₁ r₂ : Fin k) (b₁ b₂ : Bool), B.Adj (pair r₁ b₁) (pair r₂ b₂) ↔ r₁ ≠ r₂) ∧
        ∀ r : Fin k, (volume (φ (pair r true) ∩ φ (pair r false))).toReal ≤
          1 / (H_fam ⟨r.1, lt_of_lt_of_le r.isLt hk⟩).fractionalChromaticNumber := by
  classical
  intro k; induction k with
  | zero =>
    intro _; refine ⟨0, fun _ hstrat ↦ ?_⟩
    obtain ⟨φ₀, hpos₀, hwin₀⟩ := (aliceHasWinningStrategy_iff _ _ _ _).mp hstrat
    exact ⟨0, ⊤, ⊥, φ₀, Fin.elim0, hpos₀, by simpa using hwin₀,
      fun r ↦ r.elim0, fun r₁ ↦ r₁.elim0, fun r ↦ r.elim0⟩
  | succ k ih =>
    intro hk1
    have hk : k < t - ω + 1 := by omega
    obtain ⟨M_k, hM_k⟩ := ih hk.le
    let r_k : Fin (t - ω + 1) := ⟨k, hk⟩
    obtain ⟨d_k, T₁, G₁, emb₀, hGT, hG₁_cf, hemb_adj, hT₁_back⟩ :=
      exists_ordered_tTree_supergraph (ω₀ := ω - k) (by omega) (htw r_k) (hcl r_k)
    refine ⟨M_k + 1 + d_k, fun {C rem} hrem hstrat ↦ ?_⟩
    obtain ⟨i_k, H, B, φ, pair, hpos, hwin, hpH, hpB, hpVol⟩ := hM_k (by omega) hstrat
    have hU_cf : ∀ T, T ⊆ pairSet pair → ¬ B.IsNClique ω T := fun T hTU hTcl ↦ by
      have := blue_clique_card_le_of_pair hpH hpB hTU hTcl.isClique; have := hTcl.card_eq; omega
    have hwin' : AliceWinsFrom t ω C i_k ((rem - M_k - 1) + 1) H B φ := by
      convert hwin using 2; omega
    obtain ⟨H_v, B_v, φ_v, hpos_v, hwin_v, hHv_cs, hBv_cs, hHv_last, hBv_last, hφv_cs⟩ :=
      play_smallClique_step hpos hwin' (isClique_pairSet hpos.le hpH hpB)
        (by have := card_pairSet hpH hpB; omega) Finset.Subset.rfl hU_cf
    let pair_v : Fin k → Bool → Fin (t + (i_k + 1)) := fun r b ↦ (pair r b).castSucc
    have hpH_v : ∀ r, H_v.Adj (pair_v r true) (pair_v r false) := fun r ↦ (hHv_cs _ _).mpr (hpH r)
    have hpB_v : ∀ r₁ r₂ b₁ b₂, B_v.Adj (pair_v r₁ b₁) (pair_v r₂ b₂) ↔ r₁ ≠ r₂ :=
      fun r₁ r₂ b₁ b₂ ↦ (hBv_cs _ _).trans (hpB r₁ r₂ b₁ b₂)
    let v_piv : Fin (t + (i_k + 1)) := Fin.last (t + i_k)
    have hv_notMem : v_piv ∉ pairSet pair_v := fun h ↦ by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h; exact (Fin.castSucc_lt_last (pair p.1 p.2)).ne hp
    have hK₀_card : (insert v_piv (pairSet pair_v)).card = 2 * k + 1 := by
      rw [Finset.card_insert_of_notMem hv_notMem, card_pairSet hpH_v hpB_v]
    have hUv_Hcl : H_v.IsClique ((insert v_piv (pairSet pair_v) : Finset _) : Set _) := by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      refine ⟨isClique_pairSet hpos_v.le hpH_v hpB_v, fun z hz _ ↦ ?_⟩
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact (hHv_last (pair p.1 p.2) (mem_pairSet pair p.1 p.2)).symm
    obtain ⟨i_next, H_n, B_n, φ_n, lift, sub, hpos_n, hwin_n, hliftH, hliftB, hliftφ,
      _, hlift_uH, hlift_uB, _, hsubB⟩ :=
      play_embed_over_clique (t₀ := t - 1 - 2 * k) (fun _ ↦ by rw [hK₀_card]; omega)
        (by omega : k + (ω - k) = ω) hpos_v (Finset.subset_insert _ _) hUv_Hcl
        (fun _ hQU hQcl ↦ blue_clique_card_le_of_pair hpH_v hpB_v hQU hQcl)
        hGT hG₁_cf hT₁_back d_k le_rfl (by omega : d_k ≤ rem - M_k - 1) hwin_v
    have : Nonempty (Fin (n r_k)) := ⟨⟨0, hn r_k⟩⟩
    obtain ⟨w₀, hu_vol⟩ := exists_vertex_volume_inter_le (H_fam r_k)
      (φ := fun w ↦ φ_n (sub (emb₀ w))) (A := φ_n (lift v_piv)) (fun _ ↦ hpos_n.measurableSet _)
      (fun w w' hww' ↦ hpos_n.disjoint_of_adj ((hsubB _ _).mpr (hemb_adj w w' hww')))
      (hpos_n.measurableSet _) (hpos_n.volume_eq_one _)
    let u_sel := sub (emb₀ w₀)
    let pair' : Fin (k + 1) → Bool → Fin (t + i_next) :=
      Fin.snoc (α := fun _ ↦ Bool → Fin (t + i_next))
        (fun r b ↦ lift (pair_v r b)) (fun b ↦ cond b u_sel (lift v_piv))
    rw [show rem - M_k - 1 - d_k = rem - (M_k + 1 + d_k) by omega] at hwin_n
    have hpiv_oldB : ∀ r b, B_n.Adj (lift (pair_v r b)) (lift v_piv) := fun r b ↦
      (hliftB _ _).mpr ((hBv_last _).mpr (mem_pairSet pair r b))
    have husel_oldB : ∀ r b, B_n.Adj (lift (pair_v r b)) u_sel := fun r b ↦
      (hlift_uB _ _).mpr (mem_pairSet pair_v r b)
    have husel_pivB : ¬ B_n.Adj (lift v_piv) u_sel := by rw [hlift_uB]; exact hv_notMem
    refine ⟨i_next, H_n, B_n, φ_n, pair', hpos_n, hwin_n, ?_, ?_, ?_⟩
    · intro r; induction r using Fin.lastCases with
      | last =>
        simpa [pair', Fin.snoc_last] using (hlift_uH v_piv (Finset.mem_insert_self _ _) _).symm
      | cast r₀ => simpa [pair', Fin.snoc_castSucc] using (hliftH _ _).mpr (hpH_v r₀)
    · intro r₁ r₂ b₁ b₂; induction r₁ using Fin.lastCases <;> induction r₂ using Fin.lastCases
      · cases b₁ <;> cases b₂ <;>
          simp [pair', Fin.snoc_last, SimpleGraph.irrefl, husel_pivB, B_n.adj_comm]
      · rename_i r₂; cases b₁ <;> simp [pair', Fin.snoc_last, Fin.snoc_castSucc,
          (Fin.castSucc_lt_last r₂).ne.symm, B_n.adj_comm, husel_oldB, hpiv_oldB]
      · rename_i r₁; cases b₂ <;> simp [pair', Fin.snoc_last, Fin.snoc_castSucc,
          (Fin.castSucc_lt_last r₁).ne, husel_oldB, hpiv_oldB]
      · rename_i r₁ r₂
        simp [pair', Fin.snoc_castSucc, hliftB, hpB_v, (Fin.castSucc_injective k).ne_iff]
    · intro r; induction r using Fin.lastCases with
      | last => simpa [pair', Fin.snoc_last] using hu_vol
      | cast r₀ => simpa [pair', Fin.snoc_castSucc, hliftφ, pair_v, hφv_cs] using hpVol r₀

/-- **Bob's parametric iterative lower-bound strategy**: for `ω ≤ t` and `t + 1 ≤ 2 * ω`,
given nonempty finite graphs `H_fam r` (`r : Fin (t - ω + 1)`) with
`(H_fam r).treewidth ≤ t - 1 - 2 * r.1` and `(H_fam r).cliqueNum ≤ ω - r.1`, there exists `N ≥ 1`
such that every finite-measure color set `C` admitting a winning strategy for Alice in the
`N`-turn game satisfies
`(t : ℝ) + 1 - ∑ r, 1 / (H_fam r).fractionalChromaticNumber ≤ (volume C).toReal`. -/
theorem exists_turn_bound_of_bob_strategy {t ω : ℕ} (hωt : ω ≤ t) (htω : t + 1 ≤ 2 * ω)
    {n : Fin (t - ω + 1) → ℕ} (hn : ∀ r, 0 < n r)
    (H_fam : ∀ r : Fin (t - ω + 1), SimpleGraph (Fin (n r)))
    (htw : ∀ r : Fin (t - ω + 1), (H_fam r).treewidth ≤ t - 1 - 2 * r.1)
    (hcl : ∀ r : Fin (t - ω + 1), (H_fam r).cliqueNum ≤ ω - r.1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {C : Set ℝ}, volume C ≠ ⊤ → AliceHasWinningStrategy t ω N C →
      (t : ℝ) + 1 - ∑ r : Fin (t - ω + 1), 1 / (H_fam r).fractionalChromaticNumber ≤
        (volume C).toReal := by
  classical
  let s := t - ω + 1; let q := ω - s
  obtain ⟨M_s, hM_s⟩ := play_bob_iterations hωt htω hn htw hcl s le_rfl
  let N := max 1 (M_s + q)
  refine ⟨N, le_max_left _ _, fun {C} hC_fin hstrat ↦ ?_⟩
  obtain ⟨i_s, H_s, B_s, φ_s, pair_s, hpos_s, hwin_s, hpH_s, hpB_s, hpVol_s⟩ :=
    hM_s (by omega : M_s ≤ N) hstrat
  have hUs_card := card_pairSet hpH_s hpB_s
  obtain ⟨i_f, H_f, B_f, φ_f, old_f, wEmb, hpos_f, _, _, holdB_f, holdφ_f, _, _,
    hcrossB_f, _, hsubB_f⟩ := play_embed_over_clique (T₁ := (⊤ : SimpleGraph (Fin q)))
    (G₁ := (⊤ : SimpleGraph (Fin q))) (t₀ := q - 1) (m := s) (ω₀ := q)
    (fun _ ↦ by omega) (by omega) hpos_s Finset.Subset.rfl
    (isClique_pairSet hpos_s.le hpH_s hpB_s)
    (fun _ hQU hQcl ↦ blue_clique_card_le_of_pair hpH_s hpB_s hQU hQcl) le_rfl
    (fun Q hQ ↦ by have h1 := Finset.card_le_univ Q; have h2 := hQ.card_eq; simp at h1; omega)
    (fun p hp ↦ ⟨Finset.univ.filter fun a : Fin p ↦ (⊤ : SimpleGraph (Fin q)).Adj ⟨a.1, by omega⟩
      ⟨p, hp⟩, fun _ ↦ by simp, (Finset.card_le_univ _).trans (by simp; omega),
      fun _ _ _ _ hne ↦ Fin.ne_of_val_ne (by dsimp; exact Fin.val_ne_of_ne hne)⟩)
    q le_rfl (by omega : q ≤ N - M_s) hwin_s
  let pair : Fin s → Bool → Fin (t + i_f) := fun r b ↦ old_f (pair_s r b)
  have hpwB : ∀ (r : Fin s) (b : Bool) (a : Fin q), B_f.Adj (pair r b) (wEmb a) :=
    fun r b a ↦ (hcrossB_f (pair_s r b) a).mpr (mem_pairSet pair_s r b)
  have hwB : ∀ a b : Fin q, a ≠ b → B_f.Adj (wEmb a) (wEmb b) := fun a b hne ↦
    (hsubB_f a b).mpr (Fin.ne_of_val_ne (by dsimp; exact Fin.val_ne_of_ne hne))
  let block : Fin s ⊕ Fin q → Set ℝ := fun
    | Sum.inl r => φ_f (pair r true) ∪ φ_f (pair r false)
    | Sum.inr a => φ_f (wEmb a)
  have hblock_meas : ∀ idx, MeasurableSet (block idx) :=
    Sum.rec (fun _ ↦ (hpos_f.measurableSet _).union (hpos_f.measurableSet _))
      (fun _ ↦ hpos_f.measurableSet _)
  have hblock_sub : ∀ idx, block idx ⊆ C :=
    Sum.rec (fun _ ↦ Set.union_subset (hpos_f.subset _) (hpos_f.subset _)) (fun _ ↦ hpos_f.subset _)
  have hblock_disj : Pairwise fun idx₁ idx₂ ↦ Disjoint (block idx₁) (block idx₂) := by
    intro idx₁ idx₂ hne; rcases idx₁ with r₁ | a₁ <;> rcases idx₂ with r₂ | a₂
    · have hr : r₁ ≠ r₂ := fun h ↦ hne (congrArg Sum.inl h)
      have hdisj (b₁ b₂ : Bool) : Disjoint (φ_f (pair r₁ b₁)) (φ_f (pair r₂ b₂)) :=
        hpos_f.disjoint_of_adj ((holdB_f _ _).mpr ((hpB_s r₁ r₂ b₁ b₂).mpr hr))
      simp only [block, Set.disjoint_union_left, Set.disjoint_union_right]
      exact ⟨⟨hdisj _ _, hdisj _ _⟩, hdisj _ _, hdisj _ _⟩
    · exact (hpos_f.disjoint_of_adj (hpwB r₁ true a₂)).union_left
        (hpos_f.disjoint_of_adj (hpwB r₁ false a₂))
    · exact ((hpos_f.disjoint_of_adj (hpwB r₂ true a₁)).union_left
        (hpos_f.disjoint_of_adj (hpwB r₂ false a₁))).symm
    · exact hpos_f.disjoint_of_adj (hwB a₁ a₂ fun h ↦ hne (congrArg Sum.inr h))
  have hblock_fin : ∀ idx, volume (block idx) ≠ ⊤ := fun idx ↦
    ((measure_mono (hblock_sub idx)).trans_lt hC_fin.lt_top).ne
  have hsum_le : ∑ idx : Fin s ⊕ Fin q, (volume (block idx)).toReal ≤ (volume C).toReal := by
    have htoReal := ENNReal.toReal_mono hC_fin (measure_mono (Set.iUnion_subset hblock_sub))
    rwa [measure_iUnion hblock_disj hblock_meas, tsum_fintype,
      ENNReal.toReal_sum fun idx _ ↦ hblock_fin idx] at htoReal
  rw [Fintype.sum_sum_type] at hsum_le
  have h_inr : ∑ a : Fin q, (volume (block (Sum.inr a))).toReal = (q : ℝ) := by
    simp [block, hpos_f.volume_eq_one]
  have h_inl : ∀ r : Fin s,
      2 - 1 / (H_fam r).fractionalChromaticNumber ≤ (volume (block (Sum.inl r))).toReal := by
    intro r; let Ur := φ_f (pair r true); let Vr := φ_f (pair r false)
    have hadd := measure_union_add_inter (μ := volume) Ur (hpos_f.measurableSet (pair r false))
    rw [hpos_f.volume_eq_one, hpos_f.volume_eq_one, show (1 : ENNReal) + 1 = 2 by norm_num] at hadd
    have hI_ne : volume (Ur ∩ Vr) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt (by simp [Ur, hpos_f.volume_eq_one])).ne
    have hadd_real := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (hblock_fin (Sum.inl r)) hI_ne, ENNReal.toReal_ofNat] at hadd_real
    have hI_le : (volume (Ur ∩ Vr)).toReal ≤ 1 / (H_fam r).fractionalChromaticNumber := by
      simpa [Ur, Vr, pair, holdφ_f] using hpVol_s r
    change 2 - 1 / (H_fam r).fractionalChromaticNumber ≤ (volume (Ur ∪ Vr)).toReal; linarith
  have hsum_inl : 2 * (s : ℝ) - ∑ r : Fin s, 1 / (H_fam r).fractionalChromaticNumber ≤
      ∑ r : Fin s, (volume (block (Sum.inl r))).toReal := by
    simpa [Finset.sum_sub_distrib, mul_comm] using
      Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ h_inl r
  have hsq : 2 * (s : ℝ) + (q : ℝ) = (t : ℝ) + 1 := by exact_mod_cast (by omega : 2 * s + q = t + 1)
  linarith

private lemma sum_fin_eq_sum_Icc (s : ℕ) (g : ℕ → ℝ) :
    ∑ k : Fin s, g (k.1 + 1) = ∑ i ∈ Finset.Icc 1 s, g i :=
  Finset.sum_bij (fun k _ ↦ k.1 + 1) (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _,
      by have := Finset.mem_Icc.mp hi; dsimp; omega⟩) (fun _ _ ↦ rfl)

/-- **Recursive lower bound for $f(t, \omega)$**: whenever `2 ≤ ω ≤ t` and `t + 1 ≤ 2 * ω`,
`maxFracChrom t ω` is bounded below by
`t + 1 - ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i)`. -/
theorem maxFracChrom_ge_recursion {t ω : ℕ} (hω2 : 2 ≤ ω) (hωt : ω ≤ t) (htω : t + 1 ≤ 2 * ω) :
    (t : ℝ) + 1 -
        ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i) ≤
      maxFracChrom t ω := by
  classical
  let s := t - ω + 1; have ht1 : 1 ≤ t := by omega
  let f : Fin s → ℝ := fun r ↦ maxFracChrom (t - 1 - 2 * r.1) (ω - r.1)
  have hf_ge_one : ∀ r : Fin s, 1 ≤ f r := fun r ↦ by
    have hr : r.1 < t - ω + 1 := r.isLt
    rcases Nat.eq_zero_or_pos (t - 1 - 2 * r.1) with h0 | hpos
    · dsimp [f]; rw [h0, maxFracChrom_zero_of_one_le (by omega)]
    · exact (by exact_mod_cast (by omega : 1 ≤ ω - r.1) : (1 : ℝ) ≤ (ω - r.1 : ℕ)).trans
        (natCast_le_maxFracChrom hpos (by omega : 2 ≤ ω - r.1) (by omega))
  have hstep : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      (t : ℝ) + 1 - ∑ r : Fin s, 1 / (f r - ε) ≤ maxFracChrom t ω := fun {ε} hε _ ↦ by
    have hex : ∀ r : Fin s, ∃ (nr : ℕ) (Hr : SimpleGraph (Fin nr)),
        0 < nr ∧ Hr.treewidth ≤ t - 1 - 2 * r.1 ∧ Hr.cliqueNum ≤ ω - r.1 ∧
          f r - ε < Hr.fractionalChromaticNumber := fun r ↦ by
      have hr : r.1 < t - ω + 1 := r.isLt
      rcases Nat.eq_zero_or_pos (t - 1 - 2 * r.1) with h0 | hpos
      · refine ⟨1, ⊥, Nat.one_pos, by simp [SimpleGraph.treewidth_bot],
          by simpa [SimpleGraph.cliqueNum_bot] using (by omega : 1 ≤ ω - r.1), ?_⟩
        dsimp [f]; rw [h0, maxFracChrom_zero_of_one_le (by omega),
          SimpleGraph.fractionalChromaticNumber_bot_of_nonempty]; linarith
      · obtain ⟨nr, Gr, htw_r, hcl_r, hgt_r⟩ :=
          exists_graph_treewidth_eq_cliqueNum_eq_gt hpos (by omega : 2 ≤ ω - r.1) (by omega) hε
        rcases Nat.eq_zero_or_pos nr with rfl | hnr
        · simp [SimpleGraph.cliqueNum_of_isEmpty] at hcl_r; omega
        · exact ⟨nr, Gr, hnr, htw_r.le, hcl_r.le, hgt_r⟩
    choose n H_fam hn htw hcl hgt using hex
    obtain ⟨N, hN1, hBob⟩ := exists_turn_bound_of_bob_strategy hωt htω hn H_fam htw hcl
    obtain ⟨C, _, hC_fin, hC_vol, hC_win⟩ :=
      (onlineGame_equiv ht1 hω2 (maxFracChrom t ω)).mp
        (fun _ _ htwG hclG ↦ fractionalChromaticNumber_le_maxFracChrom htwG hclG) N hN1
    have hBobC := (hBob hC_fin hC_win).trans_eq hC_vol
    have hsum_le : ∑ r : Fin s, 1 / (H_fam r).fractionalChromaticNumber ≤
        ∑ r : Fin s, 1 / (f r - ε) := Finset.sum_le_sum fun r _ ↦
      one_div_le_one_div_of_le (by linarith [hf_ge_one r]) (hgt r).le
    linarith
  have hlim : (t : ℝ) + 1 - ∑ r : Fin s, 1 / f r ≤ maxFracChrom t ω := by
    by_contra! hgt_lim
    let δ := ((t : ℝ) + 1 - ∑ r : Fin s, 1 / f r) - maxFracChrom t ω
    have hδ : 0 < δ := sub_pos.mpr hgt_lim
    let ε := min (1 / 4 : ℝ) (δ / (4 * ((s : ℝ) + 1)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_quarter : ε ≤ 1 / 4 := min_le_left _ _
    have hε_δ : ε * (4 * ((s : ℝ) + 1)) ≤ δ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hdiff_r : ∀ r : Fin s, 1 / (f r - ε) - 1 / f r ≤ 2 * ε := fun r ↦ by
      have hfr := hf_ge_one r
      have hsub_pos : 0 < f r - ε := by linarith
      have hfr_pos : 0 < f r := by linarith
      have hnonneg : 0 ≤ 1 / (f r - ε) - 1 / f r :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hsub_pos (by linarith))
      have heq : (1 / (f r - ε) - 1 / f r) * ((f r - ε) * f r) = ε := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ (f r - ε) * f r by nlinarith) hnonneg]
    have hsum_diff : ∑ r : Fin s, (1 / (f r - ε) - 1 / f r) ≤ (s : ℝ) * (2 * ε) := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hdiff_r r
    rw [Finset.sum_sub_distrib] at hsum_diff
    have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith [hstep hε_pos (by linarith)]
  have hsum_eq : (∑ r : Fin s, 1 / f r) =
      ∑ i ∈ Finset.Icc 1 s, 1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i) := by
    rw [← sum_fin_eq_sum_Icc s (fun i ↦ 1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [f]; rw [show t - 1 - 2 * r.1 = t + 1 - 2 * (r.1 + 1) by omega,
      show ω - r.1 = ω + 1 - (r.1 + 1) by omega]
  rwa [← hsum_eq]

/-- Real-inequality formulation of `maxFracChrom_ge_recursion` assuming `2 ≤ ω ≤ t` and
`((t : ℝ) + 1) / 2 ≤ (ω : ℝ)`. -/
theorem maxFracChrom_ge_recursion_of_div_le {t ω : ℕ} (hω2 : 2 ≤ ω) (hωt : ω ≤ t)
    (htω : ((t : ℝ) + 1) / 2 ≤ (ω : ℝ)) :
    (t : ℝ) + 1 -
        ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i) ≤
      maxFracChrom t ω :=
  maxFracChrom_ge_recursion hω2 hωt
    (by exact_mod_cast (show (t : ℝ) + 1 ≤ 2 * (ω : ℝ) by linarith))

/-- **Explicit harmonic lower-bound construction**: for `2 ≤ ω ≤ t` and `t + 1 ≤ 2 * ω`, there
exists a finite graph `G` of exact treewidth `t` and exact clique number `ω` satisfying
`(t : ℝ) + 1 - ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / (ω + 1 - i) ≤ G.fractionalChromaticNumber`. -/
theorem exists_graph_fractionalChromaticNumber_ge_harmonic {t ω : ℕ} (hω2 : 2 ≤ ω) (hωt : ω ≤ t)
    (htω : t + 1 ≤ 2 * ω) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.treewidth = t ∧ G.cliqueNum = ω ∧
      (t : ℝ) + 1 - ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / ((ω + 1 - i : ℕ) : ℝ) ≤
        G.fractionalChromaticNumber := by
  let s := t - ω + 1; let n_fam : Fin s → ℕ := fun r ↦ ω - r.1
  let H_fam : ∀ r : Fin s, SimpleGraph (Fin (n_fam r)) := fun _ ↦ ⊤
  obtain ⟨N, _, hBob⟩ := exists_turn_bound_of_bob_strategy hωt htω
    (fun r ↦ by have := r.isLt; dsimp [n_fam]; omega) H_fam
    (fun r ↦ by have := r.isLt; simp [H_fam, n_fam, SimpleGraph.treewidth_top]; omega)
    (fun r ↦ by simp [H_fam, n_fam, SimpleGraph.cliqueNum_top])
  obtain ⟨nB, B, hB_pt, hB_cf, hB_win⟩ := exists_universalBlueGraph t ω N (by omega)
  let kB := B.fractionalChromaticNumber
  have hBobB := hBob (C := Set.Ioo 0 kB) (by simp [Real.volume_Ioo]) (hB_win kB le_rfl)
  rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal B.fractionalChromaticNumber_nonneg] at hBobB
  have hsum_eq : (∑ r : Fin s, 1 / (H_fam r).fractionalChromaticNumber) =
      ∑ i ∈ Finset.Icc 1 s, 1 / ((ω + 1 - i : ℕ) : ℝ) := by
    rw [← sum_fin_eq_sum_Icc s (fun i ↦ 1 / ((ω + 1 - i : ℕ) : ℝ))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [H_fam, n_fam, SimpleGraph.fractionalChromaticNumber_top, Fintype.card_fin]
    rw [show ω - r.1 = ω + 1 - (r.1 + 1) by omega]
  rw [hsum_eq] at hBobB
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hB_tw : B.treewidth ≤ t := SimpleGraph.isPartialTTree_iff_treewidth_le.mp hB_pt
  have hB_cl : B.cliqueNum ≤ ω := cliqueNum_le_of_cliqueFree_succ hB_cf
  obtain ⟨G, htw, hcl, hχ⟩ := exists_fin_graph_eq
    ((B ⊕g completeBipartiteGraph (Fin t) (Fin t)) ⊕g (⊤ : SimpleGraph (Fin ω)))
  refine ⟨_, G, ?_, ?_, ?_⟩
  · rw [htw, SimpleGraph.treewidth_sum, SimpleGraph.treewidth_sum,
      SimpleGraph.treewidth_completeBipartiteGraph_fin, min_self, max_eq_right hB_tw,
      SimpleGraph.treewidth_top, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  · rw [hcl, SimpleGraph.cliqueNum_sum_eq_max_of_finite,
      SimpleGraph.cliqueNum_sum_eq_max_of_finite, SimpleGraph.cliqueNum_completeBipartiteGraph,
      SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact max_eq_right (max_le hB_cl hω2)
  · rw [hχ, SimpleGraph.fractionalChromaticNumber_sum, SimpleGraph.fractionalChromaticNumber_sum]
    exact hBobB.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- **Harmonic-sum lower bound for $f(t, \omega)$**: whenever `2 ≤ ω ≤ t` and `t + 1 ≤ 2 * ω`,
`maxFracChrom t ω` is at least
`(t : ℝ) + 1 - ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / (ω + 1 - i)`. -/
theorem maxFracChrom_ge_harmonic {t ω : ℕ} (hω2 : 2 ≤ ω) (hωt : ω ≤ t) (htω : t + 1 ≤ 2 * ω) :
    (t : ℝ) + 1 - ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / ((ω + 1 - i : ℕ) : ℝ) ≤
      maxFracChrom t ω := by
  obtain ⟨_, G, htw, hcl, hge⟩ := exists_graph_fractionalChromaticNumber_ge_harmonic hω2 hωt htω
  exact hge.trans (fractionalChromaticNumber_le_maxFracChrom htw hcl.le)

end Papers.arxiv_2302_09028
