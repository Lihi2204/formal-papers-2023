module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyan Ma, Ligong Wang, "Distance spectral
   conditions for $ID$-factor-critical and fractional $[a, b]$-factor of graphs",
   arXiv:2310.19259, https://arxiv.org/abs/2310.19259. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SpectralRadius
public import PaperLib.Combinatorics.GraphFactor.FractionalFactor
public import PaperLib.Combinatorics.GraphFactor.KFactor
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Refutations of Complement Distance Spectral Conditions in arXiv:2310.19259

This module formalizes counterexamples to all six complement distance spectral radius and
complement distance signless Laplacian spectral radius claims in Ma–Wang (`arXiv:2310.19259`),
together with the structural sign-flip and edge-density obstruction explaining why they fail.

## Mathematical summary

For the complement distance and distance signless Laplacian conditions, the complement Wiener
bounds give valid lower bounds
$$2n - 2 - \frac{2e(\overline{G})}{n} \le \lambda_1(D(\overline{G})), \qquad
  2(n - 1) + \frac{4e(G)}{n} \le \mu_1(D^Q(\overline{G}))$$
whenever $\overline{G}$ is connected. Combining these with the assumed upper bounds on
$\lambda_1(D(\overline{G}))$ or $\mu_1(D^Q(\overline{G}))$ yields an **upper** bound
$e(G) \le \binom{n-1}{2} + \frac{a+1}{2}$, opposite to the edge-density lower bound
$e(G) \ge \binom{n-1}{2} + \frac{a+1}{2}$ used in the edge-count factor criteria; moreover, any
graph satisfying that edge-density lower bound with $a \ge 1$ has $e(\overline{G}) \le n - 2$ and
hence a disconnected complement $\overline{G}$ (`complement_edge_obstruction`).

Concretely, the bipartite graph `bipMinusThree n` on `Fin n` obtained by deleting a matching of
size `3` between `{0, 1, 2}` and `{3, ..., n - 1}` is connected with connected complement of
diameter `2` (`maxTransmission ≤ 2 * n - 5` for `7 ≤ n`). At `n = 12`, `bipMinusThree 12`
refutes the complement spectral conditions for fractional `[a, b]`-factors (`a = b = 1`) and
`k`-factors (`k = 1`); at `n = 13`, `bipMinusThree 13` refutes the complement spectral conditions
for fractional `[a, b]`-deleted graphs (`a = 1`, `b = 3`). All results are proved under standard
Lean axioms.

## Main declarations

- `hasKFactor_imp_hasFractionalABFactor`: any `k`-factor induces a fractional `[k, k]`-factor.
- `complement_edge_obstruction`: the edge-density threshold forces `e(Gᶜ) ≤ n - 2` and
  `¬ Gᶜ.Connected`.
- `distMatrixSpectralRadius_compl_lower_bound`,
  `distSignlessLapSpectralRadius_compl_lower_bound`,
  `card_edgeFinset_le_of_distMatrixSpectralRadius_compl_le`,
  `card_edgeFinset_le_of_distSignlessLapSpectralRadius_compl_le`: true complement lower bounds
  and the resulting reversed upper bounds on `e(G)`.
- `bipMinusThree` and its connectivity, distance, degree, transmission, spectral radius, and
  factor non-existence properties.
- `th2_part_iii_counterexample`, `th2_part_iv_counterexample`,
  `th3_part_iii_counterexample`, `th3_part_iv_counterexample`,
  `th4_part_iii_counterexample`, `th4_part_iv_counterexample`: counterexamples to all six
  complement spectral claims.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.19259`):
- (iii)–(iv): `th2_part_iii_counterexample`, `th2_part_iv_counterexample`.
- (iii)–(iv): `th3_part_iii_counterexample`, `th3_part_iv_counterexample`.
- (iii)–(iv): `th4_part_iii_counterexample`, `th4_part_iv_counterexample`.

## Formalization notes

All six complement spectral claims in (iii)–(iv), (iii)–(iv), and
(iii)–(iv) are false due to sign inversions in the edge-count derivations and the
disconnected-complement obstruction. See `Papers/arxiv_2310_19259/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2310_19259

open SimpleGraph

/-! ### 1. Factor Bridge -/

section FactorBridge

/-- Every `k`-factor of a finite graph induces a fractional `[k, k]`-factor via its edge-set
indicator function. -/
theorem hasKFactor_imp_hasFractionalABFactor {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (h : G.HasKFactor k) :
    G.HasFractionalABFactor k k := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨H, hH⟩ := hasKFactor_iff.mp h
  have hle : H ≤ G := hH.le
  let f : Sym2 V → ℝ := fun e ↦ if e ∈ H.edgeFinset then 1 else 0
  rw [hasFractionalABFactor_iff, hasFractionalGFFactor_iff]
  refine ⟨f, (isFractionalGFFactor_iff_finset (G := G)).mpr ⟨?_, ?_, ?_⟩⟩
  · intro e
    dsimp only [f]
    split_ifs <;> norm_num
  · intro e he
    dsimp only [f]
    split_ifs with hm
    · exact absurd (edgeFinset_mono hle hm) he
    · rfl
  · intro v
    have hinter : G.incidenceFinset v ∩ H.edgeFinset = H.incidenceFinset v := by
      ext e
      simp only [Finset.mem_inter, mem_incidenceFinset, mem_edgeFinset]
      exact ⟨fun hmem ↦ ⟨hmem.2, hmem.1.2⟩,
        fun hmem ↦ ⟨⟨edgeSet_mono hle hmem.1, hmem.2⟩, hmem.1⟩⟩
    have hsum : ∑ e ∈ G.incidenceFinset v, f e = (k : ℝ) := by
      have hite : ∑ e ∈ G.incidenceFinset v, f e =
          ((G.incidenceFinset v ∩ H.edgeFinset).card : ℝ) := by
        dsimp only [f]
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hite, hinter, card_incidenceFinset_eq_degree, hH.degree_eq v]
    rw [hsum]
    exact ⟨le_rfl, le_rfl⟩

end FactorBridge

/-! ### 2. Complement Edge-Count Obstruction and True Spectral Lower Bounds -/

section ComplementObstruction

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases m with
    | zero => simp
    | succ p => simp only [Nat.add_sub_cancel]; ring

private lemma choose_two_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    n.choose 2 = (n - 1).choose 2 + (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel, add_comm]

/-- Edge-count complementarity on a finite graph: `e(G) + e(Gᶜ) = (|V|).choose 2`. -/
theorem card_edgeFinset_add_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset] at he1 he2
    exact he2.2 he1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, top_adj, compl_adj]
    refine ⟨fun h ↦ h.elim G.ne_of_adj And.left, fun hne ↦ ?_⟩
    by_cases hadj : G.Adj u v
    · exact Or.inl hadj
    · exact Or.inr ⟨hne, hadj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

/-- Every connected finite graph on `|V|` vertices has at least `|V| - 1` edges. -/
theorem connected_card_sub_one_le_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V - 1 ≤ G.edgeFinset.card := by
  have h := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  omega

/-- Any finite graph satisfying the edge-density threshold
`((|V| - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 ≤ e(G)` with `1 ≤ a` has at least `2` vertices,
complement edge count at most `|V| - 2`, and a disconnected complement. -/
theorem complement_edge_obstruction {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {a : ℕ}
    (ha : 1 ≤ a)
    (hedges : ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 ≤
      (G.edgeFinset.card : ℝ)) :
    2 ≤ Fintype.card V ∧ Gᶜ.edgeFinset.card ≤ Fintype.card V - 2 ∧ ¬ Gᶜ.Connected := by
  classical
  have hn2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hle1 : Fintype.card V ≤ 1 := by omega
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    have hbot : G = ⊥ := Subsingleton.elim G ⊥
    have he0 : G.edgeFinset.card = 0 := by subst hbot; simp
    have ha1 : (1 : ℝ) ≤ ((a : ℝ) + 1) / 2 := by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have hch0 : ((Fintype.card V - 1).choose 2 : ℝ) ≥ 0 := Nat.cast_nonneg _
    rw [he0] at hedges
    linarith
  have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card =
      (Fintype.card V - 1).choose 2 + (Fintype.card V - 1) := by
    rw [card_edgeFinset_add_compl, choose_two_succ_eq (by omega)]
  have hsumR : (G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ) =
      ((Fintype.card V - 1).choose 2 : ℝ) + ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have haR : (1 : ℝ) ≤ ((a : ℝ) + 1) / 2 := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hcR : (Gᶜ.edgeFinset.card : ℝ) + 1 ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by linarith
  have hcN : Gᶜ.edgeFinset.card + 1 ≤ Fintype.card V - 1 := by exact_mod_cast hcR
  refine ⟨hn2, by omega, fun hGc ↦ ?_⟩
  have hconn := connected_card_sub_one_le_card_edgeFinset hGc
  omega

private lemma compl_wiener_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hGc : Gᶜ.Connected) :
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - (Gᶜ.edgeFinset.card : ℝ) ≤
      (Gᶜ.distanceWienerIndex : ℝ)) ∧
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 + (G.edgeFinset.card : ℝ) ≤
      (Gᶜ.distanceWienerIndex : ℝ)) := by
  have : Nonempty V := hGc.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hW := hGc.card_mul_sub_one_sub_card_edgeFinset_le_distanceWienerIndex
  have hW_nat : Fintype.card V * (Fintype.card V - 1) ≤
      Gᶜ.distanceWienerIndex + Gᶜ.edgeFinset.card := by omega
  have hW_real : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≤
      (Gᶜ.distanceWienerIndex : ℝ) + (Gᶜ.edgeFinset.card : ℝ) := by
    have h1 : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) ≤
        ((Gᶜ.distanceWienerIndex + Gᶜ.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hW_nat
    push_cast [Nat.cast_sub hn1] at h1
    exact h1
  have hedge : 2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [card_edgeFinset_add_compl, two_mul_choose_two_eq]
  have hedgeR : 2 * ((G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h1 : ((2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) : ℕ) : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hedge
    push_cast [Nat.cast_sub hn1] at h1
    exact h1
  constructor <;> linarith

/-- True lower bound on the complement distance spectral radius when `Gᶜ` is connected. -/
theorem distMatrixSpectralRadius_compl_lower_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel Gᶜ.Adj] (hGc : Gᶜ.Connected) :
    2 * (Fintype.card V : ℝ) - 2 - 2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      Gᶜ.distMatrixSpectralRadius := by
  classical
  have : Nonempty V := hGc.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hW := (compl_wiener_bounds hGc).1
  have hρ := Gᶜ.two_mul_distanceWienerIndex_div_le_distMatrixSpectralRadius
  have hdiv : 2 * (Fintype.card V : ℝ) - 2 -
      2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      2 * (Gᶜ.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hmul : (2 * (Fintype.card V : ℝ) - 2 -
        2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
        2 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - (Gᶜ.edgeFinset.card : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hmul]
    linarith
  exact hdiv.trans hρ

/-- Sign-flip consequence: combining the true complement distance spectral radius lower bound with
the assumed upper bound `2n - 4 + (a + 3) / n` produces an **upper** bound on `e(G)`, opposite to
the edge-density lower bound required for fractional `[a, b]`-factors. -/
theorem card_edgeFinset_le_of_distMatrixSpectralRadius_compl_le
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (a : ℕ) (hGc : Gᶜ.Connected)
    (hspec : Gᶜ.distMatrixSpectralRadius ≤
      2 * (Fintype.card V : ℝ) - 4 + ((a : ℝ) + 3) / (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) - ((a : ℝ) + 3) / 2 ≤ (Gᶜ.edgeFinset.card : ℝ) ∧
    (G.edgeFinset.card : ℝ) ≤
      ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 := by
  have : Nonempty V := hGc.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hlow := distMatrixSpectralRadius_compl_lower_bound hGc
  have hle : 2 * (Fintype.card V : ℝ) - 2 -
      2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      2 * (Fintype.card V : ℝ) - 4 + ((a : ℝ) + 3) / (Fintype.card V : ℝ) := hlow.trans hspec
  have hmul : (2 * (Fintype.card V : ℝ) - 2 -
      2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ≤
      (2 * (Fintype.card V : ℝ) - 4 + ((a : ℝ) + 3) / (Fintype.card V : ℝ)) *
        (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hle hn_pos.le
  have hsimp1 : (2 * (Fintype.card V : ℝ) - 2 -
      2 * (Gᶜ.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      2 * (Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) - 2 * (Gᶜ.edgeFinset.card : ℝ) := by
    field_simp [hn_pos.ne']
  have hsimp2 : (2 * (Fintype.card V : ℝ) - 4 +
      ((a : ℝ) + 3) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      2 * (Fintype.card V : ℝ) ^ 2 - 4 * (Fintype.card V : ℝ) + ((a : ℝ) + 3) := by
    field_simp [hn_pos.ne']
  rw [hsimp1, hsimp2] at hmul
  have hc_ge : (Fintype.card V : ℝ) - ((a : ℝ) + 3) / 2 ≤ (Gᶜ.edgeFinset.card : ℝ) := by linarith
  have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card =
      (Fintype.card V - 1).choose 2 + (Fintype.card V - 1) := by
    rw [card_edgeFinset_add_compl, choose_two_succ_eq hn1]
  have hsumR : (G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ) =
      ((Fintype.card V - 1).choose 2 : ℝ) + ((Fintype.card V : ℝ) - 1) := by
    have h1 : ((G.edgeFinset.card + Gᶜ.edgeFinset.card : ℕ) : ℝ) =
        (((Fintype.card V - 1).choose 2 + (Fintype.card V - 1) : ℕ) : ℝ) := by exact_mod_cast hsum
    push_cast [Nat.cast_sub hn1] at h1
    exact h1
  exact ⟨hc_ge, by linarith⟩

/-- True lower bound on the complement distance signless Laplacian spectral radius when `Gᶜ` is
connected. -/
theorem distSignlessLapSpectralRadius_compl_lower_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hGc : Gᶜ.Connected) :
    2 * ((Fintype.card V : ℝ) - 1) + 4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      Gᶜ.distSignlessLapSpectralRadius := by
  classical
  have : Nonempty V := hGc.nonempty
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hW := (compl_wiener_bounds hGc).2
  have hρ := hGc.four_mul_distanceWienerIndex_div_le_distSignlessLapSpectralRadius
  have hdiv : 2 * ((Fintype.card V : ℝ) - 1) +
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      4 * (Gᶜ.distanceWienerIndex : ℝ) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hmul : (2 * ((Fintype.card V : ℝ) - 1) +
        4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
        4 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 +
          (G.edgeFinset.card : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    rw [hmul]
    linarith
  exact hdiv.trans hρ

/-- Sign-flip consequence: combining the true complement distance signless Laplacian lower bound
with the assumed upper bound `4n - 8 + (2a + 6) / n` produces an **upper** bound on `e(G)`,
opposite to the edge-density lower bound required for fractional `[a, b]`-factors. -/
theorem card_edgeFinset_le_of_distSignlessLapSpectralRadius_compl_le
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (a : ℕ) (hGc : Gᶜ.Connected)
    (hspec : Gᶜ.distSignlessLapSpectralRadius ≤
      4 * (Fintype.card V : ℝ) - 8 + (2 * (a : ℝ) + 6) / (Fintype.card V : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤
      ((Fintype.card V - 1).choose 2 : ℝ) + ((a : ℝ) + 1) / 2 := by
  classical
  have : Nonempty V := hGc.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hlow := distSignlessLapSpectralRadius_compl_lower_bound hGc
  have hle : 2 * ((Fintype.card V : ℝ) - 1) +
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      4 * (Fintype.card V : ℝ) - 8 + (2 * (a : ℝ) + 6) / (Fintype.card V : ℝ) :=
    hlow.trans hspec
  have hmul : (2 * ((Fintype.card V : ℝ) - 1) +
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ≤
      (4 * (Fintype.card V : ℝ) - 8 + (2 * (a : ℝ) + 6) / (Fintype.card V : ℝ)) *
        (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hle hn_pos.le
  have hsimp1 : (2 * ((Fintype.card V : ℝ) - 1) +
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      2 * (Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 4 * (G.edgeFinset.card : ℝ) := by
    field_simp [hn_pos.ne']
  have hsimp2 : (4 * (Fintype.card V : ℝ) - 8 +
      (2 * (a : ℝ) + 6) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      4 * (Fintype.card V : ℝ) ^ 2 - 8 * (Fintype.card V : ℝ) + (2 * (a : ℝ) + 6) := by
    field_simp [hn_pos.ne']
  rw [hsimp1, hsimp2] at hmul
  have hch : 2 * ((Fintype.card V - 1).choose 2 : ℝ) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) := by
    have hnat : 2 * (Fintype.card V - 1).choose 2 = (Fintype.card V - 1) * (Fintype.card V - 2) :=
      two_mul_choose_two_eq (Fintype.card V - 1)
    rcases Nat.eq_or_lt_of_le hn1 with hn_eq | hn_gt
    · rw [← hn_eq]
      norm_num
    · have h1 : ((2 * (Fintype.card V - 1).choose 2 : ℕ) : ℝ) =
          (((Fintype.card V - 1) * (Fintype.card V - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hn1, Nat.cast_sub hn_gt] at h1
      exact h1
  linarith

end ComplementObstruction

/-! ### 3. The Bipartite-Minus-3-Matching Family `bipMinusThree` -/

section BipMinusThree

/-- Complete bipartite graph between `{0, 1, 2}` and `{3, ..., n - 1}` on `Fin n` with the
matching `{(0, 3), (1, 4), (2, 5)}` removed. -/
@[expose] def bipMinusThree (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    ((u.1 < 3 ∧ 3 ≤ v.1) ∨ (v.1 < 3 ∧ 3 ≤ u.1)) ∧
      u.1 + 3 ≠ v.1 ∧ v.1 + 3 ≠ u.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Adjacency characterization for `bipMinusThree`. -/
@[simp, grind =]
theorem bipMinusThree_adj (n : ℕ) (u v : Fin n) :
    (bipMinusThree n).Adj u v ↔
      ((u.1 < 3 ∧ 3 ≤ v.1) ∨ (v.1 < 3 ∧ 3 ≤ u.1)) ∧
        u.1 + 3 ≠ v.1 ∧ v.1 + 3 ≠ u.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `bipMinusThree n`. -/
scoped instance instDecidableRelBipMinusThreeAdj (n : ℕ) :
    DecidableRel (bipMinusThree n).Adj :=
  fun u v ↦ decidable_of_iff
    (((u.1 < 3 ∧ 3 ≤ v.1) ∨ (v.1 < 3 ∧ 3 ≤ u.1)) ∧ u.1 + 3 ≠ v.1 ∧ v.1 + 3 ≠ u.1)
    (bipMinusThree_adj n u v).symm

/-- For `7 ≤ n`, `bipMinusThree n` is connected (every vertex reaches `6` in at most `2` steps).
-/
theorem bipMinusThree_connected {n : ℕ} (hn : 7 ≤ n) : (bipMinusThree n).Connected := by
  let v6 : Fin n := ⟨6, by omega⟩
  have hreach : ∀ x : Fin n, (bipMinusThree n).Reachable x v6 := fun x ↦ by
    by_cases hx : x.1 < 3
    · have hadj : (bipMinusThree n).Adj x v6 := by
        rw [bipMinusThree_adj]
        refine ⟨Or.inl ⟨hx, by dsimp [v6]; omega⟩, by dsimp [v6]; omega,
          by dsimp [v6]; omega⟩
      exact hadj.reachable
    · by_cases hx3 : x.1 = 3
      · let u : Fin n := ⟨1, by omega⟩
        have h1 : (bipMinusThree n).Adj x u := by
          rw [bipMinusThree_adj]
          refine ⟨Or.inr ⟨by dsimp [u]; omega, by omega⟩, by dsimp [u]; omega,
            by dsimp [u]; omega⟩
        have h2 : (bipMinusThree n).Adj u v6 := by
          rw [bipMinusThree_adj]
          refine ⟨Or.inl ⟨by dsimp [u]; omega, by dsimp [v6]; omega⟩,
            by dsimp [u, v6]; omega, by dsimp [u, v6]; omega⟩
        exact h1.reachable.trans h2.reachable
      · let u : Fin n := ⟨0, by omega⟩
        have h1 : (bipMinusThree n).Adj x u := by
          rw [bipMinusThree_adj]
          refine ⟨Or.inr ⟨by dsimp [u]; omega, by omega⟩, by dsimp [u]; omega,
            by dsimp [u]; omega⟩
        have h2 : (bipMinusThree n).Adj u v6 := by
          rw [bipMinusThree_adj]
          refine ⟨Or.inl ⟨by dsimp [u]; omega, by dsimp [v6]; omega⟩,
            by dsimp [u, v6]; omega, by dsimp [u, v6]; omega⟩
        exact h1.reachable.trans h2.reachable
  have hne : Nonempty (Fin n) := ⟨v6⟩
  exact Connected.mk fun x y ↦ (hreach x).trans (hreach y).symm

private lemma bipMinusThree_compl_walk_le_two {n : ℕ} (hn : 6 ≤ n) (u v : Fin n) :
    ∃ p : (bipMinusThree n)ᶜ.Walk u v, p.length ≤ 2 := by
  by_cases huv : u = v
  · subst huv
    exact ⟨Walk.nil, Nat.zero_le 2⟩
  · by_cases hadj : (bipMinusThree n)ᶜ.Adj u v
    · exact ⟨Walk.cons hadj Walk.nil, by simp⟩
    · have hG : (bipMinusThree n).Adj u v := by
        rw [compl_adj] at hadj
        push Not at hadj
        exact hadj huv
      rw [bipMinusThree_adj] at hG
      rcases hG.1 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · let w : Fin n := ⟨u.1 + 3, by omega⟩
        have h1 : (bipMinusThree n)ᶜ.Adj u w := by
          rw [compl_adj, bipMinusThree_adj]
          refine ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp [w] at this; omega, ?_⟩
          intro hbad
          exact hbad.2.1 (by dsimp [w])
        have h2 : (bipMinusThree n)ᶜ.Adj w v := by
          rw [compl_adj, bipMinusThree_adj]
          refine ⟨fun heq ↦ ?_, ?_⟩
          · have := congrArg Fin.val heq
            dsimp [w] at this
            exact hG.2.1 this
          · intro hbad
            rcases hbad.1 with ⟨hbad1, hbad2⟩ | ⟨hbad1, hbad2⟩ <;> dsimp [w] at * <;> omega
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp⟩
      · let w : Fin n := ⟨v.1 + 3, by omega⟩
        have h1 : (bipMinusThree n)ᶜ.Adj u w := by
          rw [compl_adj, bipMinusThree_adj]
          refine ⟨fun heq ↦ ?_, ?_⟩
          · have := congrArg Fin.val heq
            dsimp [w] at this
            exact hG.2.2 this.symm
          · intro hbad
            rcases hbad.1 with ⟨hbad1, hbad2⟩ | ⟨hbad1, hbad2⟩ <;> dsimp [w] at * <;> omega
        have h2 : (bipMinusThree n)ᶜ.Adj w v := by
          rw [compl_adj, bipMinusThree_adj]
          refine ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp [w] at this; omega, ?_⟩
          intro hbad
          exact hbad.2.2 (by dsimp [w])
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp⟩

/-- For `6 ≤ n`, the complement `(bipMinusThree n)ᶜ` has diameter at most `2`. -/
theorem bipMinusThree_compl_dist_le_two {n : ℕ} (hn : 6 ≤ n) (u v : Fin n) :
    (bipMinusThree n)ᶜ.dist u v ≤ 2 := by
  obtain ⟨p, hp⟩ := bipMinusThree_compl_walk_le_two hn u v
  exact (dist_le p).trans hp

/-- For `6 ≤ n`, the complement `(bipMinusThree n)ᶜ` is connected. -/
theorem bipMinusThree_compl_connected {n : ℕ} (hn : 6 ≤ n) :
    (bipMinusThree n)ᶜ.Connected := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine Connected.mk (fun u v ↦ ?_)
  obtain ⟨p, _⟩ := bipMinusThree_compl_walk_le_two hn u v
  exact ⟨p⟩

private lemma two_le_degree_of_two_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) : 2 ≤ G.degree v := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  rw [← card_neighborFinset_eq_degree, ← hcard]
  exact Finset.card_le_card hsub

private lemma three_le_degree_of_three_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) : 3 ≤ G.degree v := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  rw [← card_neighborFinset_eq_degree, ← hcard]
  exact Finset.card_le_card hsub

/-- Every vertex of `bipMinusThree n` has degree at least `2` when `6 ≤ n`. -/
theorem le_degree_bipMinusThree {n : ℕ} (hn : 6 ≤ n) (v : Fin n) :
    2 ≤ (bipMinusThree n).degree v := by
  by_cases hv0 : v.1 = 0
  · exact two_le_degree_of_two_adj (a := ⟨4, by omega⟩) (b := ⟨5, by omega⟩)
      (by simp) (by simp [hv0]) (by simp [hv0])
  · by_cases hv1 : v.1 = 1
    · exact two_le_degree_of_two_adj (a := ⟨3, by omega⟩) (b := ⟨5, by omega⟩)
        (by simp) (by simp [hv1]) (by simp [hv1])
    · by_cases hv2 : v.1 = 2
      · exact two_le_degree_of_two_adj (a := ⟨3, by omega⟩) (b := ⟨4, by omega⟩)
          (by simp) (by simp [hv2]) (by simp [hv2])
      · by_cases hv3 : v.1 = 3
        · exact two_le_degree_of_two_adj (a := ⟨1, by omega⟩) (b := ⟨2, by omega⟩)
            (by simp) (by simp [hv3]) (by simp [hv3])
        · by_cases hv4 : v.1 = 4
          · exact two_le_degree_of_two_adj (a := ⟨0, by omega⟩) (b := ⟨2, by omega⟩)
              (by simp) (by simp [hv4]) (by simp [hv4])
          · exact two_le_degree_of_two_adj (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
              (by simp) (by simp; omega) (by simp; omega)

/-- Every vertex of `(bipMinusThree n)ᶜ` has degree at least `3` when `7 ≤ n`. -/
theorem three_le_degree_bipMinusThree_compl {n : ℕ} (hn : 7 ≤ n) (u : Fin n) :
    3 ≤ (bipMinusThree n)ᶜ.degree u := by
  by_cases hu0 : u.1 = 0
  · exact three_le_degree_of_three_adj (a := ⟨1, by omega⟩) (b := ⟨2, by omega⟩)
      (c := ⟨3, by omega⟩) (by simp) (by simp) (by simp)
      (by simp [compl_adj, Fin.ext_iff, hu0])
      (by simp [compl_adj, Fin.ext_iff, hu0])
      (by simp [compl_adj, Fin.ext_iff, hu0])
  · by_cases hu1 : u.1 = 1
    · exact three_le_degree_of_three_adj (a := ⟨0, by omega⟩) (b := ⟨2, by omega⟩)
        (c := ⟨4, by omega⟩) (by simp) (by simp) (by simp)
        (by simp [compl_adj, Fin.ext_iff, hu1])
        (by simp [compl_adj, Fin.ext_iff, hu1])
        (by simp [compl_adj, Fin.ext_iff, hu1])
    · by_cases hu2 : u.1 = 2
      · exact three_le_degree_of_three_adj (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
          (c := ⟨5, by omega⟩) (by simp) (by simp) (by simp)
          (by simp [compl_adj, Fin.ext_iff, hu2])
          (by simp [compl_adj, Fin.ext_iff, hu2])
          (by simp [compl_adj, Fin.ext_iff, hu2])
      · by_cases hu3 : u.1 = 3
        · exact three_le_degree_of_three_adj (a := ⟨4, by omega⟩) (b := ⟨5, by omega⟩)
            (c := ⟨6, by omega⟩) (by simp) (by simp) (by simp)
            (by simp [compl_adj, Fin.ext_iff, hu3])
            (by simp [compl_adj, Fin.ext_iff, hu3])
            (by simp [compl_adj, Fin.ext_iff, hu3])
        · by_cases hu4 : u.1 = 4
          · exact three_le_degree_of_three_adj (a := ⟨3, by omega⟩) (b := ⟨5, by omega⟩)
              (c := ⟨6, by omega⟩) (by simp) (by simp) (by simp)
              (by simp [compl_adj, Fin.ext_iff, hu4])
              (by simp [compl_adj, Fin.ext_iff, hu4])
              (by simp [compl_adj, Fin.ext_iff, hu4])
          · by_cases hu5 : u.1 = 5
            · exact three_le_degree_of_three_adj (a := ⟨3, by omega⟩) (b := ⟨4, by omega⟩)
                (c := ⟨6, by omega⟩) (by simp) (by simp) (by simp)
                (by simp [compl_adj, Fin.ext_iff, hu5])
                (by simp [compl_adj, Fin.ext_iff, hu5])
                (by simp [compl_adj, Fin.ext_iff, hu5])
            · exact three_le_degree_of_three_adj (a := ⟨3, by omega⟩) (b := ⟨4, by omega⟩)
                (c := ⟨5, by omega⟩) (by simp) (by simp) (by simp)
                (by simp [compl_adj, Fin.ext_iff]; omega)
                (by simp [compl_adj, Fin.ext_iff]; omega)
                (by simp [compl_adj, Fin.ext_iff]; omega)

private lemma transmission_add_two_add_degree_le_of_dist_le_two {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdist : ∀ u v : V, H.dist u v ≤ 2) (u : V) :
    H.transmission u + 2 + H.degree u ≤ 2 * Fintype.card V := by
  classical
  have hpt : ∀ v : V, H.dist u v + (if v = u then 2 else 0) + (if H.Adj u v then 1 else 0) ≤
      2 := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu; simp
    · by_cases hadj : H.Adj u v
      · simp [hvu, hadj, dist_eq_one_iff_adj.mpr hadj]
      · have hd := hdist u v
        simp [hvu, hadj]; omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hpt v
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hdeg : ∑ v : V, (if H.Adj u v then 1 else 0) = H.degree u := by
    have hfilt : (Finset.univ.filter fun v : V ↦ H.Adj u v) = H.neighborFinset u := by
      ext v; simp [mem_neighborFinset]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_one, hfilt, card_neighborFinset_eq_degree]
  rw [← transmission_def, hdeg, mul_comm (Fintype.card V) 2] at hsum
  exact hsum

/-- Vertex transmission upper bound in `(bipMinusThree n)ᶜ` for `7 ≤ n`. -/
theorem transmission_bipMinusThree_compl_le {n : ℕ} (hn : 7 ≤ n) (u : Fin n) :
    (bipMinusThree n)ᶜ.transmission u ≤ 2 * n - 5 := by
  have hle := transmission_add_two_add_degree_le_of_dist_le_two
    (bipMinusThree_compl_dist_le_two (by omega : 6 ≤ n)) u
  have hdeg := three_le_degree_bipMinusThree_compl hn u
  simp only [Fintype.card_fin] at hle
  omega

/-- Maximum transmission upper bound for `(bipMinusThree n)ᶜ` when `7 ≤ n`. -/
theorem maxTransmission_bipMinusThree_compl_le {n : ℕ} (hn : 7 ≤ n) :
    (bipMinusThree n)ᶜ.maxTransmission ≤ 2 * n - 5 := by
  rw [maxTransmission_def]
  exact Finset.sup_le fun u _ ↦ transmission_bipMinusThree_compl_le hn u

/-- Distance spectral radius upper bound for `(bipMinusThree n)ᶜ` when `7 ≤ n`. -/
theorem distMatrixSpectralRadius_bipMinusThree_compl_le {n : ℕ} (hn : 7 ≤ n) :
    (bipMinusThree n)ᶜ.distMatrixSpectralRadius ≤ 2 * (n : ℝ) - 5 := by
  have h1 := (bipMinusThree n)ᶜ.distMatrixSpectralRadius_le_maxTransmission
  have h2 : ((bipMinusThree n)ᶜ.maxTransmission : ℝ) ≤ ((2 * n - 5 : ℕ) : ℝ) := by
    exact_mod_cast maxTransmission_bipMinusThree_compl_le hn
  have h3 : ((2 * n - 5 : ℕ) : ℝ) = 2 * (n : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  linarith

/-- Distance signless Laplacian spectral radius upper bound for `(bipMinusThree n)ᶜ` when
`7 ≤ n`. -/
theorem distSignlessLapSpectralRadius_bipMinusThree_compl_le {n : ℕ} (hn : 7 ≤ n) :
    (bipMinusThree n)ᶜ.distSignlessLapSpectralRadius ≤ 4 * (n : ℝ) - 10 := by
  have h1 := (bipMinusThree n)ᶜ.distSignlessLapSpectralRadius_le_two_mul_maxTransmission
  have h2 : ((bipMinusThree n)ᶜ.maxTransmission : ℝ) ≤ ((2 * n - 5 : ℕ) : ℝ) := by
    exact_mod_cast maxTransmission_bipMinusThree_compl_le hn
  have h3 : ((2 * n - 5 : ℕ) : ℝ) = 2 * (n : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  linarith

/-- Obstruction to fractional `[a, b]`-factors in `bipMinusThree n` via Anstee's criterion: when
`3 ≤ n`, `a ≤ b`, and `b * 3 < a * (n - 3)`, the bipartition `(S, T)` with `S = {0, 1, 2}` and
`T = {3, ..., n - 1}` violates Anstee's condition. -/
theorem not_hasFractionalABFactor_bipMinusThree {n a b : ℕ} (hn : 3 ≤ n) (hab : a ≤ b)
    (hviol : b * 3 < a * (n - 3)) :
    ¬ (bipMinusThree n).HasFractionalABFactor a b := by
  rw [(bipMinusThree n).hasFractionalABFactor_iff_forall_disjoint_finset hab]
  intro h
  let S : Finset (Fin n) := Finset.univ.filter fun u ↦ u.1 < 3
  let T : Finset (Fin n) := Finset.univ.filter fun v ↦ 3 ≤ v.1
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hvT
    omega
  have hS_card : S.card = 3 := by
    refine Finset.card_eq_three.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      by simp, by simp, by simp, ?_⟩
    ext v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hT_card : T.card = n - 3 := by
    have hsplit : S.card + T.card = (Finset.univ : Finset (Fin n)).card := by
      have hT_eq : T = Finset.univ.filter (fun v : Fin n ↦ ¬ v.1 < 3) := by
        ext v; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hT_eq]
      exact Finset.card_filter_add_card_filter_not _
    rw [Finset.card_univ, Fintype.card_fin, hS_card] at hsplit
    omega
  have hnbr : ∀ v ∈ T, (bipMinusThree n).neighborFinset v \ S = ∅ := fun v hv ↦ by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro w hw
    rw [mem_neighborFinset, bipMinusThree_adj] at hw
    have hv3 : 3 ≤ v.1 := (Finset.mem_filter.mp hv).2
    have hw3 : w.1 < 3 := by rcases hw.1 with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw3⟩
  have hsum0 : ∑ v ∈ T, ((bipMinusThree n).neighborFinset v \ S).card = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by simp [hnbr v hv]
  have hle := h S T hdisj
  rw [hS_card, hT_card, hsum0, add_zero] at hle
  omega

/-- `bipMinusThree 13` is not fractional `[1, 3]`-deleted. -/
theorem not_isFractionalABDeleted_bipMinusThree_13 :
    ¬ (bipMinusThree 13).IsFractionalABDeleted 1 3 := by
  intro hdel
  have hne : (bipMinusThree 13).edgeSet.Nonempty := by
    refine ⟨s((0 : Fin 13), (4 : Fin 13)), ?_⟩
    rw [mem_edgeSet, bipMinusThree_adj]
    simp
  have hfac := hdel.hasFractionalABFactor hne
  exact not_hasFractionalABFactor_bipMinusThree (n := 13) (a := 1) (b := 3)
    (by omega) (by omega) (by omega) hfac

/-- `bipMinusThree 12` has no `1`-factor. -/
theorem not_hasKFactor_bipMinusThree_12 : ¬ (bipMinusThree 12).HasKFactor 1 := by
  intro hk
  exact not_hasFractionalABFactor_bipMinusThree (n := 12) (a := 1) (b := 1)
    (by omega) (by omega) (by omega) (hasKFactor_imp_hasFractionalABFactor hk)

end BipMinusThree

/-! ### 4. Counterexamples to Complement Distance Spectral Conditions -/

section Counterexamples

/-- Counterexample refuting the complement distance spectral condition for fractional
`[a, b]`-factors at `n = 12`, `a = b = 1`. -/
theorem th2_part_iii_counterexample :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (a b : ℕ),
      1 ≤ a ∧ a ≤ b ∧ a + 1 ≤ n ∧ Even (a * n) ∧
      G.Connected ∧ Gᶜ.Connected ∧
      (∀ v : Fin n, a ≤ G.degree v) ∧
      Gᶜ.distMatrixSpectralRadius ≤ 2 * (n : ℝ) - 4 + ((a : ℝ) + 3) / (n : ℝ) ∧
      ¬ G.HasFractionalABFactor a b := by
  refine ⟨12, bipMinusThree 12, inferInstance, 1, 1,
    by omega, by omega, by omega, ⟨6, by ring⟩,
    bipMinusThree_connected (by omega), bipMinusThree_compl_connected (by omega),
    fun v ↦ (by omega : 1 ≤ 2).trans (le_degree_bipMinusThree (by omega) v), ?_,
    not_hasFractionalABFactor_bipMinusThree (by omega) (by omega) (by omega)⟩
  have hρ := distMatrixSpectralRadius_bipMinusThree_compl_le (n := 12) (by omega)
  norm_num at hρ ⊢
  linarith

/-- Counterexample refuting the complement distance signless Laplacian condition for fractional
`[a, b]`-factors at `n = 12`, `a = b = 1`. -/
theorem th2_part_iv_counterexample :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (a b : ℕ),
      1 ≤ a ∧ a ≤ b ∧ a + 1 ≤ n ∧ Even (a * n) ∧
      G.Connected ∧ Gᶜ.Connected ∧
      (∀ v : Fin n, a ≤ G.degree v) ∧
      Gᶜ.distSignlessLapSpectralRadius ≤ 4 * (n : ℝ) - 8 + (2 * (a : ℝ) + 6) / (n : ℝ) ∧
      ¬ G.HasFractionalABFactor a b := by
  refine ⟨12, bipMinusThree 12, inferInstance, 1, 1,
    by omega, by omega, by omega, ⟨6, by ring⟩,
    bipMinusThree_connected (by omega), bipMinusThree_compl_connected (by omega),
    fun v ↦ (by omega : 1 ≤ 2).trans (le_degree_bipMinusThree (by omega) v), ?_,
    not_hasFractionalABFactor_bipMinusThree (by omega) (by omega) (by omega)⟩
  have hρ := distSignlessLapSpectralRadius_bipMinusThree_compl_le (n := 12) (by omega)
  norm_num at hρ ⊢
  linarith

/-- Counterexample refuting the complement distance spectral condition for fractional
`[a, b]`-deleted graphs at `n = 13`, `a = 1`, `b = 3`. -/
theorem th3_part_iii_counterexample :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (a b : ℕ),
      1 ≤ a ∧ max a 3 ≤ b ∧ max (a + 2) 7 ≤ n ∧
      G.Connected ∧ Gᶜ.Connected ∧
      (∀ v : Fin n, a + 1 ≤ G.degree v) ∧
      Gᶜ.distMatrixSpectralRadius ≤ 2 * (n : ℝ) - 4 + ((a : ℝ) + 4) / (n : ℝ) ∧
      ¬ G.IsFractionalABDeleted a b := by
  refine ⟨13, bipMinusThree 13, inferInstance, 1, 3,
    by omega, by omega, by omega,
    bipMinusThree_connected (by omega), bipMinusThree_compl_connected (by omega),
    fun v ↦ le_degree_bipMinusThree (by omega) v, ?_,
    not_isFractionalABDeleted_bipMinusThree_13⟩
  have hρ := distMatrixSpectralRadius_bipMinusThree_compl_le (n := 13) (by omega)
  norm_num at hρ ⊢
  linarith

/-- Counterexample refuting the complement distance signless Laplacian condition for fractional
`[a, b]`-deleted graphs at `n = 13`, `a = 1`, `b = 3`. -/
theorem th3_part_iv_counterexample :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (a b : ℕ),
      1 ≤ a ∧ max a 3 ≤ b ∧ max (a + 2) 7 ≤ n ∧
      G.Connected ∧ Gᶜ.Connected ∧
      (∀ v : Fin n, a + 1 ≤ G.degree v) ∧
      Gᶜ.distSignlessLapSpectralRadius ≤ 4 * (n : ℝ) - 8 + (2 * (a : ℝ) + 8) / (n : ℝ) ∧
      ¬ G.IsFractionalABDeleted a b := by
  refine ⟨13, bipMinusThree 13, inferInstance, 1, 3,
    by omega, by omega, by omega,
    bipMinusThree_connected (by omega), bipMinusThree_compl_connected (by omega),
    fun v ↦ le_degree_bipMinusThree (by omega) v, ?_,
    not_isFractionalABDeleted_bipMinusThree_13⟩
  have hρ := distSignlessLapSpectralRadius_bipMinusThree_compl_le (n := 13) (by omega)
  norm_num at hρ ⊢
  linarith

/-- Counterexample refuting the complement distance spectral condition for `k`-factors at `n = 12`,
`k = 1`. -/
theorem th4_part_iii_counterexample :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (k : ℕ),
      1 ≤ k ∧ k + 1 ≤ n ∧ Even (k * n) ∧
      G.Connected ∧ Gᶜ.Connected ∧
      (∀ v : Fin n, k ≤ G.degree v) ∧
      Gᶜ.distMatrixSpectralRadius < 2 * (n : ℝ) - 4 + ((k : ℝ) + 3) / (n : ℝ) ∧
      ¬ G.HasKFactor k := by
  refine ⟨12, bipMinusThree 12, inferInstance, 1,
    by omega, by omega, ⟨6, by ring⟩,
    bipMinusThree_connected (by omega), bipMinusThree_compl_connected (by omega),
    fun v ↦ (by omega : 1 ≤ 2).trans (le_degree_bipMinusThree (by omega) v), ?_,
    not_hasKFactor_bipMinusThree_12⟩
  have hρ := distMatrixSpectralRadius_bipMinusThree_compl_le (n := 12) (by omega)
  norm_num at hρ ⊢
  linarith

/-- Counterexample refuting the complement distance signless Laplacian condition for `k`-factors at
`n = 12`, `k = 1`. -/
theorem th4_part_iv_counterexample :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (k : ℕ),
      1 ≤ k ∧ k + 1 ≤ n ∧ Even (k * n) ∧
      G.Connected ∧ Gᶜ.Connected ∧
      (∀ v : Fin n, k ≤ G.degree v) ∧
      Gᶜ.distSignlessLapSpectralRadius < 4 * (n : ℝ) - 8 + (2 * (k : ℝ) + 6) / (n : ℝ) ∧
      ¬ G.HasKFactor k := by
  refine ⟨12, bipMinusThree 12, inferInstance, 1,
    by omega, by omega, ⟨6, by ring⟩,
    bipMinusThree_connected (by omega), bipMinusThree_compl_connected (by omega),
    fun v ↦ (by omega : 1 ≤ 2).trans (le_degree_bipMinusThree (by omega) v), ?_,
    not_hasKFactor_bipMinusThree_12⟩
  have hρ := distSignlessLapSpectralRadius_bipMinusThree_compl_le (n := 12) (by omega)
  norm_num at hρ ⊢
  linarith

end Counterexamples

end Papers.arxiv_2310_19259
