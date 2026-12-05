module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzad Maghsoudi, Babak Miraftab, Sho Suda,
   "On Matrix Product Factorization of graphs", arXiv:2312.08615,
   https://arxiv.org/abs/2312.08615, DOI: https://doi.org/10.1007/s10801-024-01377-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2312_08615.Obstructions

import Mathlib.Tactic.Abel

/-!
# Bipartite Double Covers, Twin Blowups, Web Graphs, and Circulants

This module formalizes Subsection 3.3 (lines 1241–1396) of Farzad Maghsoudi, Babak Miraftab, and
Sho Suda, *On Matrix Product Factorization of Graphs*, Journal of Algebraic Combinatorics (2024),
`arXiv:2312.08615`. All declarations live in `Papers.arxiv_2312_08615` and are proved under
standard Lean axioms.

1. **Bipartite double cover $\widetilde{G}$** (Definition 3.18, & Lemma 3.19):
`bipartiteDoubleCoverSumIsoFinTwoProd` and `isMPF_bipartiteDoubleCover`.
2. **Even cycles and full cycle classification** (Corollary 3.20, &
   Theorem 3.21): odd-order cycle double cover
   (`nonempty_bipartiteDoubleCover_cycleGraph_iso_of_odd`), `isMPF_cycleGraph_two_mul`, boundary
   cases (`isMPF_cycleGraph_zero`, `not_isMPF_cycleGraph_two`), `isMPF_cycleGraph_iff`, and the
   even-cycle double-cover disconnection check.
3. **Twin blowup $J_2 \otimes A(G)$** (Lemma 3.22): `twinBlowup`,
   `classicalAdjMatrix_twinBlowup`, `isMPF_twinBlowup`, and `isMPF_twinBlowup_fin_two_mul`.
4. **Factorization of $C_{4n}$ into $C_{4n}$ and a matching** (Corollary, lines 1290–1297):
   `exists_mpf_cycleGraph_four_mul_into_cycle_and_matching`, together with `blockMatching` and the
   $n = 2$ disconnection check.
5. **Web graphs $W_{2n,2}$** (Corollary 3.24): `isMPF_webGraph_two_mul`,
   `mobiusLadder`, the even-$n$ double-cover isomorphism, and the $n = 3$ disconnection check.
6. **Circulant graphs $Ci_{2n+1}(n-1, n)$ and the $n = 3$ example** (Definition 3.25,
   Proposition 3.26, & Example 3.27): `circulantHalfStep`,
   `nonempty_circulantOne_iso_cycleGraph`, `nonempty_circulantStep_iso_cycleGraph`,
   `isMPF_circulantHalfStep`, `not_isMPF_circulantHalfStep_one`, `circulant_zmod_seven_mul`, and
   `circulantHalfStep_three_eq`.

## Main declarations

- `bipartiteDoubleCoverSumIsoFinTwoProd`, `isMPF_bipartiteDoubleCover`
- `nonempty_bipartiteDoubleCover_cycleGraph_iso_of_odd`, `isMPF_cycleGraph_two_mul`,
  `isMPF_cycleGraph_zero`, `not_isMPF_cycleGraph_two`, `isMPF_cycleGraph_iff`,
  `not_connected_bipartiteDoubleCover_cycleGraph_even`,
  `isEmpty_bipartiteDoubleCover_cycleGraph_four_iso_cycleGraph_eight`
- `twinBlowup`, `classicalAdjMatrix_twinBlowup`, `isMPF_twinBlowup`,
  `isMPF_twinBlowup_fin_two_mul`
- `exists_mpf_cycleGraph_four_mul_into_cycle_and_matching`, `blockMatching`,
  `not_connected_twinBlowup_blockMatching_two`,
  `isEmpty_twinBlowup_blockMatching_two_iso_cycleGraph_eight`
- `isMPF_webGraph_two_mul`, `mobiusLadder`,
  `nonempty_bipartiteDoubleCover_mobiusLadder_iso_webGraph`,
  `not_connected_bipartiteDoubleCover_mobiusLadder_three`,
  `isEmpty_bipartiteDoubleCover_mobiusLadder_three_iso_webGraph_six`
- `circulantHalfStep`, `circulantHalfStep_eq_symm`, `nonempty_circulantOne_iso_cycleGraph`,
  `nonempty_circulantStep_iso_cycleGraph`, `isMPF_circulantHalfStep`,
  `not_isMPF_circulantHalfStep_one`, `circulant_zmod_seven_mul`, `circulantHalfStep_three_eq`

## Source correspondence

- `Matrix_multiplication.tex`, Subsection 3.3 (lines 1241–1396):
  - Definition 3.18 (`\label{Gtilde}`, lines 1241–1245) & Lemma 3.19 (`\label{Xtilde}`,
    lines 1247–1257): `bipartiteDoubleCoverSumIsoFinTwoProd`, `isMPF_bipartiteDoubleCover`.
  - Corollary 3.20 (`\label{C-even}`, lines 1259–1265) & Theorem 3.21 (`\label{cycle}`,
    lines 1267–1274): `nonempty_bipartiteDoubleCover_cycleGraph_iso_of_odd`,
    `isMPF_cycleGraph_two_mul`, `isMPF_cycleGraph_zero`, `not_isMPF_cycleGraph_two`,
    `isMPF_cycleGraph_iff`, `not_connected_bipartiteDoubleCover_cycleGraph_even`,
    `isEmpty_bipartiteDoubleCover_cycleGraph_four_iso_cycleGraph_eight`.
  - Lemma 3.22 (`\label{selfMPF}`, lines 1276–1286): `twinBlowup`,
    `classicalAdjMatrix_twinBlowup`, `isMPF_twinBlowup`, `isMPF_twinBlowup_fin_two_mul`.
  - Corollary ($C_{4n}$, lines 1290–1297):
    `exists_mpf_cycleGraph_four_mul_into_cycle_and_matching`, `blockMatching`,
    `not_connected_twinBlowup_blockMatching_two`,
    `isEmpty_twinBlowup_blockMatching_two_iso_cycleGraph_eight`.
  - Corollary 3.24 (`\label{webgraph}`, lines 1311–1329): `isMPF_webGraph_two_mul`,
    `mobiusLadder`, `nonempty_bipartiteDoubleCover_mobiusLadder_iso_webGraph`,
    `not_connected_bipartiteDoubleCover_mobiusLadder_three`,
    `isEmpty_bipartiteDoubleCover_mobiusLadder_three_iso_webGraph_six`.
  - Definition 3.25, Proposition 3.26 (`\label{circ}`, lines 1331–1362), & Example 3.27
    (lines 1364–1396): `circulantHalfStep`, `circulantHalfStep_eq_symm`,
    `nonempty_circulantOne_iso_cycleGraph`, `nonempty_circulantStep_iso_cycleGraph`,
    `isMPF_circulantHalfStep`, `not_isMPF_circulantHalfStep_one`, `circulant_zmod_seven_mul`,
    `circulantHalfStep_three_eq`.

## Formalization Notes

- In Corollary 3.20 (`\label{C-even}`, lines 1259–1265), the proof asserts that $\widetilde{C_n} =
  C_{2n}$ for all $n$. When $n = 2k$ ($k \ge 1$) is even, $C_{2k}$ is bipartite, so
  $\widetilde{C_{2k}}$ is disconnected (`not_connected_bipartiteDoubleCover_cycleGraph_even`,
  `isEmpty_bipartiteDoubleCover_cycleGraph_four_iso_cycleGraph_eight`); nevertheless $C_{2n}$ is
  MPF for all $n \ge 2$ (`isMPF_cycleGraph_two_mul`), handling $n = 2k$ via the direct $C_{4k}$
  factorization.
- In Lemma 3.22 (`\label{selfMPF}`, lines 1276–1286), the statement refers to a graph $G$ on $2n$
  vertices while its proof writes labelings into $\{1, \dots, n\}$ and states $G_g \ast_h H = X$.
  For any finite graph $G$ on $V$, $X = \text{twinBlowup } G$ has $|V|$ doubled ($2 |V|$ vertices)
  with adjacency matrix $J_2 \otimes A(G)$, and the factorization is $A(X) (A(K_2) \otimes I_{|V|})
  = A(X)$ using $X$ itself (not $G$) as the left factor (`isMPF_twinBlowup`).
- In the $C_{4n}$ corollary (lines 1290–1297), the proof defines $D = \mathsf{diag}(A(K_2), \dots,
  A(K_2))$ and asserts that $C_{4n}$ has a labeling with adjacency matrix $J_2 \otimes D$. In
  fact `twinBlowup (blockMatching n)` is $n$ disjoint $4$-cycles, which for $n \ge 2$ is
  disconnected and non-isomorphic to $C_{4n}$ (`not_connected_twinBlowup_blockMatching_two`,
  `isEmpty_twinBlowup_blockMatching_two_iso_cycleGraph_eight`). The statement itself holds for all
  $n \ge 1$ by factoring $C_{4n}$ directly into the circulant $C_{4n} = Ci_{4n}(2n - 1)$ and the
  $1$-factor $Ci_{4n}(2n)$ (`exists_mpf_cycleGraph_four_mul_into_cycle_and_matching`).
- In Corollary 3.24 (`\label{webgraph}`, lines 1311–1329), the proof defines the M\"obius ladder
  $R = Ci_{2n}(1, n)$ (`mobiusLadder n`) and claims $\widetilde{R} \cong W_{2n,2}$. This
  isomorphism holds when $n = 2k$ ($k \ge 1$) is even
  (`nonempty_bipartiteDoubleCover_mobiusLadder_iso_webGraph`), whereas when $n$ is odd $R$ is
  bipartite and $\widetilde{R}$ is disconnected; in particular at $n = 3$, $\widetilde{M_6}$ is
  disconnected and not isomorphic to $W_{6,2}$
  (`not_connected_bipartiteDoubleCover_mobiusLadder_three`,
  `isEmpty_bipartiteDoubleCover_mobiusLadder_three_iso_webGraph_six`). The corollary still holds
  for all $n$ via a direct matching involution on $W_{2n,2}$ (`isMPF_webGraph_two_mul`).
-/

public section

namespace Papers.arxiv_2312_08615

open Finset Function SimpleGraph
open scoped Kronecker Matrix

/-! ### Internal Connectivity and Circulant Helpers -/

section Helpers

private lemma iso_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := hG.nonempty.map e
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := hG.preconnected (e.symm u) (e.symm v)
  exact ⟨(w.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩

private lemma isEmpty_iso_of_not_connected_of_connected {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : ¬ G.Connected) (hH : H.Connected) : IsEmpty (G ≃g H) :=
  ⟨fun e ↦ hG (iso_connected e.symm hH)⟩

private lemma not_connected_of_color_invariant {V : Type*} (G : SimpleGraph V) (c : V → Bool)
    (hc : ∀ u v : V, G.Adj u v → c u = c v) {u₀ v₀ : V} (hne : c u₀ ≠ c v₀) :
    ¬ G.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn.preconnected u₀ v₀
  have hwalk : ∀ {a b : V}, G.Walk a b → c a = c b := by
    intro a b p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hc _ _ hadj).trans ih
  exact hne (hwalk w)

private lemma val_finEquiv {m : ℕ} [NeZero m] (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ _ => rfl

private lemma cycleGraph_adj_iff_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (u v : Fin m) :
    (cycleGraph m).Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [cycleGraph_adj', Fin.ext_iff, Fin.ext_iff, h1]

private def cycleGraphIsoCirculantOne {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    cycleGraph m ≃g circulantGraph ({(1 : ZMod m)} : Set (ZMod m)) := by
  have h1ne0 : (1 : ZMod m) ≠ 0 := fun h ↦ by have := ZMod.one_eq_zero_iff.mp h; omega
  let e := ZMod.finEquiv m
  refine { toEquiv := e.toEquiv, map_rel_iff' := fun {u v} ↦ ?_ }
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, circulantGraph_adj,
    Set.mem_singleton_iff]
  rw [cycleGraph_adj_iff_of_two_le hm]
  have hsub : ∀ a b : Fin m, e a - e b = 1 ↔ a - b = 1 := fun a b ↦ by
    rw [← map_sub e, ← map_one e]; exact e.injective.eq_iff
  rw [hsub u v, hsub v u]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  have h' : u = v := e.injective heq
  rcases h with h1 | h1 <;> [have := congrArg e h1; have := congrArg e h1] <;>
    simp_all [sub_self]

private noncomputable def circulantSingletonIsoOfIsUnit {m : ℕ} {c : ZMod m} (hc : IsUnit c) :
    circulantGraph ({(1 : ZMod m)} : Set (ZMod m)) ≃g circulantGraph ({c} : Set (ZMod m)) := by
  let u : (ZMod m)ˣ := hc.unit
  have hu : (u : ZMod m) = c := IsUnit.unit_spec hc
  refine
    { toFun := fun x ↦ (u : ZMod m) * x
      invFun := fun x ↦ ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * x
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc]
      map_rel_iff' := fun {x y} ↦ ?_ }
  have hsub : ∀ a b : ZMod m, (u : ZMod m) * a - (u : ZMod m) * b = (u : ZMod m) ↔ a - b = 1 :=
    fun a b ↦ by rw [← mul_sub, ← mul_one (u : ZMod m), mul_assoc, one_mul, u.mul_right_inj]
  simp only [Equiv.coe_fn_mk, circulantGraph_adj, Set.mem_singleton_iff, ← hu,
    u.mul_right_inj, hsub]

private lemma reindex_mul_reindex {I J R : Type*} [Fintype I] [Fintype J] [NonUnitalSemiring R]
    (A B : Matrix I I R) (e : I ≃ J) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)

private lemma mul_classicalAdjMatrix_circulant_four_mul {n : ℕ} [NeZero (4 * n)] (hn : 1 ≤ n) :
    classicalAdjMatrix ℕ
        (circulantGraph ({((2 * n - 1 : ℕ) : ZMod (4 * n))} : Set (ZMod (4 * n)))) *
      classicalAdjMatrix ℕ
        (circulantGraph ({((2 * n : ℕ) : ZMod (4 * n))} : Set (ZMod (4 * n)))) =
      classicalAdjMatrix ℕ (circulantGraph ({(1 : ZMod (4 * n))} : Set (ZMod (4 * n)))) := by
  let s : ZMod (4 * n) := ((2 * n : ℕ) : ZMod (4 * n))
  let t : ZMod (4 * n) := ((2 * n - 1 : ℕ) : ZMod (4 * n))
  have hs_ne0 : s ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have ht_ne0 : t ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have h1ne0 : (1 : ZMod (4 * n)) ≠ 0 := fun h ↦ by
    have := ZMod.one_eq_zero_iff.mp h; omega
  have hs_neg : -s = s := neg_eq_iff_add_eq_zero.mpr (by
    rw [show s + s = ((4 * n : ℕ) : ZMod (4 * n)) from by dsimp [s]; push_cast; ring,
      ZMod.natCast_self])
  have ht_add_s : t + s = -1 := eq_neg_iff_add_eq_zero.mpr (by
    have hnat : (2 * n - 1 : ℕ) + 2 * n + 1 = 4 * n := by omega
    rw [show t + s + 1 = (((2 * n - 1 + 2 * n + 1 : ℕ) : ZMod (4 * n))) from by
      dsimp [t, s]; push_cast; rfl, hnat, ZMod.natCast_self])
  let G' := circulantGraph ({t} : Set (ZMod (4 * n)))
  let H' := circulantGraph ({s} : Set (ZMod (4 * n)))
  have hH'_adj : ∀ k y : ZMod (4 * n), H'.Adj k y ↔ k = y + s := fun k y ↦ by
    simp only [H', circulantGraph_adj, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hk⟩ ↦ ?_, fun hk ↦ ?_⟩
    · rcases hk with hk | hk
      · linear_combination hk
      · have hk' : k - y = -s := by linear_combination -hk
        rw [hs_neg] at hk'; linear_combination hk'
    · subst hk; exact ⟨fun heq ↦ hs_ne0 (by linear_combination heq), .inl (by ring)⟩
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (y + s)]
  · have hG_iff : G'.Adj x (y + s) ↔
        (circulantGraph ({(1 : ZMod (4 * n))} : Set (ZMod (4 * n)))).Adj x y := by
      simp only [G', circulantGraph_adj, Set.mem_singleton_iff]
      have h1 : x - (y + s) = t ↔ y - x = 1 := by
        rw [show x - (y + s) = x - y - s by ring, sub_eq_iff_eq_add, ht_add_s]
        exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
      have h2 : (y + s) - x = t ↔ x - y = 1 := by
        rw [show (y + s) - x = y - x + s by ring, ← sub_neg_eq_add, hs_neg,
          sub_eq_iff_eq_add, ht_add_s]
        exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
      constructor
      · rintro ⟨_, h | h⟩
        · exact ⟨fun heq ↦ h1ne0 (by rw [← h1.mp h, heq, sub_self]), .inr (h1.mp h)⟩
        · exact ⟨fun heq ↦ h1ne0 (by rw [← h2.mp h, heq, sub_self]), .inl (h2.mp h)⟩
      · rintro ⟨_, h | h⟩
        · exact ⟨fun heq ↦ ht_ne0 (by rw [← h2.mpr h, heq, sub_self]), .inr (h2.mpr h)⟩
        · exact ⟨fun heq ↦ ht_ne0 (by rw [← h1.mpr h, heq, sub_self]), .inl (h1.mpr h)⟩
    rw [classicalAdjMatrix_apply_of_adj ℕ ((hH'_adj (y + s) y).mpr rfl), mul_one]
    by_cases hadj : G'.Adj x (y + s)
    · rw [classicalAdjMatrix_apply_of_adj ℕ hadj,
        classicalAdjMatrix_apply_of_adj ℕ (hG_iff.mp hadj)]
    · rw [classicalAdjMatrix_apply_of_not_adj ℕ hadj,
        classicalAdjMatrix_apply_of_not_adj ℕ (mt hG_iff.mpr hadj)]
  · intro k _ hkne
    rw [classicalAdjMatrix_apply_of_not_adj ℕ (show ¬ H'.Adj k y by rwa [hH'_adj]), mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end Helpers

/-! ### 1. Bipartite Double Cover $\widetilde{G}$ (Definition 3.18 & Lemma 3.19) -/

section BipartiteDoubleCover

/-- Graph isomorphism identifying `X.bipartiteDoubleCover` on `V ⊕ V` with the canonical
bipartite double cover on `Fin 2 × V`. -/
def bipartiteDoubleCoverSumIsoFinTwoProd {V : Type*} (X : SimpleGraph V) :
    X.bipartiteDoubleCover ≃g
      { Adj := fun p q : Fin 2 × V ↦ p.1 ≠ q.1 ∧ X.Adj p.2 q.2
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } where
  toFun
    | .inl v => (0, v)
    | .inr v => (1, v)
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv := by rintro (v | v) <;> simp
  right_inv := by rintro ⟨b, v⟩; fin_cases b <;> rfl
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp

/-- Left-copy evaluation of `bipartiteDoubleCoverSumIsoFinTwoProd`. -/
@[simp]
theorem bipartiteDoubleCoverSumIsoFinTwoProd_apply_inl {V : Type*} (X : SimpleGraph V) (v : V) :
    bipartiteDoubleCoverSumIsoFinTwoProd X (.inl v) = (0, v) := by rfl

/-- Right-copy evaluation of `bipartiteDoubleCoverSumIsoFinTwoProd`. -/
@[simp]
theorem bipartiteDoubleCoverSumIsoFinTwoProd_apply_inr {V : Type*} (X : SimpleGraph V) (v : V) :
    bipartiteDoubleCoverSumIsoFinTwoProd X (.inr v) = (1, v) := by rfl

/-- Inverse evaluation of `bipartiteDoubleCoverSumIsoFinTwoProd`. -/
@[simp]
theorem bipartiteDoubleCoverSumIsoFinTwoProd_symm_apply {V : Type*} (X : SimpleGraph V)
    (p : Fin 2 × V) :
    (bipartiteDoubleCoverSumIsoFinTwoProd X).symm p = if p.1 = 0 then .inl p.2 else .inr p.2 := by
  rfl

/-- **Bipartite double cover factorizability** (Lemma 3.19): for every finite
simple graph `X`, `X.bipartiteDoubleCover` is MPF, factoring into `X ⊕g X` (`I_2 ⊗ A(X)`) and
the matching `.inl v ~ .inr v` (`A(K_2) ⊗ I_n`). -/
theorem isMPF_bipartiteDoubleCover {V : Type*} [Fintype V] (X : SimpleGraph V) :
    IsMPF X.bipartiteDoubleCover := by
  classical
  rw [iso_isMPF_iff (bipartiteDoubleCoverSumIsoFinTwoProd X),
    isMPF_iff_exists_mul_classicalAdjMatrix]
  let G : SimpleGraph (Fin 2 × V) :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ X.Adj p.2 q.2
      symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
      loopless.irrefl := fun _ h ↦ X.loopless.irrefl _ h.2 }
  let H : SimpleGraph (Fin 2 × V) :=
    { Adj := fun p q ↦ p.1 ≠ q.1 ∧ p.2 = q.2
      symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
      loopless.irrefl := fun _ h ↦ h.1 rfl }
  let X' : SimpleGraph (Fin 2 × V) :=
    { Adj := fun p q ↦ p.1 ≠ q.1 ∧ X.Adj p.2 q.2
      symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
      loopless.irrefl := fun _ h ↦ h.1 rfl }
  have hG : classicalAdjMatrix ℕ G = (1 : Matrix (Fin 2) (Fin 2) ℕ) ⊗ₖ classicalAdjMatrix ℕ X := by
    ext ⟨b₁, u⟩ ⟨b₂, v⟩
    by_cases hb : b₁ = b₂ <;> by_cases hX : X.Adj u v <;> simp [G, hb, hX]
  have hH : classicalAdjMatrix ℕ H =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (Fin 2)) ⊗ₖ (1 : Matrix V V ℕ) := by
    ext ⟨b₁, u⟩ ⟨b₂, v⟩
    by_cases hb : b₁ = b₂ <;> by_cases hv : u = v <;> simp [H, hb, hv]
  have hX' : classicalAdjMatrix ℕ X' =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (Fin 2)) ⊗ₖ classicalAdjMatrix ℕ X := by
    ext ⟨b₁, u⟩ ⟨b₂, v⟩
    by_cases hb : b₁ = b₂ <;> by_cases hX : X.Adj u v <;> simp [X', hb, hX]
  refine ⟨G, H, ?_⟩
  rw [hG, hH, hX', ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end BipartiteDoubleCover

/-! ### 2. Even Cycles and Full Cycle Classification (Corollary 3.20 & Theorem 3.21) -/

section Cycles

/-- For odd cycle length `2 * k + 1` (`1 ≤ k`), the bipartite double cover of
`cycleGraph (2 * k + 1)` is isomorphic to `cycleGraph (2 * (2 * k + 1))`
(Corollary 3.20). -/
theorem nonempty_bipartiteDoubleCover_cycleGraph_iso_of_odd {k : ℕ} (hk : 1 ≤ k) :
    Nonempty ((cycleGraph (2 * k + 1)).bipartiteDoubleCover ≃g cycleGraph (2 * (2 * k + 1))) := by
  let m := 2 * k + 1
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm2 : 2 ≤ m := by omega
  have h2m2 : 2 ≤ 2 * m := by omega
  let proj : Fin (2 * m) → Fin m := fun w ↦ ⟨w.val % m, Nat.mod_lt _ (by omega)⟩
  have h1_val : (1 : Fin (2 * m)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h1m_val : (1 : Fin m).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hproj_succ : ∀ w : Fin (2 * m), proj (w + 1) = proj w + 1 := fun w ↦ by
    apply Fin.ext
    change ((w + 1 : Fin (2 * m)).val) % m = (w.val % m + (1 : Fin m).val) % m
    rw [Fin.val_add, h1_val, h1m_val, Nat.mod_mod_of_dvd _ ⟨2, by omega⟩,
      Nat.add_mod w.val 1 m, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hpar_succ : ∀ w : Fin (2 * m), ((w + 1).val % 2 = 0) ↔ w.val % 2 ≠ 0 := fun w ↦ by
    rw [Fin.val_add, h1_val]
    have hmod : ((w.val + 1) % (2 * m)) % 2 = (w.val + 1) % 2 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)
    omega
  let toFun : Fin (2 * m) → Fin m ⊕ Fin m := fun w ↦
    if w.val % 2 = 0 then .inl (proj w) else .inr (proj w)
  let invFun : Fin m ⊕ Fin m → Fin (2 * m)
    | .inl i => if i.val % 2 = 0 then ⟨i.val, by omega⟩ else ⟨i.val + m, by omega⟩
    | .inr i => if i.val % 2 = 0 then ⟨i.val + m, by omega⟩ else ⟨i.val, by omega⟩
  have hleft : LeftInverse invFun toFun := fun w ↦ by
    rcases Nat.lt_or_ge w.val m with hlt | hge
    · have hmod : w.val % m = w.val := Nat.mod_eq_of_lt hlt
      by_cases hw : w.val % 2 = 0 <;> simp [toFun, invFun, proj, hw, hmod]
    · have hmod : w.val % m = w.val - m := by
        have hlt' : w.val - m < m := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
      have hm_odd : m % 2 = 1 := by dsimp [m]; omega
      by_cases hw : w.val % 2 = 0
      · have hpar : (w.val - m) % 2 ≠ 0 := by omega
        simp [toFun, invFun, proj, hw, hmod, hpar, Nat.sub_add_cancel hge]
      · have hpar : (w.val - m) % 2 = 0 := by omega
        simp [toFun, invFun, proj, hw, hmod, hpar, Nat.sub_add_cancel hge]
  have hright : RightInverse invFun toFun := by
    have hm_odd : m % 2 = 1 := by dsimp [m]; omega
    rintro (i | i) <;> by_cases hi : i.val % 2 = 0
    · simp [invFun, toFun, proj, hi, Nat.mod_eq_of_lt i.isLt]
    · have hi' : (i.val + m) % 2 = 0 := by omega
      have hmod : (i.val + m) % m = i.val := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      simp [invFun, toFun, proj, hi, hi', hmod]
    · have hi' : (i.val + m) % 2 ≠ 0 := by omega
      have hmod : (i.val + m) % m = i.val := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      simp [invFun, toFun, proj, hi, hi', hmod]
    · simp [invFun, toFun, proj, hi, Nat.mod_eq_of_lt i.isLt]
  have htoFun_inj : Injective toFun := hleft.injective
  have hsub_eq_add_one : ∀ {N : ℕ} [NeZero N] (a b : Fin N), a - b = 1 → a = b + 1 :=
    fun {N} _ a b h ↦ by rw [sub_eq_iff_eq_add, add_comm] at h; exact h
  have hadj_succ : ∀ w : Fin (2 * m),
      (cycleGraph m).bipartiteDoubleCover.Adj (toFun w) (toFun (w + 1)) := fun w ↦ by
    by_cases hw : w.val % 2 = 0 <;> by_cases hw1 : (w + 1).val % 2 = 0 <;>
      simp only [toFun, hw, hw1, ↓reduceIte]
    · exact absurd hw ((hpar_succ w).mp hw1)
    · simpa [hproj_succ] using
        (cycleGraph_adj_iff_of_two_le hm2 (proj w) (proj w + 1)).mpr
          (.inr (by rw [add_sub_cancel_left]))
    · simpa [hproj_succ] using
        (cycleGraph_adj_iff_of_two_le hm2 (proj w) (proj w + 1)).mpr
          (.inr (by rw [add_sub_cancel_left]))
    · exact absurd ((hpar_succ w).mpr hw) hw1
  let e : cycleGraph (2 * m) ≃g (cycleGraph m).bipartiteDoubleCover :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {u v} ↦ by
        change (cycleGraph m).bipartiteDoubleCover.Adj (toFun u) (toFun v) ↔
          (cycleGraph (2 * m)).Adj u v
        constructor
        · intro hadj
          have hside : v.val % 2 = 0 ↔ u.val % 2 ≠ 0 := by
            by_cases hu : u.val % 2 = 0 <;> by_cases hv : v.val % 2 = 0 <;>
              simp [toFun, hu, hv] at hadj ⊢
          have hcyc : (cycleGraph m).Adj (proj u) (proj v) := by
            by_cases hu : u.val % 2 = 0 <;> by_cases hv : v.val % 2 = 0 <;>
              simp only [toFun, hu, hv, ↓reduceIte] at hadj
            · simp at hadj
            · exact hadj
            · exact hadj
            · simp at hadj
          rw [cycleGraph_adj_iff_of_two_le hm2] at hcyc
          rcases hcyc with h | h
          · have hpeq : proj u = proj (v + 1) := by rw [hproj_succ]; exact hsub_eq_add_one _ _ h
            have hpar : u.val % 2 = 0 ↔ (v + 1).val % 2 = 0 := by
              rw [hpar_succ]; by_cases hu : u.val % 2 = 0 <;> simp [hu, hside]
            have hfeq : toFun u = toFun (v + 1) := by
              by_cases hu : u.val % 2 = 0 <;> by_cases hv1 : (v + 1).val % 2 = 0 <;>
                simp only [toFun, hu, hv1, ↓reduceIte]
              · rw [hpeq]
              · exact absurd (hpar.mp hu) hv1
              · exact absurd (hpar.mpr hv1) hu
              · rw [hpeq]
            have huv : u = v + 1 := htoFun_inj hfeq
            exact (cycleGraph_adj_iff_of_two_le h2m2 u v).mpr
              (.inl (by rw [huv, add_sub_cancel_left]))
          · have hpeq : proj v = proj (u + 1) := by rw [hproj_succ]; exact hsub_eq_add_one _ _ h
            have hpar : v.val % 2 = 0 ↔ (u + 1).val % 2 = 0 := by
              rw [hpar_succ]; exact hside
            have hfeq : toFun v = toFun (u + 1) := by
              by_cases hv : v.val % 2 = 0 <;> by_cases hu1 : (u + 1).val % 2 = 0 <;>
                simp only [toFun, hv, hu1, ↓reduceIte]
              · rw [hpeq]
              · exact absurd (hpar.mp hv) hu1
              · exact absurd (hpar.mpr hu1) hv
              · rw [hpeq]
            have hvu : v = u + 1 := htoFun_inj hfeq
            exact (cycleGraph_adj_iff_of_two_le h2m2 u v).mpr
              (.inr (by rw [hvu, add_sub_cancel_left]))
        · intro hadj
          rw [cycleGraph_adj_iff_of_two_le h2m2] at hadj
          rcases hadj with h | h
          · rw [hsub_eq_add_one _ _ h]; exact (hadj_succ v).symm
          · rw [hsub_eq_add_one _ _ h]; exact hadj_succ u }
  exact ⟨e.symm⟩

/-- Every even cycle `cycleGraph (2 * n)` with `2 ≤ n` is MPF (Corollary 3.20). -/
theorem isMPF_cycleGraph_two_mul {n : ℕ} (hn : 2 ≤ n) : IsMPF (cycleGraph (2 * n)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    have hk : 1 ≤ k := by omega
    have : NeZero (4 * k) := ⟨by omega⟩
    let iso : cycleGraph (2 * (2 * k)) ≃g
        circulantGraph ({(1 : ZMod (4 * k))} : Set (ZMod (4 * k))) := by
      rw [show 2 * (2 * k) = 4 * k from by ring]
      exact cycleGraphIsoCirculantOne (by omega)
    rw [iso_isMPF_iff iso, isMPF_iff_exists_mul_classicalAdjMatrix]
    exact ⟨_, _, mul_classicalAdjMatrix_circulant_four_mul hk⟩
  · obtain ⟨e⟩ := nonempty_bipartiteDoubleCover_cycleGraph_iso_of_odd (k := k) (by omega)
    exact (iso_isMPF_iff e).mp (isMPF_bipartiteDoubleCover (cycleGraph (2 * k + 1)))

/-- Boundary case: the empty cycle graph `cycleGraph 0` is MPF. -/
theorem isMPF_cycleGraph_zero : IsMPF (cycleGraph 0) :=
  isMPF_of_subsingleton (cycleGraph 0)

/-- Boundary case: `cycleGraph 2` (`K_2`) has `1` edge and is therefore not MPF. -/
theorem not_isMPF_cycleGraph_two : ¬ IsMPF (cycleGraph 2) := by
  intro hMPF
  obtain ⟨m, hm⟩ := hMPF.even_card_edgeFinset
  have h1 : (cycleGraph 2).edgeFinset.card = 1 := by decide
  omega

/-- **Cycle MPF classification** (Theorem 3.21): for `3 ≤ n`, `cycleGraph n` is
MPF if and only if `n` is even. -/
theorem isMPF_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) : IsMPF (cycleGraph n) ↔ Even n := by
  constructor
  · intro hMPF
    rcases Nat.even_or_odd n with hev | ⟨k, rfl⟩
    · exact hev
    · exact False.elim (not_isMPF_cycleGraph_odd (by omega) hMPF)
  · rintro ⟨k, rfl⟩
    rw [← two_mul]
    exact isMPF_cycleGraph_two_mul (by omega)

/-- Erratum check for Corollary 3.20: for even `2 * k` (`1 ≤ k`),
`(cycleGraph (2 * k)).bipartiteDoubleCover` is disconnected because `cycleGraph (2 * k)` is
bipartite. -/
theorem not_connected_bipartiteDoubleCover_cycleGraph_even {k : ℕ} (hk : 1 ≤ k) :
    ¬ (cycleGraph (2 * k)).bipartiteDoubleCover.Connected := by
  let c : Fin (2 * k) ⊕ Fin (2 * k) → Bool
    | .inl i => decide (i.val % 2 = 0)
    | .inr i => decide (i.val % 2 = 1)
  have hcne : c (.inl ⟨0, by omega⟩) ≠ c (.inr ⟨0, by omega⟩) := by
    simp [c]
  refine not_connected_of_color_invariant ((cycleGraph (2 * k)).bipartiteDoubleCover) c
    (fun u v huv ↦ ?_) (u₀ := .inl ⟨0, by omega⟩) (v₀ := .inr ⟨0, by omega⟩) hcne
  have hadj_par : ∀ i j : Fin (2 * k), (cycleGraph (2 * k)).Adj i j → i.val % 2 ≠ j.val % 2 := by
    intro i j hij
    rw [cycleGraph_adj'] at hij
    have hmod2 : ∀ a b : Fin (2 * k), (a - b).val = 1 → a.val % 2 ≠ b.val % 2 := by
      intro a b hab
      have hsub := Fin.val_sub a b
      rw [hab] at hsub
      have hm : ((2 * k - b.val + a.val) % (2 * k)) % 2 = (2 * k - b.val + a.val) % 2 :=
        Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)
      omega
    rcases hij with h | h
    · exact hmod2 i j h
    · exact (hmod2 j i h).symm
  rcases u with i | i <;> rcases v with j | j
  · simp at huv
  · have := hadj_par i j (by simpa using huv); simp only [c, decide_eq_decide]; omega
  · have := hadj_par i j (by simpa using huv); simp only [c, decide_eq_decide]; omega
  · simp at huv

/-- Erratum check at `n = 4`: `(cycleGraph 4).bipartiteDoubleCover` is not isomorphic to
`cycleGraph 8`. -/
theorem isEmpty_bipartiteDoubleCover_cycleGraph_four_iso_cycleGraph_eight :
    IsEmpty ((cycleGraph 4).bipartiteDoubleCover ≃g cycleGraph 8) :=
  isEmpty_iso_of_not_connected_of_connected
    (not_connected_bipartiteDoubleCover_cycleGraph_even (k := 2) (by omega))
    connected_cycleGraph_add_one

end Cycles

/-! ### 3. Twin Blowup $J_2 \otimes A(G)$ (Lemma 3.22) -/

section TwinBlowup

/-- Twin blowup of `G : SimpleGraph V` on `Fin 2 × V`, having adjacency matrix `J_2 ⊗ A(G)`. -/
def twinBlowup {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin 2 × V) where
  Adj p q := G.Adj p.2 q.2
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := G.loopless.irrefl _ h

/-- Definitional unfolding of `twinBlowup`. -/
lemma twinBlowup_def {V : Type*} (G : SimpleGraph V) :
    twinBlowup G =
      { Adj := fun p q : Fin 2 × V ↦ G.Adj p.2 q.2
        symm.symm := fun _ _ h ↦ h.symm
        loopless.irrefl := fun _ h ↦ G.loopless.irrefl _ h } := by rfl

/-- Adjacency characterization for `twinBlowup`. -/
@[simp, grind =]
theorem twinBlowup_adj {V : Type*} (G : SimpleGraph V) (p q : Fin 2 × V) :
    (twinBlowup G).Adj p q ↔ G.Adj p.2 q.2 := .rfl

/-- Decidable adjacency on `twinBlowup G`. -/
instance instDecidableRelTwinBlowupAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (twinBlowup G).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (G.Adj p.2 q.2))

/-- The classical adjacency matrix of `twinBlowup G` equals `J_2 ⊗ A(G)`. -/
theorem classicalAdjMatrix_twinBlowup {V : Type*} (G : SimpleGraph V) :
    classicalAdjMatrix ℕ (twinBlowup G) =
      Matrix.kronecker (Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℕ))) (classicalAdjMatrix ℕ G) := by
  ext ⟨b₁, u⟩ ⟨b₂, v⟩
  by_cases h : G.Adj u v <;> simp [h]

/-- **Twin blowup factorizability** (repaired Lemma 3.22): for every finite
simple graph `G`, `twinBlowup G` is MPF, factoring into `twinBlowup G` itself (`J_2 ⊗ A(G)`) and
the matching `(b₁, u) ~ (b₂, v) ↔ b₁ ≠ b₂ ∧ u = v` (`A(K_2) ⊗ I_n`). -/
theorem isMPF_twinBlowup {V : Type*} [Fintype V] (G : SimpleGraph V) : IsMPF (twinBlowup G) := by
  classical
  rw [isMPF_iff_exists_mul_classicalAdjMatrix]
  let H : SimpleGraph (Fin 2 × V) :=
    { Adj := fun p q ↦ p.1 ≠ q.1 ∧ p.2 = q.2
      symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
      loopless.irrefl := fun _ h ↦ h.1 rfl }
  have hH : classicalAdjMatrix ℕ H =
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (Fin 2)) ⊗ₖ (1 : Matrix V V ℕ) := by
    ext ⟨b₁, u⟩ ⟨b₂, v⟩
    by_cases hb : b₁ = b₂ <;> by_cases hv : u = v <;> simp [H, hb, hv]
  have hJ2 : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) *
      classicalAdjMatrix ℕ (⊤ : SimpleGraph (Fin 2)) =
      Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨twinBlowup G, H, ?_⟩
  rw [classicalAdjMatrix_twinBlowup, hH]
  change (Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℕ)) ⊗ₖ classicalAdjMatrix ℕ G) *
      (classicalAdjMatrix ℕ (⊤ : SimpleGraph (Fin 2)) ⊗ₖ (1 : Matrix V V ℕ)) =
      Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℕ)) ⊗ₖ classicalAdjMatrix ℕ G
  rw [← Matrix.mul_kronecker_mul, hJ2, Matrix.mul_one]

/-- `Fin (2 * n)` form of `isMPF_twinBlowup`: relabeling `twinBlowup G` along `finProdFinEquiv`
is MPF for any `G : SimpleGraph (Fin n)`. -/
theorem isMPF_twinBlowup_fin_two_mul {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsMPF (relabel (twinBlowup G) finProdFinEquiv) :=
  (iso_isMPF_iff (relabelIso (twinBlowup G) finProdFinEquiv)).mp (isMPF_twinBlowup G)

end TwinBlowup

/-! ### 4. Factorization of $C_{4n}$ into $C_{4n}$ and a Matching & `blockMatching` Erratum -/

section CycleFourMulAndBlockMatching

/-- **$C_{4n}$ into $C_{4n}$ and a matching** (Corollary, lines 1290–1297): for every `1 ≤ n`,
`cycleGraph (4 * n)` factors as a loopless graphical matrix product of a copy of
`cycleGraph (4 * n)` and a `1`-factor matching (`H = hμ.toSimpleGraph`). -/
theorem exists_mpf_cycleGraph_four_mul_into_cycle_and_matching {n : ℕ} (hn : 1 ≤ n) :
    ∃ G H : SimpleGraph (Fin (4 * n)),
      Nonempty (G ≃g cycleGraph (4 * n)) ∧
      (∃ (μ : Fin (4 * n) → Fin (4 * n)) (hμ : H.IsOneFactor μ), H = hμ.toSimpleGraph) ∧
      IsGraphicalPair G (Equiv.refl _) H (Equiv.refl _) ∧
      (graphicalProductDigraph G (Equiv.refl _) H (Equiv.refl _)).IsLoopless ∧
      graphicalMatrixProduct G (Equiv.refl _) H (Equiv.refl _) = cycleGraph (4 * n) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  let e : Fin (4 * n) ≃ ZMod (4 * n) := (ZMod.finEquiv (4 * n)).toEquiv
  let G' : SimpleGraph (ZMod (4 * n)) :=
    circulantGraph ({((2 * n - 1 : ℕ) : ZMod (4 * n))} : Set (ZMod (4 * n)))
  let H' : SimpleGraph (ZMod (4 * n)) :=
    circulantGraph ({((2 * n : ℕ) : ZMod (4 * n))} : Set (ZMod (4 * n)))
  let G : SimpleGraph (Fin (4 * n)) := relabel G' e.symm
  let H : SimpleGraph (Fin (4 * n)) := relabel H' e.symm
  have hcop : Nat.Coprime (2 * n - 1) (4 * n) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (2 * n - 1) (4 * n) ∣ 2 * n - 1 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (2 * n - 1) (4 * n) ∣ 2 * (2 * n - 1) + 2 := by
      simpa [show 2 * (2 * n - 1) + 2 = 4 * n from by omega] using
        Nat.gcd_dvd_right (2 * n - 1) (4 * n)
    have hd_two : Nat.gcd (2 * n - 1) (4 * n) ∣ 2 :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd1 2)).mp hd2
    rcases (Nat.dvd_prime Nat.prime_two).mp hd_two with h1 | h2
    · exact h1
    · exfalso; obtain ⟨k, hk⟩ := h2 ▸ hd1; omega
  have hisoG' : G' ≃g circulantGraph ({(1 : ZMod (4 * n))} : Set (ZMod (4 * n))) :=
    (circulantSingletonIsoOfIsUnit ((ZMod.isUnit_iff_coprime (2 * n - 1) (4 * n)).mpr hcop)).symm
  have hisoG : G ≃g cycleGraph (4 * n) :=
    (relabelIso G' e.symm).symm.trans (hisoG'.trans (cycleGraphIsoCirculantOne (by omega)).symm)
  let s : ZMod (4 * n) := ((2 * n : ℕ) : ZMod (4 * n))
  have hs_ne0 : s ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have hsum : s + s = 0 := by
    rw [show s + s = ((4 * n : ℕ) : ZMod (4 * n)) from by dsimp [s]; push_cast; ring,
      ZMod.natCast_self]
  have hH'_one : H'.IsOneFactor (fun x ↦ x + s) := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only
      rw [add_assoc, hsum, add_zero]
    · simp only [H', circulantGraph_adj, Set.mem_singleton_iff]
      exact ⟨fun heq ↦ hs_ne0 (by linear_combination -heq), .inr (by ring)⟩
  have hH'_adj : ∀ x y : ZMod (4 * n), H'.Adj x y ↔ x + s = y := fun x y ↦ by
    simp only [H', circulantGraph_adj, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hy ↦ ?_⟩
    · change x - y = s ∨ y - x = s at h
      rcases h with h | h
      · calc x + s = (y + s) + s := by linear_combination h
          _ = y + (s + s) := add_assoc y s s
          _ = y := by rw [hsum, add_zero]
      · rw [← h, add_comm, sub_add_cancel]
    · refine ⟨fun hxy ↦ hs_ne0 ?_, .inr (by rw [← hy]; ring)⟩
      exact (add_left_cancel (by rw [hy, hxy, add_zero])).symm
  let isoH : H' ≃g H := relabelIso H' e.symm
  let μ : Fin (4 * n) → Fin (4 * n) := fun w ↦ isoH (isoH.symm w + s)
  have hμ : H.IsOneFactor μ := hH'_one.congr isoH
  have hH_eq : H = hμ.toSimpleGraph := by
    ext v w
    rw [hμ.toSimpleGraph_adj, ← isoH.symm.map_rel_iff, hH'_adj]
    refine ⟨fun h ↦ by dsimp [μ]; rw [h, isoH.apply_symm_apply], fun h ↦ ?_⟩
    simpa [μ] using congrArg isoH.symm h
  have hcyc_eq : relabel (circulantGraph ({(1 : ZMod (4 * n))} : Set (ZMod (4 * n)))) e.symm =
      cycleGraph (4 * n) := by
    ext u v
    rw [relabel_adj, Equiv.symm_symm]
    change (circulantGraph _).Adj (cycleGraphIsoCirculantOne (m := 4 * n) (by omega) u)
      (cycleGraphIsoCirculantOne (m := 4 * n) (by omega) v) ↔ (cycleGraph (4 * n)).Adj u v
    exact (cycleGraphIsoCirculantOne (m := 4 * n) (by omega)).map_rel_iff
  have hmat : matrixProductAdj G (Equiv.refl _) H (Equiv.refl _) =
      classicalAdjMatrix ℕ (cycleGraph (4 * n)) := by
    rw [matrixProductAdj_def, relabel_refl, relabel_refl]
    change classicalAdjMatrix ℕ (relabel G' e.symm) *
        classicalAdjMatrix ℕ (relabel H' e.symm) = _
    rw [classicalAdjMatrix_relabel, classicalAdjMatrix_relabel, reindex_mul_reindex,
      mul_classicalAdjMatrix_circulant_four_mul hn, ← classicalAdjMatrix_relabel, hcyc_eq]
  have hpair : IsGraphicalPair G (Equiv.refl _) H (Equiv.refl _) := by
    rw [isGraphicalPair_iff, hmat]
    exact ⟨isSymm_classicalAdjMatrix ℕ _, isZeroOneMatrix_classicalAdjMatrix ℕ _⟩
  have hloop : (graphicalProductDigraph G (Equiv.refl _) H (Equiv.refl _)).IsLoopless := by
    rw [hpair.graphicalProductDigraph_isLoopless_iff_diag_eq_zero]
    intro i; rw [hmat, classicalAdjMatrix_apply_self]
  have hprod : graphicalMatrixProduct G (Equiv.refl _) H (Equiv.refl _) = cycleGraph (4 * n) := by
    ext i j
    rw [hpair.graphicalMatrixProduct_adj_iff hloop i j, hmat]
    by_cases hadj : (cycleGraph (4 * n)).Adj i j
    · rw [classicalAdjMatrix_apply_of_adj ℕ hadj]; exact ⟨fun _ ↦ hadj, fun _ ↦ rfl⟩
    · rw [classicalAdjMatrix_apply_of_not_adj ℕ hadj]; exact ⟨by omega, fun h ↦ (hadj h).elim⟩
  exact ⟨G, H, ⟨hisoG⟩, ⟨μ, hμ, hH_eq⟩, hpair, hloop, hprod⟩

/-- Disjoint union `n K_2` on `Fin n × Fin 2`, whose adjacency matrix is
`diag(A(K_2), ..., A(K_2))`. -/
def blockMatching (n : ℕ) : SimpleGraph (Fin n × Fin 2) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

/-- Definitional unfolding of `blockMatching`. -/
lemma blockMatching_def (n : ℕ) :
    blockMatching n =
      { Adj := fun p q : Fin n × Fin 2 ↦ p.1 = q.1 ∧ p.2 ≠ q.2
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
        loopless.irrefl := fun _ h ↦ h.2 rfl } := by rfl

/-- Adjacency characterization for `blockMatching`. -/
@[simp, grind =]
theorem blockMatching_adj (n : ℕ) (p q : Fin n × Fin 2) :
    (blockMatching n).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := .rfl

/-- Decidable adjacency on `blockMatching n`. -/
instance instDecidableRelBlockMatchingAdj (n : ℕ) : DecidableRel (blockMatching n).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

/-- Erratum check at `n = 2`: `twinBlowup (blockMatching 2)` (adjacency matrix
`J_2 ⊗ diag(A(K_2), A(K_2))`) is disconnected. -/
theorem not_connected_twinBlowup_blockMatching_two :
    ¬ (twinBlowup (blockMatching 2)).Connected := by
  refine not_connected_of_color_invariant _ (fun p ↦ decide (p.2.1 = 0))
    (fun p q hpq ↦ ?_) (u₀ := (0, (0, 0))) (v₀ := (0, (1, 0))) (by decide)
  rw [twinBlowup_adj, blockMatching_adj] at hpq
  rw [hpq.1]

/-- Erratum check at `n = 2`: `twinBlowup (blockMatching 2)` is not isomorphic to
`cycleGraph 8`. -/
theorem isEmpty_twinBlowup_blockMatching_two_iso_cycleGraph_eight :
    IsEmpty (twinBlowup (blockMatching 2) ≃g cycleGraph 8) :=
  isEmpty_iso_of_not_connected_of_connected
    not_connected_twinBlowup_blockMatching_two connected_cycleGraph_add_one

end CycleFourMulAndBlockMatching

/-! ### 5. Web Graphs $W_{2n,2}$ and M\"obius Ladders (Corollary 3.24) -/

section WebGraphsAndMobiusLadders

/-- **Every even web graph $W_{2n,2}$ is MPF** (Corollary 3.24): holds for
all `n : ℕ` by direct factorization via the antipodal half-turn spoke-swap involution. -/
theorem isMPF_webGraph_two_mul (n : ℕ) : IsMPF (webGraph (2 * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin 2 × Fin (2 * 0)) := ⟨fun ⟨_, i⟩ ↦ Fin.elim0 (Fin.cast (by omega) i)⟩
    exact isMPF_of_subsingleton (webGraph (2 * 0))
  · have : NeZero (2 * n) := ⟨by omega⟩
    let s : Fin (2 * n) := ⟨n, by omega⟩
    have hs_ne0 : s ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [s] at hv; exact absurd hv (by omega)
    have hs_add : s + s = 0 := by
      apply Fin.ext; change (n + n) % (2 * n) = 0
      rw [show n + n = 2 * n from by ring, Nat.mod_self]
    let σ : Equiv.Perm (Fin 2 × Fin (2 * n)) :=
      { toFun := fun p ↦ (1 - p.1, p.2 + s)
        invFun := fun p ↦ (1 - p.1, p.2 + s)
        left_inv := fun ⟨b, i⟩ ↦ by
          ext
          · fin_cases b <;> rfl
          · change (i + s + s).val = i.val
            rw [add_assoc, hs_add, add_zero]
        right_inv := fun ⟨b, i⟩ ↦ by
          ext
          · fin_cases b <;> rfl
          · change (i + s + s).val = i.val
            rw [add_assoc, hs_add, add_zero] }
    have hσ_inv : ∀ x, σ (σ x) = x := σ.left_inv
    have hσ_ne : ∀ x, σ x ≠ x := fun ⟨b, i⟩ heq ↦ by
      have hb := congrArg Prod.fst heq; fin_cases b <;> simp_all [σ]
    have hσ_aut : ∀ x y, (webGraph (2 * n)).Adj (σ x) (σ y) ↔ (webGraph (2 * n)).Adj x y := by
      rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [webGraph_adj, σ, Equiv.coe_fn_mk]
      have hb_eq : (1 - b₁ = 1 - b₂) ↔ b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> decide
      have hi_eq : (i₁ + s = i₂ + s) ↔ i₁ = i₂ := add_left_inj s
      have hcyc : (cycleGraph (2 * n)).Adj (i₁ + s) (i₂ + s) ↔ (cycleGraph (2 * n)).Adj i₁ i₂ := by
        rw [cycleGraph_adj', cycleGraph_adj', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
      simp only [ne_eq, hb_eq, hi_eq, hcyc]
    have hσ_not_adj : ∀ x, ¬ (webGraph (2 * n)).Adj x (σ x) := by
      rintro ⟨b, i⟩ hadj
      simp only [webGraph_adj, σ, Equiv.coe_fn_mk] at hadj
      rcases hadj with ⟨_, hi⟩ | ⟨_, hb⟩
      · exact hs_ne0 (add_left_cancel (by rw [← hi, add_zero])).symm
      · fin_cases b <;> simp at hb
    let G : SimpleGraph (Fin 2 × Fin (2 * n)) :=
      { Adj := fun x y ↦ (webGraph (2 * n)).Adj x (σ y)
        symm.symm := fun x y h ↦ by
          have h1 : (webGraph (2 * n)).Adj (σ y) (σ (σ x)) := by
            rw [hσ_inv]; exact h.symm
          exact (hσ_aut y (σ x)).mp h1
        loopless.irrefl := fun x h ↦ hσ_not_adj x h }
    let H : SimpleGraph (Fin 2 × Fin (2 * n)) :=
      { Adj := fun x y ↦ y = σ x
        symm.symm := fun x y h ↦ by rw [h, hσ_inv]
        loopless.irrefl := fun x h ↦ hσ_ne x h.symm }
    rw [isMPF_iff_exists_mul_classicalAdjMatrix]
    refine ⟨G, H, ?_⟩
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
    · have hHy : H.Adj (σ y) y := (hσ_inv y).symm
      rw [classicalAdjMatrix_apply_of_adj ℕ hHy, mul_one]
      have hG : G.Adj x (σ y) ↔ (webGraph (2 * n)).Adj x y := by
        change (webGraph (2 * n)).Adj x (σ (σ y)) ↔ _; rw [hσ_inv y]
      by_cases hadj : G.Adj x (σ y)
      · rw [classicalAdjMatrix_apply_of_adj ℕ hadj,
          classicalAdjMatrix_apply_of_adj ℕ (hG.mp hadj)]
      · rw [classicalAdjMatrix_apply_of_not_adj ℕ hadj,
          classicalAdjMatrix_apply_of_not_adj ℕ (mt hG.mpr hadj)]
    · intro k _ hkne
      have hnot : ¬ H.Adj k y := fun hk ↦ hkne (by
        have hk' : y = σ k := hk
        rw [hk', hσ_inv])
      rw [classicalAdjMatrix_apply_of_not_adj ℕ hnot, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The M\"obius ladder $Ci_{2m}(1, m)$ on `ZMod (2 * m)`. -/
def mobiusLadder (m : ℕ) : SimpleGraph (ZMod (2 * m)) :=
  circulantGraph {1, (m : ZMod (2 * m))}

/-- Definitional unfolding of `mobiusLadder`. -/
lemma mobiusLadder_def (m : ℕ) :
    mobiusLadder m = circulantGraph ({1, (m : ZMod (2 * m))} : Set (ZMod (2 * m))) := by rfl

/-- Adjacency characterization for `mobiusLadder`. -/
@[simp, grind =]
theorem mobiusLadder_adj (m : ℕ) (u v : ZMod (2 * m)) :
    (mobiusLadder m).Adj u v ↔
      u ≠ v ∧ (u - v = 1 ∨ u - v = (m : ZMod (2 * m)) ∨
        v - u = 1 ∨ v - u = (m : ZMod (2 * m))) := by
  simp only [mobiusLadder_def, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    or_assoc]

/-- Decidable adjacency on `mobiusLadder m`. -/
instance instDecidableRelMobiusLadderAdj (m : ℕ) : DecidableRel (mobiusLadder m).Adj :=
  fun u v ↦ decidable_of_iff' _ (mobiusLadder_adj m u v)

/-- For even `n = 2 * k` (`1 ≤ k`), the bipartite double cover of `mobiusLadder (2 * k)` is
isomorphic to `webGraph (4 * k)` (matching the proof of Corollary 3.24). -/
theorem nonempty_bipartiteDoubleCover_mobiusLadder_iso_webGraph {k : ℕ} (hk : 1 ≤ k) :
    Nonempty ((mobiusLadder (2 * k)).bipartiteDoubleCover ≃g webGraph (4 * k)) := by
  rw [show 4 * k = 2 * (2 * k) from by ring]
  let N := 2 * (2 * k)
  have : NeZero N := ⟨by omega⟩
  have h1lt : Fact (1 < N) := ⟨by omega⟩
  let e : Fin N ≃+* ZMod N := ZMod.finEquiv N
  let mZ : ZMod N := ((2 * k : ℕ) : ZMod N)
  have hmZ_val : mZ.val = 2 * k := ZMod.val_natCast_of_lt (by omega)
  have hmZ_ne0 : mZ ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [hmZ_val, ZMod.val_zero] at hv; omega
  have hmZ_neg : -mZ = mZ := neg_eq_iff_add_eq_zero.mpr (by
    rw [show mZ + mZ = (N : ZMod N) from by dsimp [mZ, N]; push_cast; ring, ZMod.natCast_self])
  have h1_val : (1 : ZMod N).val = 1 := ZMod.val_one N
  have h1ne0 : (1 : ZMod N) ≠ 0 := fun h ↦ by have := ZMod.one_eq_zero_iff.mp h; omega
  have hadd_mZ_par : ∀ z : ZMod N, (z + mZ).val % 2 = z.val % 2 := fun z ↦ by
    rw [ZMod.val_add, hmZ_val, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 * k))]
    omega
  have hsub_mZ_par : ∀ z : ZMod N, (z - mZ).val % 2 = z.val % 2 := fun z ↦ by
    rw [sub_eq_add_neg, hmZ_neg]; exact hadd_mZ_par z
  have hval_symm : ∀ z : ZMod N, (e.symm z).val = z.val := fun z ↦ by
    rw [← val_finEquiv, e.apply_symm_apply]
  have he_val : ∀ i : Fin N, (e i).val = i.val := val_finEquiv
  let toFun : Fin 2 × Fin N → ZMod N ⊕ ZMod N
    | (0, i) => if i.val % 2 = 0 then .inl (e i) else .inr (e i)
    | (1, i) => if i.val % 2 = 0 then .inr (e i + mZ) else .inl (e i + mZ)
  let invFun : ZMod N ⊕ ZMod N → Fin 2 × Fin N
    | .inl z => if z.val % 2 = 0 then (0, e.symm z) else (1, e.symm (z - mZ))
    | .inr z => if z.val % 2 = 0 then (1, e.symm (z - mZ)) else (0, e.symm z)
  have hleft : LeftInverse invFun toFun := by
    rintro ⟨b, i⟩
    fin_cases b <;> by_cases hi : i.val % 2 = 0 <;>
      simp [toFun, invFun, hi, he_val, hadd_mZ_par, add_sub_cancel_right]
  have hright : RightInverse invFun toFun := by
    rintro (z | z) <;> by_cases hz : z.val % 2 = 0 <;>
      simp only [invFun, toFun, hz, ↓reduceIte, hval_symm, hsub_mZ_par,
        RingEquiv.apply_symm_apply, sub_add_cancel]
  let coord : Fin 2 × Fin N → ZMod N := fun p ↦ e p.2 + (if p.1 = 0 then 0 else mZ)
  let side : Fin 2 × Fin N → Bool := fun p ↦ xor (p.1 == 1) (decide (p.2.val % 2 = 1))
  have hcoord_toFun : ∀ p q : Fin 2 × Fin N,
      (mobiusLadder (2 * k)).bipartiteDoubleCover.Adj (toFun p) (toFun q) ↔
        side p ≠ side q ∧ (mobiusLadder (2 * k)).Adj (coord p) (coord q) := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
    fin_cases b₁ <;> fin_cases b₂ <;> by_cases h₁ : i₁.val % 2 = 0 <;>
      by_cases h₂ : i₂.val % 2 = 0 <;>
      simp [toFun, coord, side, h₁, h₂, show (i₁.val % 2 = 1) ↔ i₁.val % 2 ≠ 0 from by omega,
        show (i₂.val % 2 = 1) ↔ i₂.val % 2 ≠ 0 from by omega]
  have hcyc_iff : ∀ i₁ i₂ : Fin N,
      (cycleGraph N).Adj i₁ i₂ ↔ e i₁ - e i₂ = 1 ∨ e i₂ - e i₁ = 1 := fun i₁ i₂ ↦ by
    rw [cycleGraph_adj_iff_of_two_le (by dsimp [N]; omega)]
    rw [show (e i₁ - e i₂ = 1) ↔ i₁ - i₂ = 1 from by
      rw [← map_sub e, ← map_one e]; exact e.injective.eq_iff]
    rw [show (e i₂ - e i₁ = 1) ↔ i₂ - i₁ = 1 from by
      rw [← map_sub e, ← map_one e]; exact e.injective.eq_iff]
  have he_sub_par : ∀ i₁ i₂ : Fin N,
      (e i₁ - e i₂).val % 2 = if i₁.val % 2 = i₂.val % 2 then 0 else 1 := fun i₁ i₂ ↦ by
    have hsum : (e i₁ - e i₂).val + (e i₂).val ≡ (e i₁).val [MOD N] := by
      rw [Nat.ModEq, ← ZMod.val_add, sub_add_cancel, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hmod2 := Nat.ModEq.of_dvd (dvd_mul_right 2 (2 * k)) hsum
    rw [Nat.ModEq, val_finEquiv, val_finEquiv] at hmod2
    split_ifs <;> omega
  let iso : webGraph N ≃g (mobiusLadder (2 * k)).bipartiteDoubleCover :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {p q} ↦ by
        change (mobiusLadder (2 * k)).bipartiteDoubleCover.Adj (toFun p) (toFun q) ↔
          (webGraph N).Adj p q
        rw [hcoord_toFun]
        rcases p with ⟨b₁, i₁⟩
        rcases q with ⟨b₂, i₂⟩
        simp only [webGraph_adj, mobiusLadder_adj]
        by_cases hb : b₁ = b₂
        · subst hb
          have hside : side (b₁, i₁) ≠ side (b₁, i₂) ↔ i₁.val % 2 ≠ i₂.val % 2 := by
            fin_cases b₁ <;> simp [side] <;> omega
          have hdiff : coord (b₁, i₁) - coord (b₁, i₂) = e i₁ - e i₂ := by
            dsimp [coord]; ring
          have hdiff' : coord (b₁, i₂) - coord (b₁, i₁) = e i₂ - e i₁ := by
            dsimp [coord]; ring
          have hinj : coord (b₁, i₁) ≠ coord (b₁, i₂) ↔ e i₁ ≠ e i₂ :=
            not_congr (add_left_inj _)
          rw [hside, hdiff, hdiff', hinj]
          simp only [ne_eq, not_true_eq_false, false_and, and_true, false_or, hcyc_iff]
          constructor
          · rintro ⟨hpar, hne, hsub⟩
            rcases hsub with h | h | h | h
            · exact .inl h
            · exfalso
              have hp := he_sub_par i₁ i₂; simp only [hpar, ↓reduceIte] at hp
              have hv := congrArg (fun z : ZMod N ↦ z.val % 2) h
              rw [show ((2 * k : ℕ) : ZMod N) = mZ from rfl, hmZ_val] at hv; omega
            · exact .inr h
            · exfalso
              have hp := he_sub_par i₂ i₁; simp only [Ne.symm hpar, ↓reduceIte] at hp
              have hv := congrArg (fun z : ZMod N ↦ z.val % 2) h
              rw [show ((2 * k : ℕ) : ZMod N) = mZ from rfl, hmZ_val] at hv; omega
          · rintro (h | h)
            · have hp : i₁.val % 2 ≠ i₂.val % 2 := fun hpeq ↦ by
                have h0 := he_sub_par i₁ i₂; simp only [hpeq, ↓reduceIte, h, h1_val] at h0; omega
              exact ⟨hp, fun heq ↦ h1ne0 (by rw [← h, heq, sub_self]), .inl h⟩
            · have hp : i₁.val % 2 ≠ i₂.val % 2 := fun hpeq ↦ by
                have h0 := he_sub_par i₂ i₁
                simp only [hpeq.symm, ↓reduceIte, h, h1_val] at h0; omega
              exact ⟨hp, fun heq ↦ h1ne0 (by rw [← h, heq, sub_self]), .inr (.inr (.inl h))⟩
        · have hside : side (b₁, i₁) ≠ side (b₂, i₂) ↔ i₁.val % 2 = i₂.val % 2 := by
            fin_cases b₁ <;> fin_cases b₂ <;> simp_all [side] <;> omega
          have hdiff : coord (b₁, i₁) - coord (b₂, i₂) = e i₁ - e i₂ + mZ := by
            fin_cases b₁ <;> fin_cases b₂
            · exact absurd rfl hb
            · simp [coord]; linear_combination hmZ_neg
            · simp [coord]; ring
            · exact absurd rfl hb
          have hdiff' : coord (b₂, i₂) - coord (b₁, i₁) = e i₂ - e i₁ + mZ := by
            fin_cases b₁ <;> fin_cases b₂
            · exact absurd rfl hb
            · simp [coord]; ring
            · simp [coord]; linear_combination hmZ_neg
            · exact absurd rfl hb
          rw [hside, hdiff, hdiff']
          simp only [hb, ne_eq, not_false_eq_true, true_and, and_false, or_false]
          constructor
          · rintro ⟨hpar, hne, hsub⟩
            apply e.injective
            have hmZ' : ((2 * k : ℕ) : ZMod N) = mZ := rfl
            rcases hsub with h | h | h | h
            · exfalso
              have hp := he_sub_par i₁ i₂; simp only [hpar, ↓reduceIte] at hp
              rw [← hadd_mZ_par (e i₁ - e i₂), h, h1_val] at hp; omega
            · rw [hmZ'] at h
              exact sub_eq_zero.mp (by linear_combination h)
            · exfalso
              have hp := he_sub_par i₂ i₁; simp only [hpar.symm, ↓reduceIte] at hp
              rw [← hadd_mZ_par (e i₂ - e i₁), h, h1_val] at hp; omega
            · rw [hmZ'] at h
              exact (sub_eq_zero.mp (by linear_combination h)).symm
          · intro heq; subst heq
            refine ⟨rfl, fun h ↦ hmZ_ne0 ?_, .inr (.inl ?_)⟩
            · fin_cases b₁ <;> fin_cases b₂
              · exact absurd rfl hb
              · simpa [coord] using h
              · simpa [coord] using h
              · exact absurd rfl hb
            · change e i₁ - e i₁ + mZ = mZ; ring }
  exact ⟨iso.symm⟩

/-- Erratum check at `n = 3`: `(mobiusLadder 3).bipartiteDoubleCover` is disconnected because
`mobiusLadder 3` (`K_{3,3}`) is bipartite. -/
theorem not_connected_bipartiteDoubleCover_mobiusLadder_three :
    ¬ (mobiusLadder 3).bipartiteDoubleCover.Connected := by
  let c : ZMod 6 ⊕ ZMod 6 → Bool
    | .inl x => decide (x.val % 2 = 0)
    | .inr x => decide (x.val % 2 = 1)
  refine not_connected_of_color_invariant _ c (fun u v huv ↦ ?_) (u₀ := .inl 0)
    (v₀ := .inr 0) (by decide)
  have hmod : ∀ x y : ZMod 6, (mobiusLadder 3).Adj x y →
      decide (x.val % 2 = 0) = decide (y.val % 2 = 1) := by decide
  rcases u with x | x <;> rcases v with y | y
  · simp at huv
  · exact hmod x y (by simpa using huv)
  · exact (hmod y x (by simpa using huv.symm)).symm
  · simp at huv

/-- Erratum check at `n = 3`: `(mobiusLadder 3).bipartiteDoubleCover` is not isomorphic to
`webGraph 6` (`W_{6,2}`). -/
theorem isEmpty_bipartiteDoubleCover_mobiusLadder_three_iso_webGraph_six :
    IsEmpty ((mobiusLadder 3).bipartiteDoubleCover ≃g webGraph 6) := by
  have hweb : (webGraph 6).Connected := by
    rw [webGraph_def]
    exact connected_boxProd.mpr ⟨SimpleGraph.connected_top, connected_cycleGraph_add_one (n := 5)⟩
  exact isEmpty_iso_of_not_connected_of_connected
    not_connected_bipartiteDoubleCover_mobiusLadder_three hweb

end WebGraphsAndMobiusLadders

/-! ### 6. Circulants $Ci_{2n+1}(n-1, n)$ and the $n = 3$ Example (Proposition `\label{circ}`) -/

section CirculantHalfStep

/-- The circulant graph $Ci_{2n+1}(n - 1, n)$ on `ZMod (2 * n + 1)`. -/
def circulantHalfStep (n : ℕ) : SimpleGraph (ZMod (2 * n + 1)) :=
  circulantGraph ({((n - 1 : ℕ) : ZMod (2 * n + 1)), (n : ZMod (2 * n + 1))} :
    Set (ZMod (2 * n + 1)))

/-- Definitional unfolding of `circulantHalfStep`. -/
lemma circulantHalfStep_def (n : ℕ) :
    circulantHalfStep n =
      circulantGraph ({((n - 1 : ℕ) : ZMod (2 * n + 1)), (n : ZMod (2 * n + 1))} :
        Set (ZMod (2 * n + 1))) := by rfl

/-- Adjacency characterization for `circulantHalfStep`. -/
@[simp, grind =]
theorem circulantHalfStep_adj (n : ℕ) (u v : ZMod (2 * n + 1)) :
    (circulantHalfStep n).Adj u v ↔
      u ≠ v ∧ (u - v = ((n - 1 : ℕ) : ZMod (2 * n + 1)) ∨ u - v = n ∨
        v - u = ((n - 1 : ℕ) : ZMod (2 * n + 1)) ∨ v - u = n) := by
  simp only [circulantHalfStep_def, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    or_assoc]

/-- Decidable adjacency on `circulantHalfStep n`. -/
instance instDecidableRelCirculantHalfStepAdj (n : ℕ) : DecidableRel (circulantHalfStep n).Adj :=
  fun u v ↦ decidable_of_iff' _ (circulantHalfStep_adj n u v)

/-- Symmetric jump-set characterization of `circulantHalfStep n` via `±{n - 1, n}`. -/
theorem circulantHalfStep_eq_symm (n : ℕ) :
    circulantHalfStep n =
      circulantGraph
        ({((n - 1 : ℕ) : ZMod (2 * n + 1)), (n : ZMod (2 * n + 1)),
          -((n - 1 : ℕ) : ZMod (2 * n + 1)), -(n : ZMod (2 * n + 1))} :
          Set (ZMod (2 * n + 1))) := by
  rw [circulantHalfStep_def, circulantGraph_eq_symm]
  congr 1; ext x
  simp only [Set.mem_union, Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff,
    neg_eq_iff_eq_neg]
  tauto

/-- For `1 ≤ n`, `circulantGraph ({1} : Set (ZMod (2 * n + 1)))` is isomorphic to
`cycleGraph (2 * n + 1)`. -/
theorem nonempty_circulantOne_iso_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (circulantGraph ({(1 : ZMod (2 * n + 1))} : Set (ZMod (2 * n + 1))) ≃g
      cycleGraph (2 * n + 1)) :=
  ⟨(cycleGraphIsoCirculantOne (m := 2 * n + 1) (by omega)).symm⟩

/-- For `1 ≤ n`, `circulantGraph ({(n : ZMod (2 * n + 1))} : Set (ZMod (2 * n + 1)))` is
isomorphic to `cycleGraph (2 * n + 1)`. -/
theorem nonempty_circulantStep_iso_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (circulantGraph ({(n : ZMod (2 * n + 1))} : Set (ZMod (2 * n + 1))) ≃g
      cycleGraph (2 * n + 1)) := by
  have hcop : Nat.Coprime n (2 * n + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd n (2 * n + 1) ∣ n := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd n (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd1 2)).mp hd2)
  let iso1 := circulantSingletonIsoOfIsUnit ((ZMod.isUnit_iff_coprime n (2 * n + 1)).mpr hcop)
  exact ⟨iso1.symm.trans (cycleGraphIsoCirculantOne (m := 2 * n + 1) (by omega)).symm⟩

private lemma mul_classicalAdjMatrix_circulantHalfStep {n : ℕ} (hn : 2 ≤ n) :
    classicalAdjMatrix ℕ (circulantGraph ({(1 : ZMod (2 * n + 1))} : Set (ZMod (2 * n + 1)))) *
      classicalAdjMatrix ℕ
        (circulantGraph ({(n : ZMod (2 * n + 1))} : Set (ZMod (2 * n + 1)))) =
      classicalAdjMatrix ℕ (circulantHalfStep n) := by
  let G := circulantGraph ({(1 : ZMod (2 * n + 1))} : Set (ZMod (2 * n + 1)))
  let H := circulantGraph ({(n : ZMod (2 * n + 1))} : Set (ZMod (2 * n + 1)))
  have h1ne0 : (1 : ZMod (2 * n + 1)) ≠ 0 := fun h ↦ by
    have := ZMod.one_eq_zero_iff.mp h; omega
  have h2ne0 : (2 : ZMod (2 * n + 1)) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
  have hG_adj : ∀ u k : ZMod (2 * n + 1), G.Adj u k ↔ k = u - 1 ∨ k = u + 1 := fun u k ↦ by
    simp only [G, circulantGraph_adj, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
    · rcases h with h | h
      · left; linear_combination -h
      · right; linear_combination h
    · rintro (rfl | rfl)
      · exact ⟨fun h ↦ h1ne0 (by rw [show (1 : ZMod (2 * n + 1)) = u - (u - 1) by ring, ← h,
          sub_self]), .inl (by ring)⟩
      · exact ⟨fun h ↦ h1ne0 (by rw [show (1 : ZMod (2 * n + 1)) = (u + 1) - u by ring, ← h,
          sub_self]), .inr (by ring)⟩
  have hneg_n : -(n : ZMod (2 * n + 1)) = ((n + 1 : ℕ) : ZMod (2 * n + 1)) :=
    neg_eq_iff_add_eq_zero.mpr (by
      rw [show (n : ZMod (2 * n + 1)) + ((n + 1 : ℕ) : ZMod (2 * n + 1)) =
        ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) from by push_cast; ring, ZMod.natCast_self])
  have hneg_nm1 : -((n - 1 : ℕ) : ZMod (2 * n + 1)) = ((n + 2 : ℕ) : ZMod (2 * n + 1)) :=
    neg_eq_iff_add_eq_zero.mpr (by
      have hnat : (n - 1) + (n + 2) = 2 * n + 1 := by omega
      rw [show ((n - 1 : ℕ) : ZMod (2 * n + 1)) + ((n + 2 : ℕ) : ZMod (2 * n + 1)) =
        (((n - 1 + (n + 2) : ℕ) : ZMod (2 * n + 1))) from by push_cast; rfl, hnat,
        ZMod.natCast_self])
  have hn_cast : ((n - 1 : ℕ) : ZMod (2 * n + 1)) + 1 = (n : ZMod (2 * n + 1)) := by
    rw [show ((n - 1 : ℕ) : ZMod (2 * n + 1)) + 1 = (((n - 1 + 1 : ℕ) : ZMod (2 * n + 1))) from
      by push_cast; rfl, Nat.sub_add_cancel (by omega)]
  have hn1_cast : ((n + 1 : ℕ) : ZMod (2 * n + 1)) = (n : ZMod (2 * n + 1)) + 1 := by
    push_cast; rfl
  have hn_ne0 : (n : ZMod (2 * n + 1)) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hn1_ne0 : ((n + 1 : ℕ) : ZMod (2 * n + 1)) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hnm1_ne0 : ((n - 1 : ℕ) : ZMod (2 * n + 1)) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hH_char : ∀ a v : ZMod (2 * n + 1), H.Adj a v ↔
      a - v = (n : ZMod (2 * n + 1)) ∨ a - v = ((n + 1 : ℕ) : ZMod (2 * n + 1)) := fun a v ↦ by
    simp only [H, circulantGraph_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, h | h⟩
      · exact .inl h
      · exact .inr (by rw [← hneg_n, ← h]; ring)
    · rintro (h | h)
      · exact ⟨fun heq ↦ hn_ne0 (by rw [← h, heq, sub_self]), .inl h⟩
      · exact ⟨fun heq ↦ hn1_ne0 (by rw [← h, heq, sub_self]),
          .inr (by rw [← neg_sub, h, ← hneg_n, neg_neg])⟩
  have hHm : ∀ u v : ZMod (2 * n + 1), H.Adj (u - 1) v ↔
      u - v = ((n + 1 : ℕ) : ZMod (2 * n + 1)) ∨ u - v = ((n + 2 : ℕ) : ZMod (2 * n + 1)) := by
    intro u v; rw [hH_char]
    have h1 : (u - 1) - v = (n : ZMod (2 * n + 1)) ↔
        u - v = ((n + 1 : ℕ) : ZMod (2 * n + 1)) := by
      rw [hn1_cast]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    have h2 : (u - 1) - v = ((n + 1 : ℕ) : ZMod (2 * n + 1)) ↔
        u - v = ((n + 2 : ℕ) : ZMod (2 * n + 1)) := by
      have hcast : ((n + 2 : ℕ) : ZMod (2 * n + 1)) =
          ((n + 1 : ℕ) : ZMod (2 * n + 1)) + 1 := by push_cast; ring
      rw [hcast]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    rw [h1, h2]
  have hHp : ∀ u v : ZMod (2 * n + 1), H.Adj (u + 1) v ↔
      u - v = ((n - 1 : ℕ) : ZMod (2 * n + 1)) ∨ u - v = (n : ZMod (2 * n + 1)) := by
    intro u v; rw [hH_char]
    have h1 : (u + 1) - v = (n : ZMod (2 * n + 1)) ↔
        u - v = ((n - 1 : ℕ) : ZMod (2 * n + 1)) := by
      rw [← hn_cast]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    have h2 : (u + 1) - v = ((n + 1 : ℕ) : ZMod (2 * n + 1)) ↔
        u - v = (n : ZMod (2 * n + 1)) := by
      rw [hn1_cast]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    rw [h1, h2]
  have hdisj : ∀ d : ZMod (2 * n + 1),
      ¬ ((d = ((n + 1 : ℕ) : ZMod (2 * n + 1)) ∨ d = ((n + 2 : ℕ) : ZMod (2 * n + 1))) ∧
         (d = ((n - 1 : ℕ) : ZMod (2 * n + 1)) ∨ d = (n : ZMod (2 * n + 1)))) := by
    intro d ⟨hl, hr⟩
    have hv : ∀ a b : ℕ, a < 2 * n + 1 → b < 2 * n + 1 →
        (a : ZMod (2 * n + 1)) = (b : ZMod (2 * n + 1)) → a = b := fun a b ha hb heq ↦ by
      have h := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h
    rcases hl with rfl | rfl <;> rcases hr with hr | hr
    · have := hv (n + 1) (n - 1) (by omega) (by omega) hr; omega
    · have := hv (n + 1) n (by omega) (by omega) hr; omega
    · have := hv (n + 2) (n - 1) (by omega) (by omega) hr; omega
    · have := hv (n + 2) n (by omega) (by omega) hr; omega
  have hcirc_iff : ∀ u v : ZMod (2 * n + 1),
      (circulantHalfStep n).Adj u v ↔ H.Adj (u - 1) v ∨ H.Adj (u + 1) v := fun u v ↦ by
    rw [circulantHalfStep_adj, hHm, hHp]
    have hvu_nm1 : v - u = ((n - 1 : ℕ) : ZMod (2 * n + 1)) ↔
        u - v = ((n + 2 : ℕ) : ZMod (2 * n + 1)) := by
      rw [← hneg_nm1]; exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    have hvu_n : v - u = (n : ZMod (2 * n + 1)) ↔
        u - v = ((n + 1 : ℕ) : ZMod (2 * n + 1)) := by
      rw [← hneg_n]; exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    rw [hvu_nm1, hvu_n]
    constructor
    · rintro ⟨_, h | h | h | h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
    · rintro ((h | h) | (h | h))
      · exact ⟨fun heq ↦ hn1_ne0 (by rw [← h, heq, sub_self]), .inr (.inr (.inr h))⟩
      · refine ⟨fun heq ↦ ?_, .inr (.inr (.inl h))⟩
        have hv := congrArg ZMod.val (show ((n + 2 : ℕ) : ZMod (2 * n + 1)) = 0 from by
          rw [← h, heq, sub_self])
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      · exact ⟨fun heq ↦ hnm1_ne0 (by rw [← h, heq, sub_self]), .inl h⟩
      · exact ⟨fun heq ↦ hn_ne0 (by rw [← h, heq, sub_self]), .inr (.inl h)⟩
  ext u v
  rw [Matrix.mul_apply]
  have hum_ne : u - 1 ≠ u + 1 := fun h ↦ h2ne0 (by linear_combination -h)
  have hsum : ∑ k : ZMod (2 * n + 1), classicalAdjMatrix ℕ G u k * classicalAdjMatrix ℕ H k v =
      classicalAdjMatrix ℕ H (u - 1) v + classicalAdjMatrix ℕ H (u + 1) v := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u - 1, u + 1} : Finset (ZMod (2 * n + 1))))]
    · rw [Finset.sum_pair hum_ne,
        classicalAdjMatrix_apply_of_adj ℕ ((hG_adj u (u - 1)).mpr (.inl rfl)),
        classicalAdjMatrix_apply_of_adj ℕ ((hG_adj u (u + 1)).mpr (.inr rfl)), one_mul, one_mul]
    · intro k _ hk_not
      rw [classicalAdjMatrix_apply_of_not_adj ℕ (by rw [hG_adj]; simpa using hk_not), zero_mul]
  rw [hsum]
  by_cases hm : H.Adj (u - 1) v <;> by_cases hp : H.Adj (u + 1) v
  · exfalso; exact hdisj (u - v) ⟨(hHm u v).mp hm, (hHp u v).mp hp⟩
  · rw [classicalAdjMatrix_apply_of_adj ℕ hm, classicalAdjMatrix_apply_of_not_adj ℕ hp,
      classicalAdjMatrix_apply_of_adj ℕ ((hcirc_iff u v).mpr (.inl hm))]
    rfl
  · rw [classicalAdjMatrix_apply_of_not_adj ℕ hm, classicalAdjMatrix_apply_of_adj ℕ hp,
      classicalAdjMatrix_apply_of_adj ℕ ((hcirc_iff u v).mpr (.inr hp))]
    rfl
  · rw [classicalAdjMatrix_apply_of_not_adj ℕ hm, classicalAdjMatrix_apply_of_not_adj ℕ hp,
      classicalAdjMatrix_apply_of_not_adj ℕ (by rw [hcirc_iff]; tauto)]
    rfl

/-- **Circulant half-step factorizability** (Proposition 3.26): for every `2 ≤ n`,
`circulantHalfStep n` is MPF, factoring into the two `cycleGraph (2 * n + 1)` copies
`circulantGraph {1}` and `circulantGraph {n}`. -/
theorem isMPF_circulantHalfStep {n : ℕ} (hn : 2 ≤ n) : IsMPF (circulantHalfStep n) :=
  (isMPF_iff_exists_mul_classicalAdjMatrix _).mpr
    ⟨_, _, mul_classicalAdjMatrix_circulantHalfStep hn⟩

/-- Boundary check at `n = 1`: `circulantHalfStep 1` (`K_3` on `ZMod 3`) has `3` edges and is not
MPF. -/
theorem not_isMPF_circulantHalfStep_one : ¬ IsMPF (circulantHalfStep 1) := by
  intro hMPF
  obtain ⟨m, hm⟩ := hMPF.even_card_edgeFinset
  have h3 : (circulantHalfStep 1).edgeFinset.card = 3 := by decide
  omega

/-- Explicit `n = 3` (`ZMod 7`) matrix product example (Example 3.27, lines 1364–1396):
`A(C_7) * A(Ci_7(3)) = A(Ci_7(2, 3))`. -/
theorem circulant_zmod_seven_mul :
    classicalAdjMatrix ℕ (circulantGraph ({1} : Set (ZMod 7))) *
      classicalAdjMatrix ℕ (circulantGraph ({3} : Set (ZMod 7))) =
      classicalAdjMatrix ℕ (circulantHalfStep 3) :=
  mul_classicalAdjMatrix_circulantHalfStep (n := 3) (by omega)

/-- Explicit `n = 3` jump-set identity: `circulantHalfStep 3 = circulantGraph {2, 3, 4, 5}` on
`ZMod 7`. -/
theorem circulantHalfStep_three_eq :
    circulantHalfStep 3 = circulantGraph ({2, 3, 4, 5} : Set (ZMod 7)) := by
  ext u v
  rw [circulantHalfStep_adj, circulantGraph_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert u v
  decide

end CirculantHalfStep

end Papers.arxiv_2312_08615
