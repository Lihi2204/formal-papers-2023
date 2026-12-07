module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Distribution of
   signless Laplacian eigenvalues and graph invariants", arXiv:2312.04797,
   https://arxiv.org/abs/2312.04797, DOI: https://doi.org/10.1016/j.laa.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.StarCover
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SpectralGraph.SignlessSpectra
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminary Matching Bounds and the Theta Graph `Θ(2, 3, 3)`

This module formalizes the preliminary signless Laplacian matching bounds of Section 3.1 of
`arXiv:2312.04797` under standard Lean axioms, together with the spectrum, matching number, and
proof-step erratum counterexample `Θ(2, 3, 3)` needed for Theorem `\label{delta2}`.

## Main declarations

* `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_cycleGraph_le_maxMatchingSize_sub_one`:
  for `3 ≤ n` and `n ≠ 5`, `m_{C_n}([0, 1)) ≤ ν(C_n) - 1`.
* `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_completeBipartiteGraph_fin_two_eq` and
  `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_pathGraph_six_eq`: exact equalities
  `m_{K_{2, n - 2}}([0, 1)) = ν(K_{2, n - 2}) - 1` (`4 ≤ n`) and `m_{P_6}([0, 1)) = ν(P_6) - 1`.
* `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_le_maxMatchingSize`: for graphs without
  isolated vertices, `m_G([0, 1)) ≤ ν(G)`.
* `Papers.arxiv_2312_04797.thetaTwoThreeThreeGraph`,
  `Papers.arxiv_2312_04797.erratum_thetaTwoThreeThreeGraph_isolated_after_cycle_swap`,
  `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_thetaTwoThreeThreeGraph`, and
  `Papers.arxiv_2312_04797.maxMatchingSize_thetaTwoThreeThreeGraph`: counterexample `Θ(2, 3, 3)`
  to the literal cycle-replacement claim in `arXiv:2312.04797v2` line 424 together with its exact
  `[0, 1)` signless Laplacian multiplicity (`2`) and matching number (`3`).

## Source correspondence & errata

* `main.tex` lines 347–405 and 424 (`\label{bcn}`, and the `Θ(2, 3, 3)` case of `\label{delta2}`).
* **Erratum (`arXiv:2312.04797v2` line 424, proof of `\label{delta2}`)**: when `|V(C)| = 5` and
  `H - v` has a unique isolated vertex `v'`, taking `C' = v v' v_1' P v_1 v` along the longer
  `C`-path `P` need not leave `G - V(C')` free of isolated vertices; on `Θ(2, 3, 3)`
  (`thetaTwoThreeThreeGraph`) with `C = 0-1-2-3-4-0`, `v = 5`, `v' = 6`, `v_1 = 0`, `v_1' = 2`,
  `C'` has length `6` while `G - V(C') = {1}` is an isolated vertex.
-/

public section

namespace Papers.arxiv_2312_04797

open SimpleGraph Matrix
open scoped Matrix Polynomial Finset

/-! ### 1. Preliminary Matching Bounds for Cycles, `K_{2, n-2}`, `P_6`, and Non-Isolated Graphs -/

/-- For `3 ≤ n` with `n ≠ 5`, `m_{C_n}([0, 1)) ≤ ν(C_n) - 1`. -/
theorem signlessLapEigenvalueCount_cycleGraph_le_maxMatchingSize_sub_one
    {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 5) :
    (SimpleGraph.cycleGraph n).signlessLapEigenvalueCount (Set.Ico 0 1) ≤
      (SimpleGraph.cycleGraph n).maxMatchingSize - 1 := by
  have h :=
    SimpleGraph.signlessLapEigenvalueCount_cycleGraph_Ico_zero_one_add_one_le_maxMatchingSize
      hn hne
  omega

/-- For `4 ≤ n`, `K_{2, n - 2}` satisfies `m([0, 1)) = ν(K_{2, n - 2}) - 1`. -/
theorem signlessLapEigenvalueCount_completeBipartiteGraph_fin_two_eq {n : ℕ} (hn : 4 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin (n - 2))).signlessLapEigenvalueCount (Set.Ico 0 1) =
      (completeBipartiteGraph (Fin 2) (Fin (n - 2))).maxMatchingSize - 1 := by
  have h1 :
      (completeBipartiteGraph (Fin 2) (Fin (n - 2))).signlessLapEigenvalueCount
          (Set.Ico 0 1) = 1 :=
    SimpleGraph.signlessLapEigenvalueCount_completeBipartiteGraph_fin_two_Ico_zero_one (by omega)
  have h2 :
      (completeBipartiteGraph (Fin 2) (Fin (n - 2))).maxMatchingSize = 2 := by
    rw [SimpleGraph.maxMatchingSize_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin]
    omega
  omega

/-- The path graph `P_6` satisfies `m_{P_6}([0, 1)) = ν(P_6) - 1`. -/
theorem signlessLapEigenvalueCount_pathGraph_six_eq :
    (SimpleGraph.pathGraph 6).signlessLapEigenvalueCount (Set.Ico 0 1) =
      (SimpleGraph.pathGraph 6).maxMatchingSize - 1 := by
  have h1 : (SimpleGraph.pathGraph 6).signlessLapEigenvalueCount (Set.Ico 0 1) = 2 :=
    SimpleGraph.signlessLapEigenvalueCount_pathGraph_six_Ico_zero_one
  have h2 : (SimpleGraph.pathGraph 6).maxMatchingSize = 3 := by
    rw [SimpleGraph.maxMatchingSize_pathGraph]
  omega

/-- For every finite simple graph `G` without isolated vertices, `m_G([0, 1)) ≤ ν(G)`. -/
theorem signlessLapEigenvalueCount_le_maxMatchingSize {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.signlessLapEigenvalueCount (Set.Ico 0 1) ≤ G.maxMatchingSize :=
  hG.signlessLapEigenvalueCount_Ico_zero_one_le_maxMatchingSize

/-! ### 2. The Graph `Θ(2, 3, 3)`, Proof-Step Erratum Counterexample, and Spectrum -/

/-- The 7-vertex theta graph `Θ(2, 3, 3)` on `Fin 7`, formed by the 5-cycle `0-1-2-3-4-0` together
with the path `0-5-6-2`. -/
def thetaTwoThreeThreeGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 3) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 5) ∨
      (u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 2)) ∨
    ((v.val = 0 ∧ u.val = 1) ∨ (v.val = 1 ∧ u.val = 2) ∨ (v.val = 2 ∧ u.val = 3) ∨
      (v.val = 3 ∧ u.val = 4) ∨ (v.val = 4 ∧ u.val = 0) ∨ (v.val = 0 ∧ u.val = 5) ∨
      (v.val = 5 ∧ u.val = 6) ∨ (v.val = 6 ∧ u.val = 2))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h <;> rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩

/-- Definitional characterization of `thetaTwoThreeThreeGraph.Adj`. -/
theorem thetaTwoThreeThreeGraph_def :
    thetaTwoThreeThreeGraph.Adj = fun u v ↦
      ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 3) ∨
        (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 5) ∨
        (u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 2)) ∨
      ((v.val = 0 ∧ u.val = 1) ∨ (v.val = 1 ∧ u.val = 2) ∨ (v.val = 2 ∧ u.val = 3) ∨
        (v.val = 3 ∧ u.val = 4) ∨ (v.val = 4 ∧ u.val = 0) ∨ (v.val = 0 ∧ u.val = 5) ∨
        (v.val = 5 ∧ u.val = 6) ∨ (v.val = 6 ∧ u.val = 2)) := by rfl

@[simp]
theorem thetaTwoThreeThreeGraph_adj (u v : Fin 7) :
    thetaTwoThreeThreeGraph.Adj u v ↔
      ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 3) ∨
        (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = 5) ∨
        (u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 2)) ∨
      ((v.val = 0 ∧ u.val = 1) ∨ (v.val = 1 ∧ u.val = 2) ∨ (v.val = 2 ∧ u.val = 3) ∨
        (v.val = 3 ∧ u.val = 4) ∨ (v.val = 4 ∧ u.val = 0) ∨ (v.val = 0 ∧ u.val = 5) ∨
        (v.val = 5 ∧ u.val = 6) ∨ (v.val = 6 ∧ u.val = 2)) := by rfl

/-- Decidability of adjacency in `thetaTwoThreeThreeGraph`. -/
instance instDecidableRelThetaTwoThreeThreeGraphAdj :
    DecidableRel thetaTwoThreeThreeGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (thetaTwoThreeThreeGraph_adj u v).symm

private def thetaQInt : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, 1, 0, 0, 1, 1, 0;
     1, 2, 1, 0, 0, 0, 0;
     0, 1, 3, 1, 0, 0, 1;
     0, 0, 1, 2, 1, 0, 0;
     1, 0, 0, 1, 2, 0, 0;
     1, 0, 0, 0, 0, 2, 1;
     0, 0, 1, 0, 0, 1, 2]

private def thetaPInt : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0,  0,  1,  0, 0, 1, 0;
     0,  0,  0,  0, 1, 0, 0;
     0,  0, -1,  0, 0, 1, 0;
     0,  1,  0, -1, 0, 0, 1;
     1,  0,  0,  1, 0, 0, 1;
    -1,  0,  0,  1, 0, 0, 1;
     0, -1,  0, -1, 0, 0, 1]

private def thetaPadjInt : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 0,  0,  0,  2, -2,  0;
     0, 0,  0,  2,  0,  0, -2;
     2, 0, -2,  0,  0,  0,  0;
     0, 0,  0, -1,  1,  1, -1;
     0, 4,  0,  0,  0,  0,  0;
     2, 0,  2,  0,  0,  0,  0;
     0, 0,  0,  1,  1,  1,  1]

private def thetaB1Int : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]
private def thetaB2Int : Matrix (Fin 2) (Fin 2) ℤ := !![3, 2; 1, 1]
private def thetaB3Int : Matrix (Fin 3) (Fin 3) ℤ := !![2, 2, 0; 1, 3, 2; 0, 1, 3]
private def thetaB1 : Matrix (Fin 2) (Fin 2) ℝ := thetaB1Int.map (Int.castRingHom ℝ)
private def thetaB2 : Matrix (Fin 2) (Fin 2) ℝ := thetaB2Int.map (Int.castRingHom ℝ)
private def thetaB3 : Matrix (Fin 3) (Fin 3) ℝ := thetaB3Int.map (Int.castRingHom ℝ)

private def thetaBInt : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 1, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0; 0, 0, 3, 2, 0, 0, 0; 0, 0, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 2, 2, 0; 0, 0, 0, 0, 1, 3, 2; 0, 0, 0, 0, 0, 1, 3]

private lemma theta_mul_P_eq : thetaQInt * thetaPInt = thetaPInt * thetaBInt := by decide
private lemma theta_P_mul_Padj : thetaPInt * thetaPadjInt = (4 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide
private lemma theta_Padj_mul_P : thetaPadjInt * thetaPInt = (4 : ℤ) • (1 : Matrix _ _ ℤ) := by
  decide

private def thetaSumEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 3) ≃ Fin 7 :=
  (Equiv.sumAssoc (Fin 2) (Fin 2) (Fin 3)).symm.trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 3))).trans finSumFinEquiv)

private lemma charpoly_thetaTwoThreeThreeGraph :
    (thetaTwoThreeThreeGraph.signlessLapMatrix ℝ).charpoly =
      thetaB1.charpoly * (thetaB2.charpoly * thetaB3.charpoly) := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let Qℝ := thetaQInt.map f; let Pℝ := thetaPInt.map f
  let Padjℝ := thetaPadjInt.map f; let Bℝ := thetaBInt.map f
  let Pinv : Matrix (Fin 7) (Fin 7) ℝ := ((1 / 4 : ℝ)) • Padjℝ
  have hdegθ : ∀ i : Fin 7, (thetaTwoThreeThreeGraph.degree i : ℤ) = thetaQInt i i :=
    fun i ↦ by fin_cases i <;> decide
  have hadjθ : ∀ i j : Fin 7,
      (if thetaTwoThreeThreeGraph.Adj i j then (1 : ℤ) else 0) =
        (if i = j then 0 else thetaQInt i j) := by decide
  have hQ : thetaTwoThreeThreeGraph.signlessLapMatrix ℝ = Qℝ := by
    ext i j; by_cases h : i = j
    · subst h; rw [signlessLapMatrix_apply_eq]; simpa [Qℝ, f] using congrArg f (hdegθ i)
    · have h1 := hadjθ i j; simp only [h, ↓reduceIte] at h1
      rw [signlessLapMatrix_apply_ne _ _ h]
      have h2 := congrArg f h1; split_ifs at h2 ⊢ <;> simpa [Qℝ, f] using h2
  have hmul : Qℝ * Pℝ = Pℝ * Bℝ := by
    simpa only [Qℝ, Pℝ, Bℝ, Matrix.map_mul] using congrArg (Matrix.map · f) theta_mul_P_eq
  have hmap4 : ∀ (M₁ M₂ : Matrix (Fin 7) (Fin 7) ℤ),
      M₁ * M₂ = (4 : ℤ) • 1 → M₁.map f * M₂.map f = (4 : ℝ) • 1 := fun M₁ M₂ hM ↦ by
    rw [show M₁.map f * M₂.map f = (M₁ * M₂).map f from Matrix.map_mul.symm, hM]
    ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, f]
    by_cases h : i = j <;> simp [h]
  have hPPinv : Pℝ * Pinv = 1 := by
    rw [show Pinv = (1 / 4 : ℝ) • Padjℝ from rfl, Matrix.mul_smul,
      hmap4 _ _ theta_P_mul_Padj, smul_smul]; norm_num
  have hPinvP : Pinv * Pℝ = 1 := by
    rw [show Pinv = (1 / 4 : ℝ) • Padjℝ from rfl, Matrix.smul_mul,
      hmap4 _ _ theta_Padj_mul_P, smul_smul]; norm_num
  have hcharB : Qℝ.charpoly = Bℝ.charpoly := by
    rw [show Qℝ = (Pℝ * Bℝ) * Pinv by rw [← hmul, Matrix.mul_assoc, hPPinv, Matrix.mul_one],
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
  let Bblocks := Matrix.fromBlocks thetaB1 0 0 (Matrix.fromBlocks thetaB2 0 0 thetaB3)
  let BblocksInt := Matrix.fromBlocks thetaB1Int 0 0 (Matrix.fromBlocks thetaB2Int 0 0 thetaB3Int)
  have hB_reindex : Matrix.reindex thetaSumEquiv thetaSumEquiv Bblocks = Bℝ := by
    ext i j
    have h1 : ∀ a b, BblocksInt a b = thetaBInt (thetaSumEquiv a) (thetaSumEquiv b) :=
      fun a b ↦ by rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
        fin_cases a <;> fin_cases b <;> rfl
    have h2 : Bblocks = BblocksInt.map f := by
      ext a b; rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
        simp [Bblocks, BblocksInt, thetaB1, thetaB2, thetaB3, f]
    simpa [Matrix.reindex_apply, h2, Bℝ, f] using
      congrArg f (h1 (thetaSumEquiv.symm i) (thetaSumEquiv.symm j))
  rw [hQ, hcharB, ← hB_reindex, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma exists_root_Ioo_neg_pos {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) : ∃ r ∈ Set.Ioo a b, p.IsRoot r :=
  let ⟨r, hr, hev⟩ := intermediate_value_Ioo hab.le p.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (p.eval a) (p.eval b) from ⟨ha, hb⟩)
  ⟨r, hr, hev⟩

private lemma exists_root_Ioo_pos_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) : ∃ r ∈ Set.Ioo a b, p.IsRoot r :=
  let ⟨r, hr, hev⟩ := intermediate_value_Ioo' hab.le p.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (p.eval b) (p.eval a) from ⟨hb, ha⟩)
  ⟨r, hr, hev⟩

private lemma roots_of_chain {p : ℝ[X]} {L : List ℝ} (hp : p ≠ 0)
    (hdeg : p.natDegree = L.length) (hchain : List.IsChain (· > ·) L)
    (hroot : ∀ r ∈ L, p.IsRoot r) : p.roots = Multiset.ofList L := by
  have hnodup : L.Nodup := (List.isChain_iff_pairwise.mp hchain).imp ne_of_gt
  have hle : Multiset.ofList L ≤ p.roots := by
    clear hdeg hchain
    induction L with
    | nil => exact Multiset.zero_le _
    | cons a tl ih =>
      rw [List.nodup_cons] at hnodup
      obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp
        (ih (fun r hr ↦ hroot r (List.mem_cons_of_mem a hr)) hnodup.2)
      have ha_mem : a ∈ p.roots := (Polynomial.mem_roots hp).mpr (hroot a List.mem_cons_self)
      rw [hu, Multiset.mem_add] at ha_mem
      obtain ⟨u', rfl⟩ := Multiset.exists_cons_of_mem
        (ha_mem.resolve_left fun h1 ↦ hnodup.1 (Multiset.mem_coe.mp h1))
      exact Multiset.le_iff_exists_add.mpr
        ⟨u', by rw [hu, Multiset.add_cons, ← Multiset.cons_coe, ← Multiset.cons_add]⟩
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
  have hcard := p.card_roots'
  rw [hu, Multiset.card_add, Multiset.coe_card, hdeg] at hcard
  have hu0 : u.card = 0 := by omega
  rw [hu, Multiset.card_eq_zero.mp hu0, add_zero]

/-- `thetaTwoThreeThreeGraph` has exactly `2` signless Laplacian eigenvalues in `[0, 1)`. -/
theorem signlessLapEigenvalueCount_thetaTwoThreeThreeGraph :
    thetaTwoThreeThreeGraph.signlessLapEigenvalueCount (Set.Ico 0 1) = 2 := by
  classical
  have hB1 :
      thetaB1.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, thetaB1, thetaB1Int, map_ofNat]; ring
  have hB2 : thetaB2.charpoly =
      Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, thetaB2, thetaB2Int, map_ofNat]; ring
  have hB3 : thetaB3.charpoly =
      Polynomial.X ^ 3 - Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 17 * Polynomial.X -
        Polynomial.C 8 := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, thetaB3, thetaB3Int, map_ofNat]; ring
  have hB1_ne := (Matrix.charpoly_monic thetaB1).ne_zero
  have hB2_ne := (Matrix.charpoly_monic thetaB2).ne_zero
  have hB3_ne := (Matrix.charpoly_monic thetaB3).ne_zero
  obtain ⟨b₁, hb₁, hb₁_root⟩ := exists_root_Ioo_pos_neg (p := thetaB2.charpoly)
    (a := 0) (b := 1) (by norm_num) (by simp [hB2]) (by simp [hB2]; norm_num)
  obtain ⟨b₀, hb₀, hb₀_root⟩ := exists_root_Ioo_neg_pos (p := thetaB2.charpoly)
    (a := 1) (b := 4) (by norm_num) (by simp [hB2]; norm_num) (by simp [hB2]; norm_num)
  obtain ⟨c₂, hc₂, hc₂_root⟩ := exists_root_Ioo_neg_pos (p := thetaB3.charpoly)
    (a := 0) (b := 1) (by norm_num) (by simp [hB3]) (by simp [hB3]; norm_num)
  obtain ⟨c₁, hc₁, hc₁_root⟩ := exists_root_Ioo_pos_neg (p := thetaB3.charpoly)
    (a := 1) (b := 3) (by norm_num) (by simp [hB3]; norm_num) (by simp [hB3]; norm_num)
  obtain ⟨c₀, hc₀, hc₀_root⟩ := exists_root_Ioo_neg_pos (p := thetaB3.charpoly)
    (a := 3) (b := 6) (by norm_num) (by simp [hB3]; norm_num) (by simp [hB3]; norm_num)
  have hroots1 : thetaB1.charpoly.roots = ↑[(3 : ℝ), 1] := by
    rw [hB1, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
      (Polynomial.X_sub_C_ne_zero 3)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, add_zero]; abel
  have hroots2 : thetaB2.charpoly.roots = ↑[b₀, b₁] :=
    roots_of_chain hB2_ne (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; rfl)
      (by simp only [gt_iff_lt, List.isChain_cons_cons, List.isChain_singleton, and_true]
          linarith [hb₀.1, hb₁.2])
      fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> assumption
  have hroots3 : thetaB3.charpoly.roots = ↑[c₀, c₁, c₂] :=
    roots_of_chain hB3_ne (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; rfl)
      (by simp only [gt_iff_lt, List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨by linarith [hc₀.1, hc₁.2], by linarith [hc₁.1, hc₂.2]⟩)
      fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> assumption
  rw [SimpleGraph.signlessLapEigenvalueCount_eq_countP, charpoly_thetaTwoThreeThreeGraph,
    Polynomial.roots_mul (mul_ne_zero hB1_ne (mul_ne_zero hB2_ne hB3_ne)),
    Polynomial.roots_mul (mul_ne_zero hB2_ne hB3_ne), hroots1, hroots2, hroots3,
    Multiset.countP_add, Multiset.countP_add]
  simp only [← Multiset.cons_coe, Multiset.coe_nil,
    Multiset.countP_cons_of_neg _ (show (3 : ℝ) ∉ Set.Ico (0 : ℝ) 1 by norm_num),
    Multiset.countP_cons_of_neg _ (show (1 : ℝ) ∉ Set.Ico (0 : ℝ) 1 by norm_num),
    Multiset.countP_cons_of_neg _
      (show b₀ ∉ Set.Ico (0 : ℝ) 1 from fun h ↦ by linarith [hb₀.1, h.2]),
    Multiset.countP_cons_of_pos _ (show b₁ ∈ Set.Ico (0 : ℝ) 1 from ⟨hb₁.1.le, hb₁.2⟩),
    Multiset.countP_cons_of_neg _
      (show c₀ ∉ Set.Ico (0 : ℝ) 1 from fun h ↦ by linarith [hc₀.1, h.2]),
    Multiset.countP_cons_of_neg _
      (show c₁ ∉ Set.Ico (0 : ℝ) 1 from fun h ↦ by linarith [hc₁.1, h.2]),
    Multiset.countP_cons_of_pos _ (show c₂ ∈ Set.Ico (0 : ℝ) 1 from ⟨hc₂.1.le, hc₂.2⟩),
    Multiset.countP_zero]

/-- The matching number of `thetaTwoThreeThreeGraph` equals `3`. -/
theorem maxMatchingSize_thetaTwoThreeThreeGraph :
    thetaTwoThreeThreeGraph.maxMatchingSize = 3 := by
  have hup : thetaTwoThreeThreeGraph.maxMatchingSize ≤ 3 := by
    have h2 := SimpleGraph.two_mul_maxMatchingSize_le_card thetaTwoThreeThreeGraph
    rw [Fintype.card_fin] at h2; omega
  let M : Finset (Sym2 (Fin 7)) := {s(0, 1), s(2, 3), s(5, 6)}
  have hM : thetaTwoThreeThreeGraph.IsMatchingSet (M : Set (Sym2 (Fin 7))) := by
    rw [SimpleGraph.isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> exact thetaTwoThreeThreeGraph.mem_edgeSet.mpr (by decide)
    · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> first
        | exact (hne rfl).elim
        | exact Set.disjoint_left.mpr fun v hv1 hv2 ↦ by fin_cases v <;> simp at hv1 hv2
  have hlow : 3 ≤ thetaTwoThreeThreeGraph.maxMatchingSize :=
    (show M.card = 3 by decide) ▸ hM.card_le_maxMatchingSize
  omega

/-- Erratum counterexample for `arXiv:2312.04797v2` line 424 (proof of Theorem `\label{delta2}`):
on `Θ(2, 3, 3)` (`thetaTwoThreeThreeGraph`), which is connected with `minDegree = 2` and not
isomorphic to `C_5`, choosing the `5`-cycle `C = 0-1-2-3-4-0` leaves `H = {5, 6}` with no
isolated vertices; taking `v = 5` (`N_C(v) = {0}`), `v' = 6` (`N_C(v') = {2}`), and the longer
`C`-path `2-3-4-0` yields the `6`-cycle `C' = 5-6-2-3-4-0-5` (`|V(C')| ≠ 5`) whose complement
`{1}` has an isolated vertex, refuting the literal claim that `G - V(C')` has no isolated
vertices. Nevertheless, `m_{Θ(2,3,3)}([0, 1)) = 2 ≤ 3 - 1 = ν(Θ(2,3,3)) - 1`. -/
theorem erratum_thetaTwoThreeThreeGraph_isolated_after_cycle_swap :
    thetaTwoThreeThreeGraph.Connected ∧
      thetaTwoThreeThreeGraph.minDegree = 2 ∧
      IsEmpty (thetaTwoThreeThreeGraph ≃g SimpleGraph.cycleGraph 5) ∧
      (thetaTwoThreeThreeGraph.induce ({0, 1, 2, 3, 4} : Set (Fin 7))ᶜ).HasNoIsolatedVertices ∧
      (∃ c' : thetaTwoThreeThreeGraph.Walk (5 : Fin 7) 5,
        c'.IsCycle ∧ c'.length = 6 ∧ c'.length ≠ 5 ∧
        {x : Fin 7 | x ∉ c'.support} = ({1} : Set (Fin 7)) ∧
        ¬ (thetaTwoThreeThreeGraph.induce {x : Fin 7 | x ∉ c'.support}).HasNoIsolatedVertices) ∧
      thetaTwoThreeThreeGraph.signlessLapEigenvalueCount (Set.Ico 0 1) ≤
        thetaTwoThreeThreeGraph.maxMatchingSize - 1 := by
  have hconn : thetaTwoThreeThreeGraph.Connected := by
    have hr : ∀ u : Fin 7, thetaTwoThreeThreeGraph.Reachable 0 u := fun u ↦ by
      fin_cases u
      · exact Reachable.refl 0
      · exact (show thetaTwoThreeThreeGraph.Adj 0 1 by decide).reachable
      · exact (show thetaTwoThreeThreeGraph.Adj 0 1 by decide).reachable.trans
          (show thetaTwoThreeThreeGraph.Adj 1 2 by decide).reachable
      · exact (show thetaTwoThreeThreeGraph.Adj 0 4 by decide).reachable.trans
          (show thetaTwoThreeThreeGraph.Adj 4 3 by decide).reachable
      · exact (show thetaTwoThreeThreeGraph.Adj 0 4 by decide).reachable
      · exact (show thetaTwoThreeThreeGraph.Adj 0 5 by decide).reachable
      · exact (show thetaTwoThreeThreeGraph.Adj 0 5 by decide).reachable.trans
          (show thetaTwoThreeThreeGraph.Adj 5 6 by decide).reachable
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  have hmindeg : thetaTwoThreeThreeGraph.minDegree = 2 := by
    have hge := thetaTwoThreeThreeGraph.le_minDegree_of_forall_le_degree 2
      fun v ↦ by fin_cases v <;> decide
    have hle := thetaTwoThreeThreeGraph.minDegree_le_degree (1 : Fin 7)
    have hdeg1 : thetaTwoThreeThreeGraph.degree (1 : Fin 7) = 2 := by decide
    omega
  have hnotC5 : IsEmpty (thetaTwoThreeThreeGraph ≃g SimpleGraph.cycleGraph 5) :=
    ⟨fun e ↦ by have := Fintype.card_congr e.toEquiv; simp at this⟩
  have hnoiso : (thetaTwoThreeThreeGraph.induce
      ({0, 1, 2, 3, 4} : Set (Fin 7))ᶜ).HasNoIsolatedVertices := by
    have h5 : (5 : Fin 7) ∈ ({0, 1, 2, 3, 4} : Set (Fin 7))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    have h6 : (6 : Fin 7) ∈ ({0, 1, 2, 3, 4} : Set (Fin 7))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    rw [SimpleGraph.hasNoIsolatedVertices_iff]; rintro ⟨x, hx⟩
    fin_cases x <;> dsimp at hx ⊢
    · exact absurd (by simp) hx
    · exact absurd (by simp) hx
    · exact absurd (by simp) hx
    · exact absurd (by simp) hx
    · exact absurd (by simp) hx
    · exact ⟨⟨6, h6⟩, show thetaTwoThreeThreeGraph.Adj 5 6 by decide⟩
    · exact ⟨⟨5, h5⟩, show thetaTwoThreeThreeGraph.Adj 6 5 by decide⟩
  let c' : thetaTwoThreeThreeGraph.Walk (5 : Fin 7) 5 :=
    Walk.cons (show thetaTwoThreeThreeGraph.Adj 5 6 by decide)
      (Walk.cons (show thetaTwoThreeThreeGraph.Adj 6 2 by decide)
        (Walk.cons (show thetaTwoThreeThreeGraph.Adj 2 3 by decide)
          (Walk.cons (show thetaTwoThreeThreeGraph.Adj 3 4 by decide)
            (Walk.cons (show thetaTwoThreeThreeGraph.Adj 4 0 by decide)
              (Walk.cons (show thetaTwoThreeThreeGraph.Adj 0 5 by decide) Walk.nil)))))
  have hc'_cycle : c'.IsCycle := (Walk.isCycle_def c').mpr ⟨⟨by decide⟩, by simp [c'], by decide⟩
  have hc'_supp : {x : Fin 7 | x ∉ c'.support} = ({1} : Set (Fin 7)) := by
    ext x; fin_cases x <;> decide
  have hc'_not :
      ¬ (thetaTwoThreeThreeGraph.induce {x : Fin 7 | x ∉ c'.support}).HasNoIsolatedVertices := by
    rw [SimpleGraph.hasNoIsolatedVertices_iff]; push Not
    refine ⟨⟨1, by decide⟩, fun ⟨y, hy⟩ hxy ↦ ?_⟩
    have hy1 : y = 1 := by have hy' : y ∈ ({1} : Set (Fin 7)) := hc'_supp ▸ hy; simpa using hy'
    subst hy1; exact thetaTwoThreeThreeGraph.loopless.irrefl 1 hxy
  have hbound : thetaTwoThreeThreeGraph.signlessLapEigenvalueCount (Set.Ico 0 1) ≤
      thetaTwoThreeThreeGraph.maxMatchingSize - 1 := by
    rw [signlessLapEigenvalueCount_thetaTwoThreeThreeGraph,
      maxMatchingSize_thetaTwoThreeThreeGraph]
  exact ⟨hconn, hmindeg, hnotC5, hnoiso, ⟨c', hc'_cycle, rfl, by decide, hc'_supp, hc'_not⟩,
    hbound⟩

end Papers.arxiv_2312_04797
