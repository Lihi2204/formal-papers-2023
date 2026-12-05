module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiang Huang and Qing Xiang, "Construction
   of storage codes of rate approaching one on triangle-free graphs", arXiv:2301.01668v1,
   https://arxiv.org/abs/2301.01668v1. Original paper copyright (c) 2023 Hexiang Huang and Qing
   Xiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied. See
   Papers/arxiv-2301.01668/README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Tactic.Positivity

/-!
# Binary Storage Codes on Graphs, Coset Parity-Check Matrices, and Triangle-Free Cayley Graphs

This module formalizes the foundational definitions and results on binary storage codes on simple
graphs, coset parity-check matrices $H = A(\Gamma) + I$, code rates, baseline complete and
complete-bipartite graph examples, and the Cayley graph method on $\mathbb{F}_2^r$.

## Main declarations

* `Papers.«arxiv-2301.01668».IsStorageCode`, `Papers.«arxiv-2301.01668».isStorageCode_def`,
  `Papers.«arxiv-2301.01668».isStorageCode_iff_exists_recovery`,
  `Papers.«arxiv-2301.01668».isStorageCode_iff_linear`:
  binary storage codes on simple graphs, existence of local recovery functions, and the
  zero-neighborhood linearity criterion.
* `Papers.«arxiv-2301.01668».cosetParityMatrix`, `Papers.«arxiv-2301.01668».cosetParityMatrix_def`,
  `Papers.«arxiv-2301.01668».cosetParityMatrix_apply`,
  `Papers.«arxiv-2301.01668».isSymm_cosetParityMatrix`,
  `Papers.«arxiv-2301.01668».mem_checkedBy_cosetParityMatrix_iff`,
  `Papers.«arxiv-2301.01668».isStorageCode_checkedBy_cosetParityMatrix`:
  the coset parity-check matrix $A(\Gamma) + I$ over $\mathbb{F}_2$ and its storage-code property.
* `Papers.«arxiv-2301.01668».codeRate`, `Papers.«arxiv-2301.01668».codeRate_def`,
  `Papers.«arxiv-2301.01668».codeRate_nonneg`, `Papers.«arxiv-2301.01668».codeRate_le_one`,
  `Papers.«arxiv-2301.01668».codeRate_mono`, `Papers.«arxiv-2301.01668».codeRate_linearCode_eq`:
  code rate $R(C) = \dim_K(C) / \dim_K(V)$.
* `Papers.«arxiv-2301.01668».checkedBy_cosetParityMatrix_top`,
  `Papers.«arxiv-2301.01668».isStorageCode_singleParityCheckCode_top`,
  `Papers.«arxiv-2301.01668».codeRate_singleParityCheckCode`:
  single parity-check storage code on the complete graph $K_n$ with rate $1 - 1/n$.
* `Papers.«arxiv-2301.01668».natCard_le_two_pow_min_of_isStorageCode_completeBipartiteGraph`,
  `Papers.«arxiv-2301.01668».finrank_le_min_of_isStorageCode_completeBipartiteGraph`,
  `Papers.«arxiv-2301.01668».codeRate_le_half_of_isStorageCode_completeBipartiteGraph`:
  cardinality, dimension, and rate $1/2$ upper bounds for storage codes on $K_{m,n}$.
* `Papers.«arxiv-2301.01668».rightCayley_adj_iff_mul_inv_of_symm`,
  `Papers.«arxiv-2301.01668».addCayley_adj_iff_add`,
  `Papers.«arxiv-2301.01668».addCayley_adj_iff_add_of_zero_notMem`,
  `Papers.«arxiv-2301.01668».cliqueFree_three_addCayley_of_sum_ne_zero`,
  `Papers.«arxiv-2301.01668».cliqueFree_three_addCayley_of_linearIndep`,
  `Papers.«arxiv-2301.01668».cliqueFree_three_addCayley_iff`:
  Cayley graph adjacency and the triangle-free criteria on $\mathbb{F}_2^\iota$.
* `Papers.«arxiv-2301.01668».cosetMatrix`, `Papers.«arxiv-2301.01668».cosetMatrix_def`,
  `Papers.«arxiv-2301.01668».cosetMatrix_apply`, `Papers.«arxiv-2301.01668».isSymm_cosetMatrix`,
  `Papers.«arxiv-2301.01668».cosetMatrix_insert_zero_eq_cosetParityMatrix`,
  `Papers.«arxiv-2301.01668».row_cosetMatrix_eq`,
  `Papers.«arxiv-2301.01668».mem_checkedBy_cosetMatrix_iff_vecMul`,
  `Papers.«arxiv-2301.01668».isStorageCode_checkedBy_cosetMatrix`,
  `Papers.«arxiv-2301.01668».euclideanDual_checkedBy_cosetMatrix`:
  the coset matrix of a finite subset of $\mathbb{F}_2^\iota$ and its null-space storage code.

## Source correspondence

Corresponds to `main.tex` (arXiv:2301.01668, lines 75–166):
* Section 1 (lines 85–88): `Papers.«arxiv-2301.01668».IsStorageCode`,
  `Papers.«arxiv-2301.01668».cosetParityMatrix`, `Papers.«arxiv-2301.01668».codeRate`.
* Section 1 (line 89): `Papers.«arxiv-2301.01668».checkedBy_cosetParityMatrix_top`,
  `Papers.«arxiv-2301.01668».isStorageCode_singleParityCheckCode_top`,
  `Papers.«arxiv-2301.01668».codeRate_singleParityCheckCode`.
* Section 1 (line 93):
  `Papers.«arxiv-2301.01668».natCard_le_two_pow_min_of_isStorageCode_completeBipartiteGraph`,
  `Papers.«arxiv-2301.01668».codeRate_le_half_of_isStorageCode_completeBipartiteGraph`.
* Section 1 (line 97) and Section 2 (Definition 2.1, lines 140–144):
  `Papers.«arxiv-2301.01668».rightCayley_adj_iff_mul_inv_of_symm`,
  `Papers.«arxiv-2301.01668».cliqueFree_three_addCayley_of_sum_ne_zero`,
  `Papers.«arxiv-2301.01668».cliqueFree_three_addCayley_of_linearIndep`,
  `Papers.«arxiv-2301.01668».cliqueFree_three_addCayley_iff`.
* Section 2 (Equation `\label{minus=plus}`, lines 146–166): `Papers.«arxiv-2301.01668».cosetMatrix`,
  `Papers.«arxiv-2301.01668».cosetMatrix_insert_zero_eq_cosetParityMatrix`,
  `Papers.«arxiv-2301.01668».row_cosetMatrix_eq`,
  `Papers.«arxiv-2301.01668».mem_checkedBy_cosetMatrix_iff_vecMul`.

-/

@[expose] public section

namespace Papers.arxiv_2301_01668

open SimpleGraph (addCayley addCayley_adj is3Clique_iff is3Clique_triple_iff rightCayley
  rightCayley_adj_of_symm)
open TauCeti (LinearCode mem_singleParityCheckCode natCard_singleParityCheckCode
  singleParityCheckCode)

section StorageCode

/-- A binary code $C \subseteq (V \to \mathbb{F}_2)$ is a **storage code** on a simple graph
$\Gamma$ if every coordinate of any codeword in $C$ is uniquely determined by the values on its
$\Gamma$-neighbors: any two codewords in $C$ that agree on all neighbors of $v \in V$ must also
agree at $v$. -/
def IsStorageCode {V : Type*} (Γ : SimpleGraph V) (C : Set (V → ZMod 2)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ v : V, (∀ w, Γ.Adj v w → c₁ w = c₂ w) → c₁ v = c₂ v

/-- Definitional characterization of `Papers.«arxiv-2301.01668».IsStorageCode`. -/
theorem isStorageCode_def {V : Type*} (Γ : SimpleGraph V) (C : Set (V → ZMod 2)) :
    IsStorageCode Γ C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ v : V, (∀ w, Γ.Adj v w → c₁ w = c₂ w) → c₁ v = c₂ v :=
  Iff.rfl

/-- Passing to a subset preserves the storage-code property. -/
theorem IsStorageCode.mono {V : Type*} {Γ : SimpleGraph V} {C₁ C₂ : Set (V → ZMod 2)}
    (hC₂ : IsStorageCode Γ C₂) (hsub : C₁ ⊆ C₂) : IsStorageCode Γ C₁ :=
  fun c₁ hc₁ c₂ hc₂ v hnbr ↦ hC₂ c₁ (hsub hc₁) c₂ (hsub hc₂) v hnbr

/-- A binary code $C$ is a storage code on $\Gamma$ if and only if for every vertex $v \in V$
there exists a recovery function $f_v \colon (\Gamma.\mathrm{neighborSet}\ v \to \mathbb{F}_2)
\to \mathbb{F}_2$ computing $c(v)$ from the neighbor restriction of every $c \in C$. -/
theorem isStorageCode_iff_exists_recovery {V : Type*} (Γ : SimpleGraph V)
    (C : Set (V → ZMod 2)) :
    IsStorageCode Γ C ↔
      ∀ v : V, ∃ f : (Γ.neighborSet v → ZMod 2) → ZMod 2,
        ∀ c ∈ C, c v = f (fun w ↦ c w.1) := by
  classical
  constructor
  · intro hSC v
    refine ⟨fun y ↦ if h : ∃ c ∈ C, (fun w : Γ.neighborSet v ↦ c w.1) = y then
      h.choose v else 0, fun c hc ↦ ?_⟩
    dsimp only
    split_ifs with hex
    · exact hSC c hc hex.choose hex.choose_spec.1 v fun w hw ↦
        (congrFun hex.choose_spec.2 ⟨w, hw⟩).symm
    · exact absurd ⟨c, hc, rfl⟩ hex
  · intro hrec c₁ hc₁ c₂ hc₂ v hnbr
    obtain ⟨f, hf⟩ := hrec v
    have hfun : (fun w : Γ.neighborSet v ↦ c₁ w.1) = (fun w : Γ.neighborSet v ↦ c₂ w.1) := by
      ext w
      exact hnbr w.1 w.2
    rw [hf c₁ hc₁, hf c₂ hc₂, hfun]

/-- A binary linear code $C$ is a storage code on $\Gamma$ if and only if every codeword vanishing
on all neighbors of a vertex $v$ also vanishes at $v$. -/
theorem isStorageCode_iff_linear {V : Type*} (Γ : SimpleGraph V)
    (C : LinearCode (ZMod 2) V) :
    IsStorageCode Γ (C : Set (V → ZMod 2)) ↔
      ∀ c ∈ C, ∀ v : V, (∀ w, Γ.Adj v w → c w = 0) → c v = 0 := by
  constructor
  · intro hSC c hc v hnbr
    have hzero := hSC c hc 0 C.zero_mem v fun w hw ↦ hnbr w hw
    simpa using hzero
  · intro hlin c₁ hc₁ c₂ hc₂ v hnbr
    have hdiff : c₁ - c₂ ∈ C := C.sub_mem hc₁ hc₂
    have hzero : (c₁ - c₂) v = 0 :=
      hlin (c₁ - c₂) hdiff v fun w hw ↦ sub_eq_zero.mpr (hnbr w hw)
    exact sub_eq_zero.mp hzero

end StorageCode

section CosetParityMatrix

/-- The coset parity-check matrix $H = A(\Gamma) + I$ of a simple graph $\Gamma$. -/
def cosetParityMatrix {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] : Matrix V V (ZMod 2) :=
  Γ.adjMatrix (ZMod 2) + 1

/-- Definitional unfolding of `Papers.«arxiv-2301.01668».cosetParityMatrix`. -/
theorem cosetParityMatrix_def {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] :
    cosetParityMatrix Γ = Γ.adjMatrix (ZMod 2) + 1 :=
  rfl

/-- Entrywise formula for `Papers.«arxiv-2301.01668».cosetParityMatrix`:
$(A(\Gamma) + I)_{u,v} = 1$ iff $u \sim v$ or $u = v$. -/
@[simp, grind =]
theorem cosetParityMatrix_apply {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (u v : V) :
    cosetParityMatrix Γ u v = if Γ.Adj u v ∨ u = v then 1 else 0 := by
  rw [cosetParityMatrix_def, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : Γ.Adj u v <;> simp [huv, hadj]

/-- The coset parity-check matrix $A(\Gamma) + I$ is symmetric. -/
@[simp]
theorem isSymm_cosetParityMatrix {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] :
    (cosetParityMatrix Γ).IsSymm := by
  rw [cosetParityMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Γ.transpose_adjMatrix,
    Matrix.transpose_one]

/-- A binary word $c$ lies in the code checked by $A(\Gamma) + I$ if and only if each coordinate
$c(v)$ equals the sum of $c$ over the neighbors of $v$. -/
theorem mem_checkedBy_cosetParityMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {c : V → ZMod 2} :
    c ∈ (cosetParityMatrix Γ).checkedBy ↔ ∀ v : V, c v = ∑ w ∈ Γ.neighborFinset v, c w := by
  rw [Matrix.mem_checkedBy_iff, funext_iff, cosetParityMatrix_def]
  refine forall_congr' fun v ↦ ?_
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply,
    SimpleGraph.adjMatrix_mulVec_apply]
  rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two, eq_comm]

/-- The linear code checked by $A(\Gamma) + I$ is a storage code on $\Gamma$. -/
theorem isStorageCode_checkedBy_cosetParityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    IsStorageCode Γ ((cosetParityMatrix Γ).checkedBy : Set (V → ZMod 2)) := by
  rw [isStorageCode_iff_linear]
  intro c hc v hnbr
  rw [mem_checkedBy_cosetParityMatrix_iff] at hc
  rw [hc v]
  exact Finset.sum_eq_zero fun w hw ↦ hnbr w ((SimpleGraph.mem_neighborFinset Γ v w).mp hw)

end CosetParityMatrix

section CodeRate

/-- The **code rate** $R(C) = \dim_K(C) / \dim_K(V)$ of a $K$-linear subspace $C \le V$. -/
noncomputable def codeRate (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (C : Submodule K V) : ℝ :=
  (Module.finrank K C : ℝ) / (Module.finrank K V : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2301.01668».codeRate`. -/
theorem codeRate_def (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (C : Submodule K V) :
    codeRate K C = (Module.finrank K C : ℝ) / (Module.finrank K V : ℝ) :=
  rfl

/-- The code rate of any linear subspace is nonnegative. -/
theorem codeRate_nonneg (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (C : Submodule K V) :
    0 ≤ codeRate K C := by
  rw [codeRate_def]
  positivity

/-- When the ambient space $V$ has positive finite dimension over $K$, the code rate of any
subspace $C \le V$ is at most $1$. -/
theorem codeRate_le_one (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : 0 < Module.finrank K V) (C : Submodule K V) :
    codeRate K C ≤ 1 := by
  have : Module.Finite K V := Module.finite_of_finrank_pos hV
  rw [codeRate_def, div_le_one (by exact_mod_cast hV)]
  exact_mod_cast Submodule.finrank_le C

/-- Monotonicity of `Papers.«arxiv-2301.01668».codeRate` with respect to subspace inclusion when
$V$ has positive finite dimension. -/
theorem codeRate_mono (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : 0 < Module.finrank K V) {C₁ C₂ : Submodule K V} (h : C₁ ≤ C₂) :
    codeRate K C₁ ≤ codeRate K C₂ := by
  have : Module.Finite K V := Module.finite_of_finrank_pos hV
  rw [codeRate_def, codeRate_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Submodule.finrank_mono h) (by positivity)

/-- For a linear code of finite length $\iota$, the code rate equals
$\dim_K(C) / |\iota|$. -/
theorem codeRate_linearCode_eq (K : Type*) {ι : Type*} [Field K] [Fintype ι]
    (C : LinearCode K ι) :
    codeRate K C = (Module.finrank K C : ℝ) / (Fintype.card ι : ℝ) := by
  rw [codeRate_def, Module.finrank_fintype_fun_eq_card]

/-- The zero subspace has code rate $0$. -/
@[simp]
theorem codeRate_bot (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    codeRate K (⊥ : Submodule K V) = 0 := by
  simp [codeRate_def]

/-- When $V$ has positive finite dimension, the full space $\top$ has code rate $1$. -/
@[simp]
theorem codeRate_top (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : 0 < Module.finrank K V) :
    codeRate K (⊤ : Submodule K V) = 1 := by
  rw [codeRate_def, finrank_top, div_self (by exact_mod_cast hV.ne')]

end CodeRate

section CompleteGraphExample

/-- On the complete graph $K_n$, the code checked by $A(K_n) + I$ is the single-parity-check
code over $\mathbb{F}_2$. -/
theorem checkedBy_cosetParityMatrix_top (n : ℕ) :
    (cosetParityMatrix (⊤ : SimpleGraph (Fin n))).checkedBy =
      singleParityCheckCode (ZMod 2) (Fin n) := by
  ext c
  rw [mem_checkedBy_cosetParityMatrix_iff, mem_singleParityCheckCode]
  have hnbr (v : Fin n) :
      (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [eq_comm]
  constructor
  · intro hc
    cases n with
    | zero => simp
    | succ m =>
      have hv := hc 0
      rw [hnbr 0] at hv
      have hadd : c 0 + ∑ w ∈ Finset.univ.erase 0, c w = 0 := by
        rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two]
        exact hv
      rwa [add_comm, Finset.sum_erase_add Finset.univ c (Finset.mem_univ 0)] at hadd
  · intro hsum v
    rw [hnbr v, eq_comm, ← ZMod.neg_eq_self_mod_two (c v), ← add_eq_zero_iff_eq_neg,
      Finset.sum_erase_add Finset.univ c (Finset.mem_univ v)]
    exact hsum

/-- The binary single-parity-check code of length $n$ is a storage code on the complete graph
$K_n$. -/
theorem isStorageCode_singleParityCheckCode_top (n : ℕ) :
    IsStorageCode (⊤ : SimpleGraph (Fin n))
      (singleParityCheckCode (ZMod 2) (Fin n) : Set (Fin n → ZMod 2)) := by
  rw [← checkedBy_cosetParityMatrix_top n]
  exact isStorageCode_checkedBy_cosetParityMatrix (⊤ : SimpleGraph (Fin n))

/-- For $1 \le n$, the binary single-parity-check code of length $n$ has rate $1 - 1 / n$. -/
theorem codeRate_singleParityCheckCode {n : ℕ} (hn : 1 ≤ n) :
    codeRate (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin n)) = 1 - 1 / (n : ℝ) := by
  have hn_pos : 0 < n := hn
  have hcard :
      2 ^ Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin n)) = 2 ^ (n - 1) := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := singleParityCheckCode (ZMod 2) (Fin n))
    rw [Nat.card_zmod, natCard_singleParityCheckCode, Nat.card_zmod, Fintype.card_fin] at hpow
    exact hpow.symm
  have hdim : Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin n)) = n - 1 :=
    Nat.pow_right_injective (by decide : 1 < 2) hcard
  rw [codeRate_linearCode_eq, Fintype.card_fin, hdim, Nat.cast_sub hn]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  push_cast
  field_simp

end CompleteGraphExample

section CompleteBipartiteBound

private lemma eq_of_agree_left_completeBipartiteGraph {m n : ℕ}
    {C : Set (Fin m ⊕ Fin n → ZMod 2)}
    (hC : IsStorageCode (completeBipartiteGraph (Fin m) (Fin n)) C)
    {c₁ c₂ : C} (hleft : ∀ i : Fin m, c₁.1 (Sum.inl i) = c₂.1 (Sum.inl i)) :
    c₁ = c₂ := by
  apply Subtype.ext
  ext (i | j)
  · exact hleft i
  · refine hC c₁.1 c₁.2 c₂.1 c₂.2 (Sum.inr j) fun w hw ↦ ?_
    rcases w with i | j'
    · exact hleft i
    · simp at hw

private lemma eq_of_agree_right_completeBipartiteGraph {m n : ℕ}
    {C : Set (Fin m ⊕ Fin n → ZMod 2)}
    (hC : IsStorageCode (completeBipartiteGraph (Fin m) (Fin n)) C)
    {c₁ c₂ : C} (hright : ∀ j : Fin n, c₁.1 (Sum.inr j) = c₂.1 (Sum.inr j)) :
    c₁ = c₂ := by
  apply Subtype.ext
  ext (i | j)
  · refine hC c₁.1 c₁.2 c₂.1 c₂.2 (Sum.inl i) fun w hw ↦ ?_
    rcases w with i' | j
    · simp at hw
    · exact hright j
  · exact hright j

/-- Any binary storage code $C$ on the complete bipartite graph $K_{m,n}$ has cardinality at most
$2^{\min(m, n)}$. -/
theorem natCard_le_two_pow_min_of_isStorageCode_completeBipartiteGraph {m n : ℕ}
    {C : Set (Fin m ⊕ Fin n → ZMod 2)}
    (hC : IsStorageCode (completeBipartiteGraph (Fin m) (Fin n)) C) :
    Nat.card C ≤ 2 ^ min m n := by
  have hinjL : Function.Injective (fun c : C ↦ fun i : Fin m ↦ c.1 (Sum.inl i)) :=
    fun c₁ c₂ h ↦ eq_of_agree_left_completeBipartiteGraph hC (congrFun h)
  have hinjR : Function.Injective (fun c : C ↦ fun j : Fin n ↦ c.1 (Sum.inr j)) :=
    fun c₁ c₂ h ↦ eq_of_agree_right_completeBipartiteGraph hC (congrFun h)
  have hleL : Nat.card C ≤ 2 ^ m := by
    calc Nat.card C
        ≤ Nat.card (Fin m → ZMod 2) := Nat.card_le_card_of_injective _ hinjL
      _ = 2 ^ m := by simp
  have hleR : Nat.card C ≤ 2 ^ n := by
    calc Nat.card C
        ≤ Nat.card (Fin n → ZMod 2) := Nat.card_le_card_of_injective _ hinjR
      _ = 2 ^ n := by simp
  rcases le_total m n with hmn | hnm
  · simpa [min_eq_left hmn] using hleL
  · simpa [min_eq_right hnm] using hleR

/-- Any binary linear storage code $C$ on the complete bipartite graph $K_{m,n}$ has dimension at
most $\min(m, n)$. -/
theorem finrank_le_min_of_isStorageCode_completeBipartiteGraph {m n : ℕ}
    {C : LinearCode (ZMod 2) (Fin m ⊕ Fin n)}
    (hC : IsStorageCode (completeBipartiteGraph (Fin m) (Fin n))
      (C : Set (Fin m ⊕ Fin n → ZMod 2))) :
    Module.finrank (ZMod 2) C ≤ min m n := by
  have hcard : 2 ^ Module.finrank (ZMod 2) C ≤ 2 ^ min m n := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
    rw [Nat.card_zmod] at hpow
    rw [← hpow]
    exact natCard_le_two_pow_min_of_isStorageCode_completeBipartiteGraph hC
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

end CompleteBipartiteBound

section CompleteBipartiteRate

/-- Any binary linear storage code on a nonempty complete bipartite graph $K_{m,n}$ ($0 < m + n$)
has code rate at most $1 / 2$. -/
theorem codeRate_le_half_of_isStorageCode_completeBipartiteGraph {m n : ℕ} (hmn : 0 < m + n)
    {C : LinearCode (ZMod 2) (Fin m ⊕ Fin n)}
    (hC : IsStorageCode (completeBipartiteGraph (Fin m) (Fin n))
      (C : Set (Fin m ⊕ Fin n → ZMod 2))) :
    codeRate (ZMod 2) C ≤ 1 / 2 := by
  have hdim : Module.finrank (ZMod 2) C ≤ min m n :=
    finrank_le_min_of_isStorageCode_completeBipartiteGraph hC
  have hmin : 2 * min m n ≤ m + n := by omega
  have hdimR : (Module.finrank (ZMod 2) C : ℝ) ≤ (min m n : ℝ) := by exact_mod_cast hdim
  have hminR : 2 * (min m n : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast hmin
  have hpos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast hmn
  rw [codeRate_linearCode_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    div_le_div_iff₀ hpos (by norm_num)]
  linarith

end CompleteBipartiteRate

section CayleyTriangleFree

open scoped Pointwise

/-- For any group $G$ and symmetric subset $S \subseteq G$ ($S^{-1} = S$) not containing $1_G$,
two vertices $g_1, g_2 \in G$ are adjacent in `SimpleGraph.rightCayley S` if and only if
$g_1 g_2^{-1} \in S$. -/
theorem rightCayley_adj_iff_mul_inv_of_symm {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hSymm : S⁻¹ = S) {g₁ g₂ : G} :
    (rightCayley S).Adj g₁ g₂ ↔ g₁ * g₂⁻¹ ∈ S := by
  rw [rightCayley_adj_of_symm hSymm]
  constructor
  · rintro ⟨_, hg⟩
    have hinv : (g₂ * g₁⁻¹)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hg
    rwa [mul_inv_rev, inv_inv, hSymm] at hinv
  · intro hg
    have hne : g₁ ≠ g₂ := fun heq ↦ h1 (by subst heq; simpa using hg)
    have hinv : (g₁ * g₂⁻¹)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hg
    rw [mul_inv_rev, inv_inv, hSymm] at hinv
    exact ⟨hne, hinv⟩

private lemma neg_eq_self_pi_zmod_two {ι : Type*} (u : ι → ZMod 2) : -u = u := by
  ext i
  exact ZMod.neg_eq_self_mod_two (u i)

private lemma add_self_eq_zero_pi_zmod_two {ι : Type*} (u : ι → ZMod 2) : u + u = 0 := by
  have h := add_neg_cancel u
  rwa [neg_eq_self_pi_zmod_two] at h

/-- In `SimpleGraph.addCayley S` on $\mathbb{F}_2^\iota$, two vertices $u, v$ are adjacent if and
only if $u \neq v$ and $u + v \in S$. -/
theorem addCayley_adj_iff_add {ι : Type*} (S : Set (ι → ZMod 2)) (u v : ι → ZMod 2) :
    (addCayley S).Adj u v ↔ u ≠ v ∧ u + v ∈ S := by
  rw [addCayley_adj, neg_eq_self_pi_zmod_two u, neg_eq_self_pi_zmod_two v, add_comm v u, or_self]

/-- When $0 \notin S \subseteq \mathbb{F}_2^\iota$, two vertices $u, v$ are adjacent in
`SimpleGraph.addCayley S` if and only if $u + v \in S$. -/
theorem addCayley_adj_iff_add_of_zero_notMem {ι : Type*} {S : Set (ι → ZMod 2)}
    (h0 : (0 : ι → ZMod 2) ∉ S) (u v : ι → ZMod 2) :
    (addCayley S).Adj u v ↔ u + v ∈ S := by
  rw [addCayley_adj_iff_add]
  refine ⟨And.right, fun huv ↦ ⟨fun heq ↦ h0 ?_, huv⟩⟩
  subst heq
  rwa [add_self_eq_zero_pi_zmod_two] at huv

/-- If no three vectors in $S \subseteq \mathbb{F}_2^\iota$ sum to $0$, then
`SimpleGraph.addCayley S` is triangle-free. -/
theorem cliqueFree_three_addCayley_of_sum_ne_zero {ι : Type*} {S : Set (ι → ZMod 2)}
    (hsum : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ∀ w₃ ∈ S, w₁ + w₂ + w₃ ≠ 0) :
    (addCayley S).CliqueFree 3 := by
  classical
  intro t ht
  rw [is3Clique_iff] at ht
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, -⟩ := ht
  have hw12 : v₁ + v₂ ∈ S := ((addCayley_adj_iff_add S v₁ v₂).mp h12).2
  have hw23 : v₂ + v₃ ∈ S := ((addCayley_adj_iff_add S v₂ v₃).mp h23).2
  have hw13 : v₁ + v₃ ∈ S := ((addCayley_adj_iff_add S v₁ v₃).mp h13).2
  refine hsum (v₁ + v₂) hw12 (v₂ + v₃) hw23 (v₁ + v₃) hw13 ?_
  calc (v₁ + v₂) + (v₂ + v₃) + (v₁ + v₃)
      = (v₁ + v₁) + (v₂ + v₂) + (v₃ + v₃) := by abel
    _ = 0 := by simp [add_self_eq_zero_pi_zmod_two]

/-- If $0 \notin S \subseteq \mathbb{F}_2^\iota$ and every three distinct elements of $S$ are
linearly independent over $\mathbb{F}_2$, then `SimpleGraph.addCayley S` is triangle-free. -/
theorem cliqueFree_three_addCayley_of_linearIndep {ι : Type*} {S : Set (ι → ZMod 2)}
    (h0 : (0 : ι → ZMod 2) ∉ S)
    (hli : ∀ ⦃w₁ w₂ w₃ : ι → ZMod 2⦄, w₁ ∈ S → w₂ ∈ S → w₃ ∈ S →
      w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ → LinearIndependent (ZMod 2) ![w₁, w₂, w₃]) :
    (addCayley S).CliqueFree 3 := by
  refine cliqueFree_three_addCayley_of_sum_ne_zero fun w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum ↦ ?_
  have h12 : w₁ ≠ w₂ := by
    rintro rfl
    have hz : w₃ = 0 := by simpa [add_self_eq_zero_pi_zmod_two] using hsum
    exact h0 (hz ▸ hw₃)
  have h13 : w₁ ≠ w₃ := by
    rintro rfl
    have hz : w₂ = 0 := by
      have h' : w₁ + w₂ + w₁ = (w₁ + w₁) + w₂ := by abel
      rw [h', add_self_eq_zero_pi_zmod_two, zero_add] at hsum
      exact hsum
    exact h0 (hz ▸ hw₂)
  have h23 : w₂ ≠ w₃ := by
    rintro rfl
    have hz : w₁ = 0 := by
      rw [add_assoc, add_self_eq_zero_pi_zmod_two, add_zero] at hsum
      exact hsum
    exact h0 (hz ▸ hw₁)
  have hind := hli hw₁ hw₂ hw₃ h12 h13 h23
  rw [Fintype.linearIndependent_iff] at hind
  have hcomb : ∑ i : Fin 3, (1 : ZMod 2) • ![w₁, w₂, w₃] i = 0 := by
    simpa [Fin.sum_univ_three] using hsum
  exact one_ne_zero (hind (fun _ ↦ 1) hcomb 0)

/-- When $0 \notin S \subseteq \mathbb{F}_2^\iota$, `SimpleGraph.addCayley S` is triangle-free if
and only if no three vectors in $S$ sum to $0$. -/
theorem cliqueFree_three_addCayley_iff {ι : Type*} {S : Set (ι → ZMod 2)}
    (h0 : (0 : ι → ZMod 2) ∉ S) :
    (addCayley S).CliqueFree 3 ↔ ∀ w₁ ∈ S, ∀ w₂ ∈ S, ∀ w₃ ∈ S, w₁ + w₂ + w₃ ≠ 0 := by
  refine ⟨fun hcf w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum ↦ ?_, cliqueFree_three_addCayley_of_sum_ne_zero⟩
  classical
  have hw12 : w₁ + w₂ = w₃ := by
    calc w₁ + w₂ = (w₁ + w₂ + w₃) + w₃ := by
          rw [add_assoc, add_self_eq_zero_pi_zmod_two, add_zero]
      _ = w₃ := by rw [hsum, zero_add]
  have hw13 : w₁ + w₃ = w₂ := by
    rw [← hw12, ← add_assoc, add_self_eq_zero_pi_zmod_two, zero_add]
  refine hcf {0, w₁, w₃} ?_
  rw [is3Clique_triple_iff]
  refine ⟨(addCayley_adj_iff_add_of_zero_notMem h0 0 w₁).mpr (by simpa using hw₁),
    (addCayley_adj_iff_add_of_zero_notMem h0 0 w₃).mpr (by simpa using hw₃),
    (addCayley_adj_iff_add_of_zero_notMem h0 w₁ w₃).mpr (by rwa [hw13])⟩

end CayleyTriangleFree

section CosetMatrix

open scoped Matrix

/-- The **coset matrix** of a finite subset $S' \subseteq \mathbb{F}_2^\iota$, whose $(u, v)$-entry
is $1$ if $v - u \in S'$ and $0$ otherwise. -/
def cosetMatrix {ι : Type*} [Fintype ι] (S' : Finset (ι → ZMod 2)) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) (ZMod 2) :=
  Matrix.of fun u v ↦ if v - u ∈ S' then 1 else 0

/-- Definitional unfolding of `Papers.«arxiv-2301.01668».cosetMatrix`. -/
theorem cosetMatrix_def {ι : Type*} [Fintype ι] (S' : Finset (ι → ZMod 2)) :
    cosetMatrix S' = Matrix.of fun u v ↦ if v - u ∈ S' then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-2301.01668».cosetMatrix`. -/
@[simp, grind =]
theorem cosetMatrix_apply {ι : Type*} [Fintype ι] (S' : Finset (ι → ZMod 2))
    (u v : ι → ZMod 2) :
    cosetMatrix S' u v = if v - u ∈ S' then 1 else 0 :=
  rfl

private lemma sub_comm_pi_zmod_two {ι : Type*} (u v : ι → ZMod 2) : u - v = v - u := by
  ext i
  have h1 : -(v i) = v i := ZMod.neg_eq_self_mod_two (v i)
  have h2 : -(u i) = u i := ZMod.neg_eq_self_mod_two (u i)
  simp only [Pi.sub_apply, sub_eq_add_neg, h1, h2, add_comm]

/-- The coset matrix of any subset $S' \subseteq \mathbb{F}_2^\iota$ is symmetric. -/
@[simp]
theorem isSymm_cosetMatrix {ι : Type*} [Fintype ι] (S' : Finset (ι → ZMod 2)) :
    (cosetMatrix S').IsSymm := by
  ext u v
  rw [Matrix.transpose_apply, cosetMatrix_apply, cosetMatrix_apply, sub_comm_pi_zmod_two]

/-- When $0 \notin S \subseteq \mathbb{F}_2^\iota$, the coset matrix of $S \cup \{0\}$ equals
`cosetParityMatrix (SimpleGraph.addCayley (S : Set (ι → ZMod 2)))`. -/
theorem cosetMatrix_insert_zero_eq_cosetParityMatrix {ι : Type*} [Fintype ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S) :
    cosetMatrix (insert 0 S) =
      cosetParityMatrix (SimpleGraph.addCayley (S : Set (ι → ZMod 2))) := by
  ext u v
  rw [cosetMatrix_apply, cosetParityMatrix_apply]
  have heqv :
      v - u ∈ insert 0 S ↔ (SimpleGraph.addCayley (S : Set (ι → ZMod 2))).Adj u v ∨ u = v := by
    rw [addCayley_adj_iff_add_of_zero_notMem (S := (S : Set (ι → ZMod 2))) h0,
      Finset.mem_insert, Finset.mem_coe, sub_eq_zero, eq_comm, or_comm]
    refine or_congr_left ?_
    have hsub : v - u = u + v := by
      ext i
      simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
    rw [hsub]
  simp only [heqv]

/-- Each row $u$ of `Papers.«arxiv-2301.01668».cosetMatrix S'` is the indicator vector of the coset
$u + S'$. -/
theorem row_cosetMatrix_eq {ι : Type*} [Fintype ι] (S' : Finset (ι → ZMod 2))
    (u : ι → ZMod 2) :
    (cosetMatrix S').row u = fun v ↦ if v ∈ S'.image (u + ·) then 1 else 0 := by
  ext v
  rw [Matrix.row_apply, cosetMatrix_apply]
  have heqv : v - u ∈ S' ↔ v ∈ S'.image (u + ·) := by
    simp only [Finset.mem_image]
    constructor
    · intro hv
      exact ⟨v - u, hv, add_sub_cancel u v⟩
    · rintro ⟨w, hw, rfl⟩
      simpa [add_comm] using hw
  simp only [heqv]

/-- A binary word $c$ lies in the null space checked by
`Papers.«arxiv-2301.01668».cosetMatrix S'` if and only if
$c \cdot \mathrm{cosetMatrix}(S') = 0$. -/
theorem mem_checkedBy_cosetMatrix_iff_vecMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) {c : (ι → ZMod 2) → ZMod 2} :
    c ∈ (cosetMatrix S').checkedBy ↔ c ᵥ* cosetMatrix S' = 0 := by
  rw [Matrix.mem_checkedBy_iff]
  nth_rw 1 [← (isSymm_cosetMatrix S').eq]
  rw [Matrix.mulVec_transpose]

/-- When $0 \notin S$, the linear code checked by `cosetMatrix (insert 0 S)` is a storage code on
`SimpleGraph.addCayley (S : Set (ι → ZMod 2))`. -/
theorem isStorageCode_checkedBy_cosetMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S) :
    IsStorageCode (SimpleGraph.addCayley (S : Set (ι → ZMod 2)))
      ((cosetMatrix (insert 0 S)).checkedBy : Set ((ι → ZMod 2) → ZMod 2)) := by
  rw [cosetMatrix_insert_zero_eq_cosetParityMatrix h0]
  exact isStorageCode_checkedBy_cosetParityMatrix _

/-- The Euclidean dual of the storage code checked by `cosetMatrix S'` is the row space generated
by `cosetMatrix S'`. -/
theorem euclideanDual_checkedBy_cosetMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) :
    ((cosetMatrix S').checkedBy).euclideanDual = (cosetMatrix S').generatedBy := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

end CosetMatrix

section Witnesses

/-- Positive witness: `singleParityCheckCode (ZMod 2) (Fin 3)` is a storage code on the complete
graph $K_3$ of rate $2 / 3$. -/
theorem singleParityCheckCode_fin_three_witness :
    IsStorageCode (⊤ : SimpleGraph (Fin 3))
        (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) ∧
      codeRate (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 3)) = 2 / 3 := by
  refine ⟨isStorageCode_singleParityCheckCode_top 3, ?_⟩
  rw [codeRate_singleParityCheckCode (by decide)]
  norm_num

/-- Positive witness: on $\mathbb{F}_2^2$, the standard basis $S = \{e_0, e_1\}$ yields a
triangle-free Cayley graph (the $4$-cycle) and a storage code checked by
`cosetMatrix (insert 0 S)`. -/
theorem addCayley_fin_two_basis_witness :
    let S : Finset (Fin 2 → ZMod 2) := {![1, 0], ![0, 1]}
    (SimpleGraph.addCayley (S : Set (Fin 2 → ZMod 2))).CliqueFree 3 ∧
      IsStorageCode (SimpleGraph.addCayley (S : Set (Fin 2 → ZMod 2)))
        ((cosetMatrix (insert 0 S)).checkedBy : Set ((Fin 2 → ZMod 2) → ZMod 2)) := by
  intro S
  have h0 : (0 : Fin 2 → ZMod 2) ∉ S := by decide
  refine ⟨cliqueFree_three_addCayley_of_sum_ne_zero ?_,
    isStorageCode_checkedBy_cosetMatrix h0⟩
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃
  revert w₁ w₂ w₃
  decide

/-- Negative witness: adding $e_0 + e_1 = ![1, 1]$ to $\{e_0, e_1\}$ produces a triangle in the
Cayley graph over $\mathbb{F}_2^2$. -/
theorem not_cliqueFree_three_addCayley_fin_two_sum_zero :
    let S : Set (Fin 2 → ZMod 2) := {![1, 0], ![0, 1], ![1, 1]}
    ¬ (SimpleGraph.addCayley S).CliqueFree 3 := by
  intro S hcf
  have h0 : (0 : Fin 2 → ZMod 2) ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  rw [cliqueFree_three_addCayley_iff h0] at hcf
  exact hcf ![1, 0] (by simp [S]) ![0, 1] (by simp [S]) ![1, 1] (by simp [S]) (by decide)

end Witnesses

end Papers.arxiv_2301_01668
