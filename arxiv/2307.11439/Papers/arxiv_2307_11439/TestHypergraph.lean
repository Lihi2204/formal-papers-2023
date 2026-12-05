module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.PermCondExp
public import TauCeti.Order.Partition.Pairing

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Order.Partition.Finpartition

/-!
# $^*$-Test Hypergraphs, Injective Traces, and Dependence Classes

Directed $^*$-test hypergraphs, traces and injective traces, quotient hypergraphs $T^\pi$, cyclic
strip hypergraphs $T_\sigma^\varepsilon$, the trace-to-injective-trace decomposition, dependence
classes $\hat{E}^\pi$, hypergraph skeletons $\bar{E}^\pi$,
induced edge partitions, and the bridge identity relating traces of products of flattenings to
`hypergraphTrace (stripHypergraph k L σ ε) M`.

## Main declarations

- `StarTestHypergraph`, `entryTuple`, `edgeEval`, `hypergraphTrace`, `hypergraphInjTrace`,
  `StarTestHypergraph.quotient`, `stripHypergraph`.
- `kerPart`, `card_injective_fun`, `hypergraphTrace_eq_sum_quotient`.
- `edgeSupport`, `depClasses`, `depClassEdges`, `depClassPosCount`, `depClassNegCount`,
  `skeletonEdges`, `card_skeletonEdges_le_card_depClasses`, `inducedEdgePartition`,
  `isPairing_inducedEdgePartition_iff`.
- `trace_prod_flattening_eq_hypergraphTrace`, `normTrace_prod_flattening_eq_sum_injTrace`
  (`\eqref{StarMomentGraph}`).

## Source correspondence

Formalizes Definitions `\label{HyperTestGraph}`,
Lemma `\label{Lem:InjTrace1}`, Definition `\label{def:dependence}`, and Definition
`\label{Skeleton}` (`\eqref{Eq:Trace}`, `\eqref{StarMomentGraph}`) of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2307_11439

section HyperTestGraph

private lemma joinIdx_fin_lt {V : Type*} {k : ℕ} (u v : Fin k → V) {r : Fin (2 * k)}
    (hr : r.val < k) : joinIdx u v r = u ⟨r.val, hr⟩ :=
  joinIdx_lt u v hr

private lemma joinIdx_fin_ge {V : Type*} {k : ℕ} (u v : Fin k → V) {r : Fin (2 * k)}
    (hr : k ≤ r.val) : joinIdx u v r = v ⟨r.val - k, by omega⟩ := by
  have h : (⟨(r.val - k) + k, by omega⟩ : Fin (2 * k)) = r := Fin.ext (by simp; omega)
  have hge := joinIdx_ge u v (by omega : r.val - k < k)
  simpa [h] using hge

/-- A $^*$-test hypergraph $T = (V, E, \sigma, \varepsilon)$ of order $k$. -/
@[ext]
structure StarTestHypergraph (k : ℕ) (V : Type*) (E : Type*) where
  /-- Input vertex $k$-tuple of each hyperedge. -/
  input : E → Fin k → V
  /-- Output vertex $k$-tuple of each hyperedge. -/
  output : E → Fin k → V
  /-- Index-permutation label $\sigma(e) \in \mathfrak{S}_{2k}$ of each hyperedge. -/
  perm : E → Equiv.Perm (Fin (2 * k))
  /-- Adjoint flag $\varepsilon(e) \in \{\mathrm{false}, \mathrm{true}\}$ ($1$ or $*$). -/
  adj : E → Bool

/-- The ordered $2k$-tuple of vertices attached to hyperedge $e$ in $T$. -/
def entryTuple {k : ℕ} {V E : Type*} (T : StarTestHypergraph k V E) (e : E) : Fin (2 * k) → V :=
  fun r ↦
    if h : (T.perm e r).val < k then
      if T.adj e then T.input e ⟨(T.perm e r).val, h⟩ else T.output e ⟨(T.perm e r).val, h⟩
    else
      if T.adj e then T.output e ⟨(T.perm e r).val - k, by omega⟩
      else T.input e ⟨(T.perm e r).val - k, by omega⟩

theorem entryTuple_eq_joinIdx {k : ℕ} {V E : Type*} (T : StarTestHypergraph k V E) (e : E) :
    entryTuple T e = joinIdx (T.output e) (T.input e) ∘
      ((if T.adj e then swapPerm k else 1) * T.perm e) := funext fun r ↦ by
  simp only [entryTuple, Function.comp_apply, Equiv.Perm.mul_apply]
  cases h : T.adj e
  · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.one_apply]
    by_cases hr : (T.perm e r).val < k
    · rw [joinIdx_fin_lt _ _ hr, dite_eq_left hr]
    · rw [joinIdx_fin_ge _ _ (Nat.not_lt.mp hr), dite_eq_right hr]
  · simp only [↓reduceIte]
    rw [← Function.comp_apply (f := joinIdx (T.output e) (T.input e)), joinIdx_comp_swapPerm]
    by_cases hr : (T.perm e r).val < k
    · rw [joinIdx_fin_lt _ _ hr, dite_eq_left hr]
    · rw [joinIdx_fin_ge _ _ (Nat.not_lt.mp hr), dite_eq_right hr]

@[simp] theorem entryTuple_apply_false {k : ℕ} {V E : Type*} (T : StarTestHypergraph k V E)
    (e : E) (h : T.adj e = false) (r : Fin (2 * k)) :
    entryTuple T e r = if hr : (T.perm e r).val < k then T.output e ⟨(T.perm e r).val, hr⟩
      else T.input e ⟨(T.perm e r).val - k, by omega⟩ := by
  rw [entryTuple]; simp only [h, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem entryTuple_apply_true {k : ℕ} {V E : Type*} (T : StarTestHypergraph k V E) (e : E)
    (h : T.adj e = true) (r : Fin (2 * k)) :
    entryTuple T e r = if hr : (T.perm e r).val < k then T.input e ⟨(T.perm e r).val, hr⟩
      else T.output e ⟨(T.perm e r).val - k, by omega⟩ := by
  rw [entryTuple]; simp only [h, ↓reduceIte]

/-- Matrix factor of hyperedge $e$ of $T$ under vertex labeling $j : V \to \mathrm{Fin}\,N$. -/
def edgeEval {k N : ℕ} {V E : Type*} (T : StarTestHypergraph k V E)
    (M : (Fin (2 * k) → Fin N) → ℂ) (j : V → Fin N) (e : E) : ℂ :=
  if T.adj e then star (M (j ∘ entryTuple T e)) else M (j ∘ entryTuple T e)

@[simp] theorem edgeEval_false {k N : ℕ} {V E : Type*} (T : StarTestHypergraph k V E)
    (M : (Fin (2 * k) → Fin N) → ℂ) (j : V → Fin N) (e : E) (h : T.adj e = false) :
    edgeEval T M j e = M (j ∘ entryTuple T e) := by rw [edgeEval]; simp [h]

@[simp] theorem edgeEval_true {k N : ℕ} {V E : Type*} (T : StarTestHypergraph k V E)
    (M : (Fin (2 * k) → Fin N) → ℂ) (j : V → Fin N) (e : E) (h : T.adj e = true) :
    edgeEval T M j e = star (M (j ∘ entryTuple T e)) := by rw [edgeEval]; simp [h]

/-- Unnormalized trace $\mathrm{Tr}[T(M_N)]$. -/
def hypergraphTrace {k N : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : (Fin (2 * k) → Fin N) → ℂ) : ℂ :=
  ∑ j : V → Fin N, ∏ e : E, edgeEval T M j e

/-- Unnormalized injective trace $\mathrm{Tr}^0[T(M_N)]$. -/
def hypergraphInjTrace {k N : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : (Fin (2 * k) → Fin N) → ℂ) : ℂ :=
  ∑ j : {j : V → Fin N // Function.Injective j}, ∏ e : E, edgeEval T M j.1 e

theorem hypergraphInjTrace_def {k N : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (T : StarTestHypergraph k V E) (M : (Fin (2 * k) → Fin N) → ℂ) :
    hypergraphInjTrace T M =
      ∑ j : {j : V → Fin N // Function.Injective j}, ∏ e : E, edgeEval T M j.1 e := by
  rw [hypergraphInjTrace]

/-- Quotient $^*$-test hypergraph $T^\pi$ identifying vertices in each block of $\pi$. -/
def StarTestHypergraph.quotient {k : ℕ} {V E : Type*} [Fintype V] [DecidableEq V]
    (T : StarTestHypergraph k V E) (π : Finpartition (Finset.univ : Finset V)) :
    StarTestHypergraph k π.parts E where
  input e r := ⟨π.part (T.input e r), π.part_mem.2 (Finset.mem_univ _)⟩
  output e r := ⟨π.part (T.output e r), π.part_mem.2 (Finset.mem_univ _)⟩
  perm := T.perm
  adj := T.adj

section QuotientSimp
variable {k : ℕ} {V E : Type*} [Fintype V] [DecidableEq V]
  (T : StarTestHypergraph k V E) (π : Finpartition (Finset.univ : Finset V))

@[simp] theorem quotient_input (e : E) (r : Fin k) :
    (T.quotient π).input e r = ⟨π.part (T.input e r), π.part_mem.2 (mem_univ _)⟩ := by
  rw [StarTestHypergraph.quotient]

@[simp] theorem quotient_output (e : E) (r : Fin k) :
    (T.quotient π).output e r = ⟨π.part (T.output e r), π.part_mem.2 (mem_univ _)⟩ := by
  rw [StarTestHypergraph.quotient]

@[simp] theorem quotient_perm : (T.quotient π).perm = T.perm := by
  rw [StarTestHypergraph.quotient]

@[simp] theorem quotient_adj : (T.quotient π).adj = T.adj := by
  rw [StarTestHypergraph.quotient]

@[simp] theorem entryTuple_quotient (e : E) :
    entryTuple (T.quotient π) e =
      (fun v ↦ ⟨π.part v, π.part_mem.2 (mem_univ _)⟩) ∘ entryTuple T e := funext fun r ↦ by
  rw [entryTuple_eq_joinIdx, entryTuple_eq_joinIdx, quotient_adj, quotient_perm,
    ← Function.comp_assoc, comp_joinIdx]; rfl
end QuotientSimp

/-- Closed cyclic strip $^*$-test hypergraph $T_\sigma^\varepsilon$. -/
def stripHypergraph (k L : ℕ) [NeZero L] (σ : Fin L → Equiv.Perm (Fin (2 * k)))
    (ε : Fin L → Bool) : StarTestHypergraph k (Fin k × Fin L) (Fin L) where
  output ℓ r := (r, ℓ)
  input ℓ r := (r, ⟨(ℓ.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)
  perm := σ
  adj := ε

section StripSimp
variable (k L : ℕ) [NeZero L] (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)

@[simp] theorem stripHypergraph_output (ℓ : Fin L) (r : Fin k) :
    (stripHypergraph k L σ ε).output ℓ r = (r, ℓ) := by rw [stripHypergraph]

@[simp] theorem stripHypergraph_input (ℓ : Fin L) (r : Fin k) :
    (stripHypergraph k L σ ε).input ℓ r =
      (r, ⟨(ℓ.val + 1) % L, Nat.mod_lt _ (NeZero.pos L)⟩) := by rw [stripHypergraph]

@[simp] theorem stripHypergraph_perm : (stripHypergraph k L σ ε).perm = σ := by
  rw [stripHypergraph]

@[simp] theorem stripHypergraph_adj : (stripHypergraph k L σ ε).adj = ε := by
  rw [stripHypergraph]
end StripSimp

/-- Number of injective labelings $V \to \mathrm{Fin}\,N$ equals $N^{\underline{|V|}}$. -/
theorem card_injective_fun (V : Type*) [Fintype V] [DecidableEq V] (N : ℕ) :
    Fintype.card {j : V → Fin N // Function.Injective j} =
      Nat.descFactorial N (Fintype.card V) := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding V (Fin N)),
    Fintype.card_embedding_eq, Fintype.card_fin]

/-- Kernel partition of a finite type induced by a function `j : V → W`. -/
def kerPart {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W] (j : V → W) :
    Finpartition (Finset.univ : Finset V) :=
  @Finpartition.ofSetoid V _ _ (Setoid.ker j) (fun x y ↦ inferInstanceAs (Decidable (j x = j y)))

theorem mem_part_kerPart_iff {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (j : V → W) (x y : V) : y ∈ (kerPart j).part x ↔ j x = j y := by
  let _ : DecidableRel (Setoid.ker j).r := fun a b ↦ inferInstanceAs (Decidable (j a = j b))
  exact Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker j)

theorem card_parts_kerPart {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (j : V → W) : (kerPart j).parts.card = (Finset.univ.image j).card := by
  refine Finset.card_bij (fun B hB ↦ j ((kerPart j).nonempty_of_mem_parts hB).choose)
    (fun _ _ ↦ Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
    (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_) (fun w hw ↦ ?_)
  · have hker : _ ∈ (kerPart j).part _ := (mem_part_kerPart_iff j _ _).2 hEq
    rw [(kerPart j).part_eq_of_mem hB₁ ((kerPart j).nonempty_of_mem_parts hB₁).choose_spec] at hker
    exact (kerPart j).eq_of_mem_parts hB₁ hB₂ hker
      ((kerPart j).nonempty_of_mem_parts hB₂).choose_spec
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    have hm := (kerPart j).part_mem.2 (Finset.mem_univ v)
    exact ⟨(kerPart j).part v, hm,
      ((mem_part_kerPart_iff j v _).1 (((kerPart j).nonempty_of_mem_parts hm).choose_spec)).symm⟩

private noncomputable def kernelFiberEquiv {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (π : Finpartition (Finset.univ : Finset V)) :
    {j : V → Fin N // kerPart j = π} ≃ {j' : π.parts → Fin N // Function.Injective j'} where
  toFun j := ⟨fun B ↦ j.1 (π.nonempty_of_mem_parts B.2).choose, fun B₁ B₂ hB ↦ by
    have hker : _ ∈ (kerPart j.1).part _ := (mem_part_kerPart_iff j.1 _ _).2 hB
    rw [j.2, π.part_eq_of_mem B₁.2 (π.nonempty_of_mem_parts B₁.2).choose_spec] at hker
    exact Subtype.ext (π.eq_of_mem_parts B₁.2 B₂.2 hker (π.nonempty_of_mem_parts B₂.2).choose_spec)⟩
  invFun j' := ⟨fun v ↦ j'.1 ⟨π.part v, π.part_mem.2 (mem_univ v)⟩, by
    apply Finpartition.ext_of_part; intro v _; ext w
    rw [mem_part_kerPart_iff, j'.2.eq_iff, Subtype.mk.injEq, eq_comm,
      ← π.mem_part_iff_part_eq_part (mem_univ w) (mem_univ v)]⟩
  left_inv j := Subtype.ext <| funext fun v ↦ by
    have hm := π.part_mem.2 (mem_univ v)
    have hker : (π.nonempty_of_mem_parts hm).choose ∈ (kerPart j.1).part v := by
      rw [j.2]; exact (π.nonempty_of_mem_parts hm).choose_spec
    exact ((mem_part_kerPart_iff j.1 v _).1 hker).symm
  right_inv j' := Subtype.ext <| funext fun B ↦
    congrArg j'.1 (Subtype.ext (π.part_eq_of_mem B.2 (π.nonempty_of_mem_parts B.2).choose_spec))

/-- Trace-to-injective-trace decomposition:
$\mathrm{Tr}[T(M_N)] = \sum_{\pi \in \mathcal{P}(V)} \mathrm{Tr}^0[T^\pi(M_N)]$. -/
theorem hypergraphTrace_eq_sum_quotient {k N : ℕ} {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (T : StarTestHypergraph k V E) (M : (Fin (2 * k) → Fin N) → ℂ) :
    hypergraphTrace T M =
      ∑ π : Finpartition (Finset.univ : Finset V), hypergraphInjTrace (T.quotient π) M := by
  classical
  rw [hypergraphTrace, ← Finset.sum_fiberwise (Finset.univ : Finset (V → Fin N)) kerPart]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [hypergraphInjTrace, Finset.sum_subtype _
    (p := fun j : V → Fin N ↦ kerPart j = π) fun _ ↦ by simp]
  refine Fintype.sum_equiv (kernelFiberEquiv π) _ _ fun j ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [edgeEval, quotient_adj, entryTuple_quotient]
  have hcomp : j.1 ∘ entryTuple T e = (kernelFiberEquiv π j).1 ∘
      ((fun v ↦ ⟨π.part v, π.part_mem.2 (mem_univ _)⟩) ∘ entryTuple T e) := funext fun r ↦ by
    have hm := π.part_mem.2 (mem_univ (entryTuple T e r))
    have hker : (π.nonempty_of_mem_parts hm).choose ∈ (kerPart j.1).part (entryTuple T e r) := by
      rw [j.2]; exact (π.nonempty_of_mem_parts hm).choose_spec
    exact (mem_part_kerPart_iff j.1 _ _).1 hker
  rw [hcomp]

private lemma list_ofFn_matrix_prod_apply {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (n : ℕ) (B : Fin (n + 1) → Matrix α α ℂ) (x y : α),
      (List.ofFn B).prod x y =
        ∑ h : Fin n → α, ∏ ℓ : Fin (n + 1),
          B ℓ (if h0 : ℓ.val = 0 then x else h ⟨ℓ.val - 1, by omega⟩)
            (if hlast : ℓ.val = n then y else h ⟨ℓ.val, by omega⟩) := by
  intro n; induction n with
  | zero =>
    intro B x y
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [Fintype.sum_eq_single Fin.elim0 (fun g hg ↦ absurd (funext fun i ↦ Fin.elim0 i) hg),
      Fin.prod_univ_one]
    simp
  | succ m ih =>
    intro B x y
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have hsub : ∀ z : α, (List.ofFn fun i : Fin (m + 1) ↦ B i.succ).prod z y =
        ∑ h : Fin m → α, ∏ ℓ : Fin (m + 1),
          (B ∘ Fin.succ) ℓ (if h0 : ℓ.val = 0 then z else h ⟨ℓ.val - 1, by omega⟩)
            (if hlast : ℓ.val = m then y else h ⟨ℓ.val, by omega⟩) :=
      fun z ↦ ih (B ∘ Fin.succ) z y
    simp_rw [hsub, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
      { toFun p := Fin.cons p.1 p.2
        invFun h := (h 0, h ∘ Fin.succ)
        left_inv p := Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv h := funext (Fin.cases rfl fun _ ↦ rfl) }
    refine Fintype.sum_equiv e _ _ fun ⟨z, h⟩ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    refine congrArg₂ ((· * ·) : ℂ → ℂ → ℂ) ?_ (Finset.prod_congr rfl fun t _ ↦ ?_)
    · simp [e]
    · simp only [Function.comp_apply]
      have ha : (if h0 : t.val = 0 then z else h ⟨t.val - 1, by omega⟩) =
          if h0 : t.succ.val = 0 then x else (e (z, h)) ⟨t.succ.val - 1, by omega⟩ := by
        rcases t with ⟨_ | r, hr⟩
        · simp [e]
        · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, e, Equiv.coe_fn_mk]
          change h (⟨r, by omega⟩ : Fin m) = (Fin.cons z h : Fin (m + 1) → α)
            (Fin.succ (⟨r, by omega⟩ : Fin m))
          rw [Fin.cons_succ]
      have hb : (if hlast : t.val = m then y else h ⟨t.val, by omega⟩) =
          if hlast : t.succ.val = m + 1 then y else (e (z, h)) ⟨t.succ.val, by omega⟩ := by
        by_cases hm : t.val = m
        · simp [hm, Fin.val_succ]
        · simp only [hm, ↓reduceDIte, Fin.val_succ, Nat.add_right_cancel_iff, e, Equiv.coe_fn_mk]
          change h (⟨t.val, by omega⟩ : Fin m) = (Fin.cons z h : Fin (m + 1) → α)
            (Fin.succ (⟨t.val, by omega⟩ : Fin m))
          rw [Fin.cons_succ]
      rw [ha, hb]

/-- Matrix trace of an `L`-fold product of tensor flattenings (and their adjoints) equals the
hypergraph trace of `stripHypergraph k L σ ε` (`\eqref{StarMomentGraph}`). -/
theorem trace_prod_flattening_eq_hypergraphTrace {N k L : ℕ} [NeZero L]
    (M : (Fin (2 * k) → Fin N) → ℂ) (σ : Fin L → Equiv.Perm (Fin (2 * k)))
    (ε : Fin L → Bool) :
    (List.ofFn fun ℓ : Fin L ↦
        if ε ℓ then (flattening M (σ ℓ))ᴴ else flattening M (σ ℓ)).prod.trace =
      hypergraphTrace (stripHypergraph k L σ ε) M := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  subst hn
  let B : Fin (n + 1) → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
    fun ℓ ↦ if ε ℓ then (flattening M (σ ℓ))ᴴ else flattening M (σ ℓ)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  change ∑ i, (List.ofFn B).prod i i = _
  simp_rw [list_ofFn_matrix_prod_apply n B]
  rw [← Fintype.sum_prod_type']
  let e₁ : (Fin k → Fin N) × (Fin n → (Fin k → Fin N)) ≃ (Fin (n + 1) → Fin k → Fin N) :=
    { toFun p := Fin.cons p.1 p.2
      invFun f := (f 0, f ∘ Fin.succ)
      left_inv p := Prod.ext rfl (funext fun _ ↦ rfl)
      right_inv f := funext (Fin.cases rfl fun _ ↦ rfl) }
  let e₂ : (Fin (n + 1) → Fin k → Fin N) ≃ (Fin k × Fin (n + 1) → Fin N) :=
    { toFun f p := f p.2 p.1
      invFun j ℓ r := j (r, ℓ)
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [hypergraphTrace]
  refine Fintype.sum_equiv (e₁.trans e₂) _ _ fun ⟨x, h⟩ ↦ Finset.prod_congr rfl fun ℓ _ ↦ ?_
  set f : Fin (n + 1) → Fin k → Fin N := e₁ (x, h)
  have hf_left : (if h0 : ℓ.val = 0 then x else h ⟨ℓ.val - 1, by omega⟩) = f ℓ := by
    rcases ℓ with ⟨_ | m, hm⟩
    · rfl
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      dsimp only [f, e₁]; rw [Equiv.coe_fn_mk]
      change h (⟨m, by omega⟩ : Fin n) = (Fin.cons x h : Fin (n + 1) → Fin k → Fin N)
        (Fin.succ (⟨m, by omega⟩ : Fin n))
      rw [Fin.cons_succ]
  have hf_right : (if hlast : ℓ.val = n then x else h ⟨ℓ.val, by omega⟩) =
      f ⟨(ℓ.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    by_cases hlast : ℓ.val = n
    · simp [hlast, f, e₁]
    · have hlt : ℓ.val + 1 < n + 1 := by omega
      have hs : (⟨(ℓ.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
          Fin.succ ⟨ℓ.val, by omega⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
      simp only [hlast, ↓reduceDIte]
      rw [hs]; dsimp only [f, e₁]; rw [Equiv.coe_fn_mk, Fin.cons_succ]
  rw [hf_left, hf_right]
  have hout : (e₁.trans e₂) (x, h) ∘ (stripHypergraph k n.succ σ ε).output ℓ = f ℓ :=
    funext fun r ↦ rfl
  have hin : (e₁.trans e₂) (x, h) ∘ (stripHypergraph k n.succ σ ε).input ℓ =
      f ⟨(ℓ.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :=
    funext fun r ↦ rfl
  rw [edgeEval, stripHypergraph_adj, entryTuple_eq_joinIdx, stripHypergraph_adj,
    stripHypergraph_perm, ← Function.comp_assoc, comp_joinIdx, hout, hin]
  dsimp only [B]; cases hε : ε ℓ
  · simp [flattening_apply]
  · simp only [↓reduceIte, Matrix.conjTranspose_apply, flattening_apply, RCLike.star_def,
      Equiv.Perm.coe_mul]
    rw [← Function.comp_assoc (joinIdx _ _), joinIdx_comp_swapPerm]

/-- Normalized expected trace of a flattening product decomposes into injective traces
(`\eqref{StarMomentGraph}` + `\label{Lem:InjTrace1}`):
$\Phi_N(\prod_\ell M_{N,\sigma_\ell}^{\varepsilon_\ell}) =
\sum_{\pi} \mathbb{E}[N^{-k} \mathrm{Tr}^0[T^\pi(M_N)]]$. -/
theorem normTrace_prod_flattening_eq_sum_injTrace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N k L : ℕ) [NeZero L]
    (M : Ω → (Fin (2 * k) → Fin N) → ℂ)
    (σ : Fin L → Equiv.Perm (Fin (2 * k))) (ε : Fin L → Bool)
    (hint : ∀ π : Finpartition (Finset.univ : Finset (Fin k × Fin L)),
      Integrable (fun ω ↦ hypergraphInjTrace ((stripHypergraph k L σ ε).quotient π) (M ω)) μ) :
    phiN μ N k (fun ω ↦
        (List.ofFn fun ℓ : Fin L ↦
          if ε ℓ then (flattening (M ω) (σ ℓ))ᴴ else flattening (M ω) (σ ℓ)).prod) =
      ∑ π : Finpartition (Finset.univ : Finset (Fin k × Fin L)),
        ((N : ℂ) ^ k)⁻¹ *
          ∫ ω, hypergraphInjTrace ((stripHypergraph k L σ ε).quotient π) (M ω) ∂μ := by
  rw [phiN_def]
  simp_rw [normTrace_def, trace_prod_flattening_eq_hypergraphTrace,
    hypergraphTrace_eq_sum_quotient (stripHypergraph k L σ ε), Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun π _ ↦ (hint π).const_mul _]
  exact Finset.sum_congr rfl fun π _ ↦ integral_const_mul _ _

end HyperTestGraph

section DependenceAndSkeleton

/-- Undirected vertex support $\{v_1, \dots, v_{2k}\}$ of hyperedge $e$ in $T$. -/
def edgeSupport {k : ℕ} {V E : Type*} [DecidableEq V] (T : StarTestHypergraph k V E) (e : E) :
    Finset V := Finset.univ.image (entryTuple T e)

theorem edgeSupport_def {k : ℕ} {V E : Type*} [DecidableEq V] (T : StarTestHypergraph k V E)
    (e : E) : edgeSupport T e = Finset.univ.image (entryTuple T e) := by
  rw [edgeSupport]

/-- The support of hyperedge $e$ is the union of its output and input vertex sets. -/
theorem edgeSupport_eq_image_output_union_input {k : ℕ} {V E : Type*} [DecidableEq V]
    (T : StarTestHypergraph k V E) (e : E) :
    edgeSupport T e = Finset.univ.image (T.output e) ∪ Finset.univ.image (T.input e) := by
  ext v; simp only [edgeSupport, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hr; rw [entryTuple_eq_joinIdx, Function.comp_apply]
    set s := ((if T.adj e then swapPerm k else 1) * T.perm e) r
    by_cases hs : s.val < k
    · exact Or.inl ⟨⟨s.val, hs⟩, (joinIdx_fin_lt _ _ hs).symm⟩
    · exact Or.inr ⟨⟨s.val - k, by omega⟩, (joinIdx_fin_ge _ _ (Nat.not_lt.mp hs)).symm⟩
  · rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨((if T.adj e then swapPerm k else 1) * T.perm e)⁻¹ ⟨i.val, by omega⟩, ?_⟩
      simp [entryTuple_eq_joinIdx, i.isLt]
    · refine ⟨((if T.adj e then swapPerm k else 1) * T.perm e)⁻¹ ⟨i.val + k, by omega⟩, ?_⟩
      simp [entryTuple_eq_joinIdx, i.isLt]

section FiniteEdges
variable {k : ℕ} {V E : Type*} [Fintype E] [DecidableEq V] (T : StarTestHypergraph k V E)

/-- Set of dependence classes $\hat{E}^\pi$. -/
def depClasses : Finset (Fin (2 * k) → V) := Finset.univ.image (entryTuple T)

@[simp] theorem mem_depClasses_iff (c : Fin (2 * k) → V) :
    c ∈ depClasses T ↔ ∃ e : E, entryTuple T e = c := by simp [depClasses]

/-- Set of hyperedges belonging to the dependence class $c \in \hat{E}$. -/
def depClassEdges (c : Fin (2 * k) → V) : Finset E :=
  Finset.univ.filter (fun e ↦ entryTuple T e = c)

@[simp] theorem mem_depClassEdges_iff (c : Fin (2 * k) → V) (e : E) :
    e ∈ depClassEdges T c ↔ entryTuple T e = c := by simp [depClassEdges]

/-- Multiplicity $m(\hat{e})$ of non-adjoint ($\varepsilon = 1$) edges in dependence class `c`. -/
def depClassPosCount (c : Fin (2 * k) → V) : ℕ :=
  ((depClassEdges T c).filter (fun e ↦ T.adj e = false)).card

theorem depClassPosCount_def (c : Fin (2 * k) → V) :
    depClassPosCount T c = ((depClassEdges T c).filter (fun e ↦ T.adj e = false)).card := by
  rw [depClassPosCount]

/-- Multiplicity $n(\hat{e})$ of adjoint ($\varepsilon = *$) edges in dependence class `c`. -/
def depClassNegCount (c : Fin (2 * k) → V) : ℕ :=
  ((depClassEdges T c).filter (fun e ↦ T.adj e = true)).card

theorem depClassNegCount_def (c : Fin (2 * k) → V) :
    depClassNegCount T c = ((depClassEdges T c).filter (fun e ↦ T.adj e = true)).card := by
  rw [depClassNegCount]

theorem depClassPosCount_add_depClassNegCount (c : Fin (2 * k) → V) :
    depClassPosCount T c + depClassNegCount T c = (depClassEdges T c).card := by
  simpa [depClassPosCount, depClassNegCount] using
    Finset.card_filter_add_card_filter_not (s := depClassEdges T c) (fun e ↦ T.adj e = false)

/-- Set of skeleton hyperedges $\bar{E}$ of $T$. -/
def skeletonEdges : Finset (Finset V) := Finset.univ.image (edgeSupport T)

theorem skeletonEdges_def : skeletonEdges T = Finset.univ.image (edgeSupport T) := by
  rw [skeletonEdges]

private lemma skeletonEdges_eq_image_depClasses :
    skeletonEdges T = (depClasses T).image (fun c : Fin (2 * k) → V ↦ Finset.univ.image c) := by
  rw [skeletonEdges, depClasses, Finset.image_image]; rfl

/-- $|\bar{E}| \le |\hat{E}|$. -/
theorem card_skeletonEdges_le_card_depClasses : (skeletonEdges T).card ≤ (depClasses T).card := by
  rw [skeletonEdges_eq_image_depClasses]; exact Finset.card_image_le

/-- Equality $|\bar{E}| = |\hat{E}|$ holds iff equal vertex supports imply equal entry tuples. -/
theorem card_skeletonEdges_eq_card_depClasses_iff :
    (skeletonEdges T).card = (depClasses T).card ↔
      ∀ e₁ e₂ : E, edgeSupport T e₁ = edgeSupport T e₂ → entryTuple T e₁ = entryTuple T e₂ := by
  rw [skeletonEdges_eq_image_depClasses, Finset.card_image_iff]
  exact ⟨fun hinj e₁ e₂ h ↦
      hinj ((mem_depClasses_iff T _).2 ⟨e₁, rfl⟩) ((mem_depClasses_iff T _).2 ⟨e₂, rfl⟩) h,
    fun h c₁ hc₁ c₂ hc₂ heq ↦ by
      obtain ⟨e₁, rfl⟩ := (mem_depClasses_iff T c₁).1 hc₁
      obtain ⟨e₂, rfl⟩ := (mem_depClasses_iff T c₂).1 hc₂; exact h e₁ e₂ heq⟩

/-- Partition of the edge set $E$ induced by the dependence classes of $T$. -/
def inducedEdgePartition [DecidableEq E] : Finpartition (Finset.univ : Finset E) :=
  kerPart (entryTuple T)

@[simp] theorem mem_part_inducedEdgePartition_iff [DecidableEq E] (e₁ e₂ : E) :
    e₂ ∈ (inducedEdgePartition T).part e₁ ↔ entryTuple T e₁ = entryTuple T e₂ :=
  mem_part_kerPart_iff (entryTuple T) e₁ e₂

theorem parts_inducedEdgePartition [DecidableEq E] :
    (inducedEdgePartition T).parts = (depClasses T).image (depClassEdges T) := by
  ext B; rw [Finset.mem_image]
  refine ⟨fun hB ↦ ?_, fun ⟨c, hc, hBc⟩ ↦ ?_⟩
  · obtain ⟨e, he⟩ := (inducedEdgePartition T).nonempty_of_mem_parts hB
    refine ⟨entryTuple T e, (mem_depClasses_iff T _).2 ⟨e, rfl⟩, Finset.ext fun x ↦ ?_⟩
    rw [mem_depClassEdges_iff, ← (inducedEdgePartition T).part_eq_of_mem hB he,
      mem_part_inducedEdgePartition_iff, eq_comm]
  · subst hBc; obtain ⟨e, rfl⟩ := (mem_depClasses_iff T c).1 hc
    have hp : depClassEdges T (entryTuple T e) = (inducedEdgePartition T).part e :=
      Finset.ext fun x ↦ by rw [mem_depClassEdges_iff, mem_part_inducedEdgePartition_iff, eq_comm]
    rw [hp]; exact (inducedEdgePartition T).part_mem.2 (Finset.mem_univ e)

theorem card_parts_inducedEdgePartition [DecidableEq E] :
    (inducedEdgePartition T).parts.card = (depClasses T).card := by
  rw [inducedEdgePartition, card_parts_kerPart, depClasses]

theorem isPairing_inducedEdgePartition_iff [DecidableEq E] :
    (inducedEdgePartition T).IsPairing ↔ ∀ c ∈ depClasses T, (depClassEdges T c).card = 2 := by
  rw [Finpartition.isPairing_iff, parts_inducedEdgePartition]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end FiniteEdges

end DependenceAndSkeleton

end Papers.arxiv_2307_11439
