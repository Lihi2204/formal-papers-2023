module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. R. Kschischang, F. Manganiello, A.
   Ravagnani, K. Savary, "External Codes for Multiple Unicast Networks via Interference
   Alignment", arXiv:2309.04431 (v1), https://arxiv.org/abs/2309.04431. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04431.NetworkModel

/-!
# `q`-ary Linear Multiple Unicast Channels (`q`-LMUCs) and General Realizations

This module formalizes the second part of Section 2 of
F. R. Kschischang, F. Manganiello, A. Ravagnani, and K. Savary, *External Codes for Multiple
Unicast Networks via Interference Alignment* (`arXiv:2309.04431v1`), building on `LMUC` and
`actMatrix`/`channelOutput` from `Papers.arxiv_2309_04431.Defs`:

1. **Multi-shot channel linearity and Equation (1)** (`LMUC.actMatrix_*`,
   `LMUC.channelOutput_eq_sum`, `LMUC.channelOutput_eq_self_add_sum_ne`):
   the `m`-shot channel input-output law `y_i = x_i F_{i,i} + ∑_{j ≠ i} x_j F_{j,i}`.
2. **General network realization (Remark 7)** (`LMUC.realizeNetwork`, `LMUC.realizeNetworkCode`,
   `LMUC.realizeNetworkCode_induces`, `LMUC.exists_networkCode_induces`): every
   `q`-LMUC `ℒ` is induced by a multiple unicast network and a linear network code over `𝔽_q`.
3. **Channel instances for Examples 25 and 26** (`example25LMUC`, `example26LMUC`). (Their
explicit graph realizations and Example 8 live in
   `Papers.arxiv_2309_04431.ExampleNetworks`.)
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators
open scoped Papers.arxiv_2309_04431

/-! ### 1. Multi-Shot Channel Action and Equation (1) -/

namespace LMUC

section ModuleAction

variable {Fq : Type*} (L : LMUC Fq) [CommSemiring Fq]
  {E : Type*} [AddCommMonoid E] [Module Fq E]

@[simp]
theorem actMatrix_zero {A B : Type*} [Fintype A] (M : Matrix A B Fq) :
    actMatrix (0 : A → E) M = 0 := by
  ext b
  simp [actMatrix_apply]

@[simp]
theorem actMatrix_add {A B : Type*} [Fintype A] (u v : A → E) (M : Matrix A B Fq) :
    actMatrix (u + v) M = actMatrix u M + actMatrix v M := by
  ext b
  simp [actMatrix_apply, smul_add, Finset.sum_add_distrib]

@[simp]
theorem actMatrix_smul {R : Type*} [Semiring R] [Module R E] [SMulCommClass Fq R E]
    {A B : Type*} [Fintype A] (r : R) (v : A → E) (M : Matrix A B Fq) :
    actMatrix (r • v) M = r • actMatrix v M := by
  ext b
  simp only [actMatrix_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact smul_comm (M a b) r (v a)

/-- Over any commutative `Fq`-algebra `K` (such as `𝔽_{q^m}`), `actMatrix v M` coincides with
row-vector multiplication `v ᵥ* M.map (algebraMap Fq K)`. -/
theorem actMatrix_eq_vecMul {K : Type*} [CommSemiring K] [Algebra Fq K]
    {A B : Type*} [Fintype A] (v : A → K) (M : Matrix A B Fq) :
    actMatrix v M = v ᵥ* M.map (algebraMap Fq K) := by
  ext b
  simp only [actMatrix_apply, vecMul, dotProduct, Matrix.map_apply, Algebra.smul_def, mul_comm]

/-- Any `Fq`-linear map `φ : E →ₗ[Fq] E'` commutes coordinatewise with `actMatrix`. -/
theorem comp_actMatrix {E' : Type*} [AddCommMonoid E'] [Module Fq E']
    (φ : E →ₗ[Fq] E') {A B : Type*} [Fintype A] (v : A → E) (M : Matrix A B Fq) :
    φ ∘ actMatrix v M = actMatrix (φ ∘ v) M := by
  ext b
  simp [actMatrix_apply, map_sum, map_smul]

/-- Terminal `T_i`'s output is the sum over all sources `j` of `x_j F_{j,i}`. -/
theorem channelOutput_eq_sum (x : ∀ j : Fin L.n, Fin (L.s j) → E) (i : Fin L.n) :
    L.channelOutput x i = ∑ j : Fin L.n, actMatrix (x j) (L.block j i) := by
  ext b
  simp only [channelOutput_def, proj_apply, fullChannelOutput_def, actMatrix_apply,
    joinInput_apply, block_apply, Finset.sum_apply, Fintype.sum_sigma]

/-- **Equation (1) (`\label{e:model}`, `FFAK.tex:419-421`)**: in `m` uses of the channel, when each
source `S_j` emits `x_j ∈ 𝔽_{q^m}^{s_j}`, terminal `T_i` receives
`y_i = x_i F_{i,i} + ∑_{j ≠ i} x_j F_{j,i}`. -/
theorem channelOutput_eq_self_add_sum_ne (x : ∀ j : Fin L.n, Fin (L.s j) → E) (i : Fin L.n) :
    L.channelOutput x i =
      actMatrix (x i) (L.block i i) +
        ∑ j ∈ Finset.univ.erase i, actMatrix (x j) (L.block j i) := by
  rw [L.channelOutput_eq_sum]
  exact (Finset.add_sum_erase Finset.univ (fun j ↦ actMatrix (x j) (L.block j i))
    (Finset.mem_univ i)).symm

end ModuleAction

/-! ### 2. Remark 7: General Network Realization of Any `q`-LMUC -/

section Realization

variable {Fq : Type*}

/-- Vertices of the canonical 3-layer multiple unicast network realizing an `LMUC`:
`Sum.inl i` is source `S_i`, `Sum.inr (Sum.inl ())` is the intermediate router vertex, and
`Sum.inr (Sum.inr j)` is terminal `T_j`. -/
abbrev RealizeVertex (L : LMUC Fq) : Type :=
  Fin L.n ⊕ Unit ⊕ Fin L.n

/-- Directed edges of the canonical multiple unicast network realizing an `LMUC`:
`Sum.inl ⟨i, a⟩` is the `a`-th outgoing edge from source `S_i` into the intermediate router vertex,
and `Sum.inr ⟨j, c⟩` is the `c`-th incoming edge into terminal `T_j` from the intermediate router
vertex. -/
abbrev RealizeEdge (L : LMUC Fq) : Type :=
  (Σ i : Fin L.n, Fin (L.s i)) ⊕ (Σ j : Fin L.n, Fin (L.t j))

/-- Source map of `L.RealizeEdge`. -/
@[expose] def realizeSrc (L : LMUC Fq) : L.RealizeEdge → L.RealizeVertex
  | Sum.inl ⟨i, _⟩ => Sum.inl i
  | Sum.inr _ => Sum.inr (Sum.inl ())

/-- Target map of `L.RealizeEdge`. -/
@[expose] def realizeDst (L : LMUC Fq) : L.RealizeEdge → L.RealizeVertex
  | Sum.inl _ => Sum.inr (Sum.inl ())
  | Sum.inr ⟨j, _⟩ => Sum.inr (Sum.inr j)

/-- Topological level map on `L.RealizeVertex` (`0` on sources, `1` on the router, `2` on
terminals). -/
@[expose] def realizeTopOrder (L : LMUC Fq) : L.RealizeVertex → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr _) => 2

/-- Linearly ordered edge list of `L.RealizeEdge`. -/
@[expose] def realizeEdges (L : LMUC Fq) : List L.RealizeEdge :=
  ((List.finRange L.n).flatMap fun i ↦
    (List.finRange (L.s i)).map fun a ↦ Sum.inl ⟨i, a⟩) ++
  ((List.finRange L.n).flatMap fun j ↦
    (List.finRange (L.t j)).map fun c ↦ Sum.inr ⟨j, c⟩)

private theorem nodup_flatMap_sigma {n : ℕ} (k : Fin n → ℕ) {E : Type*}
    (f : (Σ i : Fin n, Fin (k i)) → E) (hf : Function.Injective f) :
    ((List.finRange n).flatMap fun i ↦
      (List.finRange (k i)).map fun a ↦ f ⟨i, a⟩).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_finRange (k i)).map fun a₁ a₂ h ↦ ?_, ?_⟩
  · exact Sigma.mk.inj_iff.mp (hf h) |>.2 |> eq_of_heq
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
    intro x hx₁ hx₂
    rw [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨a₁, _, rfl⟩
    rcases hx₂ with ⟨a₂, _, hEq⟩
    exact hne (Sigma.mk.inj_iff.mp (hf hEq)).1.symm

private theorem filter_flatMap_eq_nil {n : ℕ} (k : Fin n → ℕ) {E : Type*}
    (f : (Σ i : Fin n, Fin (k i)) → E) (p : E → Bool)
    (l : List (Fin n)) (hp : ∀ i ∈ l, ∀ a : Fin (k i), p (f ⟨i, a⟩) = false) :
    ((l.flatMap fun i ↦ (List.finRange (k i)).map fun a ↦ f ⟨i, a⟩).filter p) = [] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.filter_append, ih (fun i' hi' ↦ hp i' (List.mem_cons_of_mem i hi'))]
    rw [List.append_nil, List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    simp [hp i List.mem_cons_self a]

private theorem filter_flatMap_eq_map {n : ℕ} (k : Fin n → ℕ) {E : Type*}
    (f : (Σ i : Fin n, Fin (k i)) → E) (p : E → Bool) (i₀ : Fin n)
    (hp : ∀ (i : Fin n) (a : Fin (k i)), p (f ⟨i, a⟩) = decide (i = i₀))
    (l : List (Fin n)) (hnodup : l.Nodup) (hmem : i₀ ∈ l) :
    ((l.flatMap fun i ↦ (List.finRange (k i)).map fun a ↦ f ⟨i, a⟩).filter p) =
      (List.finRange (k i₀)).map fun a ↦ f ⟨i₀, a⟩ := by
  induction l with
  | nil => cases hmem
  | cons i l ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.flatMap_cons, List.filter_append]
    by_cases hi : i = i₀
    · subst hi
      have hnil : ((l.flatMap fun i' ↦ (List.finRange (k i')).map fun a ↦ f ⟨i', a⟩).filter p) =
          [] := by
        refine filter_flatMap_eq_nil k f p l fun i' hi' a ↦ ?_
        rw [hp, decide_eq_false_iff_not]
        exact fun hEq ↦ hnodup.1 (hEq ▸ hi')
      rw [hnil, List.append_nil, List.filter_map]
      have htrue : p ∘ (fun a : Fin (k i) ↦ f ⟨i, a⟩) = fun _ ↦ true := by
        ext a
        simp [hp]
      rw [htrue, List.filter_true]
    · have hmem' : i₀ ∈ l := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact False.elim (hi rfl)
        · exact h
      have hhead : (((List.finRange (k i)).map fun a ↦ f ⟨i, a⟩).filter p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨a, _, rfl⟩
        simp [hp, hi]
      rw [hhead, List.nil_append, ih hnodup.2 hmem']

/-- **Remark 7 (`\label{rem7}`, `FFAK.tex:432-435`)**: Canonical multiple unicast network realizing
any `q`-LMUC `ℒ = (n, s, t, F)`. -/
abbrev realizeNetwork (L : LMUC Fq) :
    MultipleUnicastNetwork L.RealizeVertex L.RealizeEdge where
  graph := ⟨L.realizeSrc, L.realizeDst⟩
  acyclic := isAcyclic_of_topOrder _ L.realizeTopOrder fun e ↦ by
    rcases e with ⟨i, a⟩ | ⟨j, c⟩ <;> simp [realizeTopOrder, realizeSrc, realizeDst]
  edges := L.realizeEdges
  edges_nodup := by
    rw [realizeEdges, List.nodup_append]
    refine ⟨nodup_flatMap_sigma L.s Sum.inl Sum.inl_injective,
      nodup_flatMap_sigma L.t Sum.inr Sum.inr_injective, ?_⟩
    intro x hx₁ y hx₂ hEq
    rw [List.mem_flatMap] at hx₁ hx₂
    rcases hx₁ with ⟨i, _, hx₁⟩
    rcases hx₂ with ⟨j, _, hx₂⟩
    rw [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨a, _, rfl⟩
    rcases hx₂ with ⟨c, _, rfl⟩
    nomatch hEq
  mem_edges e := by
    rw [realizeEdges, List.mem_append]
    rcases e with ⟨i, a⟩ | ⟨j, c⟩
    · exact Or.inl (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩)
  n := L.n
  one_le_n := L.one_le_n
  S i := Sum.inl i
  T j := Sum.inr (Sum.inr j)
  sources_injective := Sum.inl_injective
  terminals_injective _ _ h := Sum.inr_injective (Sum.inr_injective h)
  disjoint_sources_terminals := disjoint_range_of_ne (by rintro _ _ ⟨⟩)
  source_to_terminal_path i := by
    have ha : 0 < L.s i := L.one_le_s i
    have hc : 0 < L.t i := L.one_le_t i
    exact ⟨.cons (Sum.inl ⟨i, ⟨0, ha⟩⟩) (Finset.mem_univ _) rfl rfl
      (.cons (Sum.inr ⟨i, ⟨0, hc⟩⟩) (Finset.mem_univ _) rfl rfl (.nil _))⟩
  source_no_incoming i e := by
    rcases e with ⟨i', a⟩ | ⟨j', c⟩ <;> rintro ⟨⟩
  terminal_no_outgoing j e := by
    rcases e with ⟨i', a⟩ | ⟨j', c⟩ <;> rintro ⟨⟩
  path_from_source v := by
    rcases v with i | ⟨⟨⟩⟩ | j
    · exact ⟨i, ⟨.nil _⟩⟩
    · have hi : 0 < L.n := L.one_le_n
      have ha : 0 < L.s ⟨0, hi⟩ := L.one_le_s ⟨0, hi⟩
      exact ⟨⟨0, hi⟩, ⟨.cons (Sum.inl ⟨⟨0, hi⟩, ⟨0, ha⟩⟩) (Finset.mem_univ _) rfl rfl (.nil _)⟩⟩
    · have hi : 0 < L.n := L.one_le_n
      have ha : 0 < L.s ⟨0, hi⟩ := L.one_le_s ⟨0, hi⟩
      have hc : 0 < L.t j := L.one_le_t j
      exact ⟨⟨0, hi⟩, ⟨.cons (Sum.inl ⟨⟨0, hi⟩, ⟨0, ha⟩⟩) (Finset.mem_univ _) rfl rfl
        (.cons (Sum.inr ⟨j, ⟨0, hc⟩⟩) (Finset.mem_univ _) rfl rfl (.nil _))⟩⟩
  path_to_terminal v := by
    rcases v with i | ⟨⟨⟩⟩ | j
    · have ha : 0 < L.s i := L.one_le_s i
      have hc : 0 < L.t i := L.one_le_t i
      exact ⟨i, ⟨.cons (Sum.inl ⟨i, ⟨0, ha⟩⟩) (Finset.mem_univ _) rfl rfl
        (.cons (Sum.inr ⟨i, ⟨0, hc⟩⟩) (Finset.mem_univ _) rfl rfl (.nil _))⟩⟩
    · have hj : 0 < L.n := L.one_le_n
      have hc : 0 < L.t ⟨0, hj⟩ := L.one_le_t ⟨0, hj⟩
      exact ⟨⟨0, hj⟩, ⟨.cons (Sum.inr ⟨⟨0, hj⟩, ⟨0, hc⟩⟩) (Finset.mem_univ _) rfl rfl (.nil _)⟩⟩
    · exact ⟨j, ⟨.nil _⟩⟩

/-- The outgoing edge list of source `S_i` in `L.realizeNetwork` is
`[Sum.inl ⟨i, 0⟩, …, Sum.inl ⟨i, s_i - 1⟩]`. -/
theorem realizeNetwork_outEdgesList_S (L : LMUC Fq) (i : Fin L.n) :
    L.realizeNetwork.outEdgesList (L.realizeNetwork.S i) =
      (List.finRange (L.s i)).map fun a ↦ Sum.inl ⟨i, a⟩ := by
  simp only [MultipleUnicastNetwork.outEdgesList_def, realizeEdges, List.filter_append]
  have h1 := filter_flatMap_eq_map L.s Sum.inl
    (fun e ↦ decide (L.realizeSrc e = Sum.inl i)) i
    (fun i' a ↦ by simp [realizeSrc])
    (List.finRange L.n) (List.nodup_finRange L.n) (List.mem_finRange i)
  have h2 := filter_flatMap_eq_nil L.t Sum.inr
    (fun e ↦ decide (L.realizeSrc e = Sum.inl i))
    (List.finRange L.n) (fun _ _ _ ↦ by rfl)
  rw [h1, h2, List.append_nil]

/-- Source `S_i` in `L.realizeNetwork` has outdegree `∂⁺(S_i) = s_i`. -/
@[simp]
theorem realizeNetwork_outDegree_S (L : LMUC Fq) (i : Fin L.n) :
    L.realizeNetwork.outDegree (L.realizeNetwork.S i) = L.s i := by
  rw [MultipleUnicastNetwork.outDegree_def, realizeNetwork_outEdgesList_S]
  simp

/-- The `a`-th outgoing edge of source `S_i` in `L.realizeNetwork` is `Sum.inl ⟨i, a⟩`. -/
theorem realizeNetwork_outEdge_S (L : LMUC Fq) (i : Fin L.n)
    (a : Fin (L.realizeNetwork.outDegree (L.realizeNetwork.S i))) :
    L.realizeNetwork.outEdge (L.realizeNetwork.S i) a =
      Sum.inl ⟨i, a.cast (L.realizeNetwork_outDegree_S i)⟩ := by
  have key (l : List L.RealizeEdge)
      (hl : l = (List.finRange (L.s i)).map fun a ↦ Sum.inl ⟨i, a⟩)
      (hlt : a.1 < l.length) :
      l[a.1]'hlt = Sum.inl ⟨i, ⟨a.1, by simpa [hl] using hlt⟩⟩ := by
    subst hl
    simp
  exact key _ (L.realizeNetwork_outEdgesList_S i) a.2

/-- The incoming edge list of terminal `T_j` in `L.realizeNetwork` is
`[Sum.inr ⟨j, 0⟩, …, Sum.inr ⟨j, t_j - 1⟩]`. -/
theorem realizeNetwork_inEdgesList_T (L : LMUC Fq) (j : Fin L.n) :
    L.realizeNetwork.inEdgesList (L.realizeNetwork.T j) =
      (List.finRange (L.t j)).map fun c ↦ Sum.inr ⟨j, c⟩ := by
  simp only [MultipleUnicastNetwork.inEdgesList_def, realizeEdges, List.filter_append]
  have h1 := filter_flatMap_eq_nil L.s Sum.inl
    (fun e ↦ decide (L.realizeDst e = Sum.inr (Sum.inr j)))
    (List.finRange L.n) (fun _ _ _ ↦ by rfl)
  have h2 := filter_flatMap_eq_map L.t Sum.inr
    (fun e ↦ decide (L.realizeDst e = Sum.inr (Sum.inr j))) j
    (fun j' c ↦ by simp [realizeDst])
    (List.finRange L.n) (List.nodup_finRange L.n) (List.mem_finRange j)
  rw [h1, h2, List.nil_append]

/-- Terminal `T_j` in `L.realizeNetwork` has indegree `∂⁻(T_j) = t_j`. -/
@[simp]
theorem realizeNetwork_inDegree_T (L : LMUC Fq) (j : Fin L.n) :
    L.realizeNetwork.inDegree (L.realizeNetwork.T j) = L.t j := by
  rw [MultipleUnicastNetwork.inDegree_def, realizeNetwork_inEdgesList_T]
  simp

/-- The `c`-th incoming edge of terminal `T_j` in `L.realizeNetwork` is `Sum.inr ⟨j, c⟩`. -/
theorem realizeNetwork_inEdge_T (L : LMUC Fq) (j : Fin L.n)
    (c : Fin (L.realizeNetwork.inDegree (L.realizeNetwork.T j))) :
    L.realizeNetwork.inEdge (L.realizeNetwork.T j) c =
      Sum.inr ⟨j, c.cast (L.realizeNetwork_inDegree_T j)⟩ := by
  have key (l : List L.RealizeEdge)
      (hl : l = (List.finRange (L.t j)).map fun c ↦ Sum.inr ⟨j, c⟩)
      (hlt : c.1 < l.length) :
      l[c.1]'hlt = Sum.inr ⟨j, ⟨c.1, by simpa [hl] using hlt⟩⟩ := by
    subst hl
    simp
  exact key _ (L.realizeNetwork_inEdgesList_T j) c.2

/-- **Remark 7 (`\label{rem7}`, `FFAK.tex:432-435`)**: Linear network code on `L.realizeNetwork`
routing incoming source edge `Sum.inl ⟨i, a⟩` to outgoing terminal edge `Sum.inr ⟨j, c⟩` with local
coding coefficient `L.F ⟨i, a⟩ ⟨j, c⟩ = (F_{i,j})_{a,c}`. -/
@[expose] def realizeNetworkCode [Zero Fq] (L : LMUC Fq) : NetworkCode L.realizeNetwork Fq where
  localMatrix v A B :=
    match L.realizeNetwork.inEdge v A, L.realizeNetwork.outEdge v B with
    | Sum.inl ia, Sum.inr jc => L.F ia jc
    | _, _ => 0

/-- **Remark 7 (`\label{rem7}`, `FFAK.tex:432-435`)**: For any `q`-LMUC `ℒ = (n, s, t, F)`, the
linear network code `L.realizeNetworkCode` on `L.realizeNetwork` induces end-to-end transfer
matrices equal to `L.block i j = F_{i,j}` for all `i, j ∈ {1, …, n}`. -/
theorem realizeNetworkCode_induces [Semiring Fq] (L : LMUC Fq) (i j : Fin L.n)
    (a : Fin (L.s i)) (c : Fin (L.t j)) :
    L.realizeNetworkCode.inducedTransferMatrix i j
      (a.cast (L.realizeNetwork_outDegree_S i).symm)
      (c.cast (L.realizeNetwork_inDegree_T j).symm) =
      L.block i j a c := by
  let v₀ : L.RealizeVertex := Sum.inr (Sum.inl ())
  let a' : Fin (L.realizeNetwork.outDegree (L.realizeNetwork.S i)) :=
    a.cast (L.realizeNetwork_outDegree_S i).symm
  let c' : Fin (L.realizeNetwork.inDegree (L.realizeNetwork.T j)) :=
    c.cast (L.realizeNetwork_inDegree_T j).symm
  have hInT : L.realizeNetwork.inEdge (L.realizeNetwork.T j) c' = Sum.inr ⟨j, c⟩ := by
    rw [L.realizeNetwork_inEdge_T j c']
    rfl
  have hOutS : L.realizeNetwork.outEdge (L.realizeNetwork.S i) a' = Sum.inl ⟨i, a⟩ := by
    rw [L.realizeNetwork_outEdge_S i a']
    rfl
  have hv₀ : v₀ ∈ L.realizeNetwork.intermediateVertices :=
    (MultipleUnicastNetwork.mem_intermediateVertices_iff _ v₀).mpr
      ⟨fun _ h ↦ by simp [v₀] at h, fun _ h ↦ by simp [v₀] at h⟩
  have hsrc_j : L.realizeNetwork.graph.src (Sum.inr ⟨j, c⟩) = v₀ := rfl
  have htgt_i : L.realizeNetwork.graph.tgt (Sum.inl ⟨i, a⟩) = v₀ := rfl
  obtain ⟨B₀, hB₀⟩ := L.realizeNetwork.exists_outEdge_of_src_eq hsrc_j
  obtain ⟨A₀, hA₀⟩ := L.realizeNetwork.exists_inEdge_of_tgt_eq htgt_i
  let x₀ : ∀ i' : Fin L.realizeNetwork.n,
      Fin (L.realizeNetwork.outDegree (L.realizeNetwork.S i')) → Fq :=
    fun i' a'' ↦
      if L.realizeNetwork.outEdge (L.realizeNetwork.S i') a'' =
        L.realizeNetwork.outEdge (L.realizeNetwork.S i) a' then 1 else 0
  change L.realizeNetworkCode.edgeSymbol x₀ (L.realizeNetwork.inEdge (L.realizeNetwork.T j) c') =
    L.block i j a c
  rw [hInT, ← hB₀, L.realizeNetworkCode.edgeSymbol_outEdge_intermediate x₀ hv₀ B₀]
  rw [Finset.sum_eq_single A₀]
  · have hsym : L.realizeNetworkCode.edgeSymbol x₀ (L.realizeNetwork.inEdge v₀ A₀) = 1 := by
      rw [hA₀, ← hOutS, L.realizeNetworkCode.edgeSymbol_outEdge_source x₀ i a']
      simp [x₀]
    rw [hsym, one_mul]
    simp [realizeNetworkCode, hA₀, hB₀, block_apply]
  · intro A _ hne
    have htgt := L.realizeNetwork.tgt_inEdge v₀ A
    cases hE : L.realizeNetwork.inEdge v₀ A with
    | inr jc =>
      rw [hE] at htgt
      simp [realizeDst, v₀] at htgt
    | inl ia =>
      rcases ia with ⟨i', a₁⟩
      let a₁' : Fin (L.realizeNetwork.outDegree (L.realizeNetwork.S i')) :=
        a₁.cast (L.realizeNetwork_outDegree_S i').symm
      have hOut' : L.realizeNetwork.outEdge (L.realizeNetwork.S i') a₁' = Sum.inl ⟨i', a₁⟩ := by
        rw [L.realizeNetwork_outEdge_S i' a₁']
        rfl
      have hneEdge : L.realizeNetwork.outEdge (L.realizeNetwork.S i') a₁' ≠
          L.realizeNetwork.outEdge (L.realizeNetwork.S i) a' := by
        intro hEq
        rw [hOut', hOutS, ← hE, ← hA₀] at hEq
        exact hne (L.realizeNetwork.inEdge_injective v₀ hEq)
      rw [← hOut', L.realizeNetworkCode.edgeSymbol_outEdge_source x₀ i' a₁']
      simp [x₀, hneEdge]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ A₀))

/-- **Remark 7 (`\label{rem7}`, `FFAK.tex:432-435`)**: Every `q`-LMUC `ℒ = (n, s, t, F)` arises as
the induced transfer matrix tuple of a multiple unicast network `𝒩` and a linear network code `ℱ`
over `𝔽_q`. -/
theorem exists_networkCode_induces [Semiring Fq] (L : LMUC Fq) :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (N : MultipleUnicastNetwork V E) (F : NetworkCode N Fq)
      (hn : N.n = L.n)
      (hs : ∀ i : Fin L.n, N.outDegree (N.S (i.cast hn.symm)) = L.s i)
      (ht : ∀ j : Fin L.n, N.inDegree (N.T (j.cast hn.symm)) = L.t j),
      ∀ (i j : Fin L.n) (a : Fin (L.s i)) (c : Fin (L.t j)),
        F.inducedTransferMatrix (i.cast hn.symm) (j.cast hn.symm)
          (a.cast (hs i).symm) (c.cast (ht j).symm) =
          L.block i j a c :=
  ⟨L.RealizeVertex, L.RealizeEdge, inferInstance, inferInstance, inferInstance, inferInstance,
    L.realizeNetwork, L.realizeNetworkCode, rfl,
    L.realizeNetwork_outDegree_S, L.realizeNetwork_inDegree_T,
    L.realizeNetworkCode_induces⟩

end Realization

end LMUC

/-! ### 3. Channel Definitions for Examples 25 and 26 -/

/-- **Example 25 (`\label{eee1}`, `FFAK.tex:864-873`)**: The `q`-LMUC
`ℒ = (2, (2, 2), (2, 2), F)` over any field `Fq`, with blocks
`F_{1,1} = I_2`, `F_{1,2} = ((0, 0), (1, 0))`, `F_{2,1} = ((0, 1), (0, 0))`, `F_{2,2} = I_2`. -/
abbrev example25LMUC (Fq : Type*) [Zero Fq] [One Fq] : LMUC Fq :=
  LMUC.ofBlocks 2 (by decide) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun _ ↦ by decide)
    (fun _ ↦ by decide)
    (fun i j ↦
      match i, j with
      | 0, 0 => Matrix.of ![![1, 0], ![0, 1]]
      | 0, 1 => Matrix.of ![![0, 0], ![1, 0]]
      | 1, 0 => Matrix.of ![![0, 1], ![0, 0]]
      | 1, 1 => Matrix.of ![![1, 0], ![0, 1]])

/-- **Example 26 (`\label{eee2}`, `FFAK.tex:920-925`)**: The `q`-LMUC
`ℒ = (2, (1, 2), (1, 2), F)` over any field `Fq`, with
`F = ((1, 1, 1), (1, 1, 0), (1, 0, 1))`, i.e. blocks `F_{1,1} = (1)`, `F_{1,2} = (1, 1)`,
`F_{2,1} = (1; 1)`, and `F_{2,2} = I_2`. -/
abbrev example26LMUC (Fq : Type*) [Zero Fq] [One Fq] : LMUC Fq :=
  LMUC.ofBlocks 2 (by decide) (fun i ↦ if i = 0 then 1 else 2) (fun j ↦ if j = 0 then 1 else 2)
    (fun i ↦ by fin_cases i <;> decide)
    (fun j ↦ by fin_cases j <;> decide)
    (fun i j ↦
      match i, j with
      | 0, 0 => Matrix.of ![![1]]
      | 0, 1 => Matrix.of ![![1, 1]]
      | 1, 0 => Matrix.of ![![1], ![1]]
      | 1, 1 => Matrix.of ![![1, 0], ![0, 1]])

end Papers.arxiv_2309_04431
