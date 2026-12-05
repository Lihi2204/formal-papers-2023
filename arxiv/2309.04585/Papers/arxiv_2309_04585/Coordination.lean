module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Apostolos I. Rikos, Wei Jiang, Themistoklis Charalambous, and Karl H. Johansson,
"Asynchronous Distributed Optimization via ADMM with Efficient Communication", arXiv:2309.04585
(staged 2023-09-08), https://arxiv.org/abs/2309.04585. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Metric
public import Papers.arxiv_2309_04585.Preliminaries

/-!
# Asynchronous Distributed Coordination and Quantized Splitting Consensus

Formalization of the asynchronous coordination and quantized average consensus subroutines for
quantized asynchronous distributed ADMM (`arXiv:2309.04585`):

1. **Asynchronous max/min consensus on strongly connected digraphs**:
   `IsAsyncMaxConsensus` and `IsAsyncMinConsensus` over closed in-neighborhoods
   `Digraph.closedInNeighborhood` with processing/transmission delay bound `B`, time monotonicity
   `IsAsyncMaxConsensus.mono_time`, global initial bound `IsAsyncMaxConsensus.le_initial_sup`,
   distance-layer propagation `IsAsyncMaxConsensus.eq_max_of_dist_mul_le`, duality
   `isAsyncMinConsensus_iff_neg`, and finite-time convergence `asyncMaxConsensus_converges` and
   `asyncMinConsensus_converges` at horizon `D.diam * B`.
2. **Splitting quantized average consensus (QuAsAvCo)**:
   integer floor splitting bounds `int_fdiv_mem_Icc` and `sub_int_fdiv_mem_Icc`, in-flight packet
   carrier `SplitPacket`, initialization `initSplitY` and `initSplitXi`, operational token-splitting
   transition `SplitStep` with mass conservation and interval preservation, scalar stopping error
   bound `quasavco_stop_error_bound`, and Euclidean vector error bound
   `quasavco_vec_stop_error_bound`.
3. **Quantization level vs consensus tolerance**:
   membership criteria `mem_consensusToleranceSet_of_dist_le`,
   `mem_consensusToleranceSet_of_half_eps`, `mem_consensusToleranceSet_of_div_three`, and
   `constNetworkVec_mem_consensusToleranceSet_of_quasavco`.
4. **Nontrivial witnesses on `Fin 3`**:
   explicit delayed asynchronous max-consensus trace `cycle3MaxTrace` on `Digraph.cycleFinThree`
   (`diam = 2`, `B = 2`, convergence at `s = 4`) and explicit `SplitStep` trace witness
   `cycle3_quasavco_witness`.

## Main declarations

- `Papers.arxiv_2309_04585.closedInNeighborFinset`, `Papers.arxiv_2309_04585.IsAsyncMaxStep`,
  `Papers.arxiv_2309_04585.IsAsyncMaxConsensus`,
  `Papers.arxiv_2309_04585.IsAsyncMaxConsensus.mono_time`,
  `Papers.arxiv_2309_04585.IsAsyncMaxConsensus.le_initial_sup`,
  `Papers.arxiv_2309_04585.IsAsyncMaxConsensus.eq_max_of_dist_mul_le`,
  `Papers.arxiv_2309_04585.asyncMaxConsensus_converges`.
- `Papers.arxiv_2309_04585.IsAsyncMinStep`, `Papers.arxiv_2309_04585.IsAsyncMinConsensus`,
  `Papers.arxiv_2309_04585.isAsyncMinConsensus_iff_neg`,
  `Papers.arxiv_2309_04585.IsAsyncMinConsensus.anti_time`,
  `Papers.arxiv_2309_04585.IsAsyncMinConsensus.initial_inf_le`,
  `Papers.arxiv_2309_04585.IsAsyncMinConsensus.eq_min_of_dist_mul_le`,
  `Papers.arxiv_2309_04585.asyncMinConsensus_converges`.
- `Papers.arxiv_2309_04585.int_fdiv_mem_Icc`, `Papers.arxiv_2309_04585.sub_int_fdiv_mem_Icc`,
  `Papers.arxiv_2309_04585.SplitPacket`, `Papers.arxiv_2309_04585.initSplitY`,
  `Papers.arxiv_2309_04585.initSplitXi`, `Papers.arxiv_2309_04585.sum_initSplitY`,
  `Papers.arxiv_2309_04585.sum_initSplitXi`, `Papers.arxiv_2309_04585.splitTotalY`,
  `Papers.arxiv_2309_04585.splitTotalXi`, `Papers.arxiv_2309_04585.IsSplitBounded`,
  `Papers.arxiv_2309_04585.SplitStep`, `Papers.arxiv_2309_04585.quasavco_stop_error_bound`,
  `Papers.arxiv_2309_04585.quasavco_stop_error_bound_le`,
  `Papers.arxiv_2309_04585.quasavco_vec_stop_error_bound`.
- `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_dist_le`,
  `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_half_eps`,
  `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_div_three`,
  `Papers.arxiv_2309_04585.constNetworkVec_mem_consensusToleranceSet_of_quasavco`.
- `Papers.arxiv_2309_04585.cycle3MaxTrace`, `Papers.arxiv_2309_04585.cycle3MaxTrace_witness`,
  `Papers.arxiv_2309_04585.cycle3_quasavco_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2309.04585`):

- Section 4 (`\label{sec:prelim_distrCoord}`, `\label{assump_time_index_bound}`,
  `\label{Prel_asy_maxmincons}`, `\eqref{asynch_max_operation_eq}`):
  `Papers.arxiv_2309_04585.IsAsyncMaxStep`, `Papers.arxiv_2309_04585.IsAsyncMaxConsensus`,
  `Papers.arxiv_2309_04585.IsAsyncMaxConsensus.mono_time`,
  `Papers.arxiv_2309_04585.IsAsyncMaxConsensus.le_initial_sup`,
  `Papers.arxiv_2309_04585.IsAsyncMaxConsensus.eq_max_of_dist_mul_le`,
  `Papers.arxiv_2309_04585.asyncMaxConsensus_converges`, `Papers.arxiv_2309_04585.IsAsyncMinStep`,
  `Papers.arxiv_2309_04585.IsAsyncMinConsensus`,
  `Papers.arxiv_2309_04585.isAsyncMinConsensus_iff_neg`, and
  `Papers.arxiv_2309_04585.asyncMinConsensus_converges`.
- Section 5 (`\label{digr_diam}`, `\label{alg2}`):
  `Papers.arxiv_2309_04585.int_fdiv_mem_Icc`, `Papers.arxiv_2309_04585.sub_int_fdiv_mem_Icc`,
  `Papers.arxiv_2309_04585.SplitPacket`, `Papers.arxiv_2309_04585.initSplitY`,
  `Papers.arxiv_2309_04585.initSplitXi`, `Papers.arxiv_2309_04585.sum_initSplitY`,
  `Papers.arxiv_2309_04585.sum_initSplitXi`, `Papers.arxiv_2309_04585.splitTotalY`,
  `Papers.arxiv_2309_04585.splitTotalXi`, `Papers.arxiv_2309_04585.IsSplitBounded`,
  `Papers.arxiv_2309_04585.SplitStep`, `Papers.arxiv_2309_04585.quasavco_stop_error_bound`,
  `Papers.arxiv_2309_04585.quasavco_stop_error_bound_le`, and
  `Papers.arxiv_2309_04585.quasavco_vec_stop_error_bound`.
- Section 5 (`\label{epsilon_choice}`):
  `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_dist_le`,
  `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_half_eps`,
  `Papers.arxiv_2309_04585.mem_consensusToleranceSet_of_div_three`, and
  `Papers.arxiv_2309_04585.constNetworkVec_mem_consensusToleranceSet_of_quasavco`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04585

/-! ### Asynchronous Max/Min Consensus on Strongly Connected Digraphs -/

section AsyncMaxMinConsensus

/-- Finite closed in-neighborhood of vertex `i` in a finite digraph `D`. -/
noncomputable def closedInNeighborFinset {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    Finset V :=
  @Finset.filter V (· ∈ D.closedInNeighborhood i) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `DistributedADMM.closedInNeighborFinset`. -/
theorem closedInNeighborFinset_def {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    closedInNeighborFinset D i =
      @Finset.filter V (· ∈ D.closedInNeighborhood i) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `DistributedADMM.closedInNeighborFinset`. -/
@[simp, grind =]
theorem mem_closedInNeighborFinset {V : Type*} [Fintype V] {D : Digraph V} {i j : V} :
    j ∈ closedInNeighborFinset D i ↔ j ∈ D.closedInNeighborhood i := by
  simp [closedInNeighborFinset_def]

/-- Every vertex lies in its own `closedInNeighborFinset`. -/
theorem self_mem_closedInNeighborFinset {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    i ∈ closedInNeighborFinset D i :=
  mem_closedInNeighborFinset.mpr (D.self_mem_closedInNeighborhood i)

/-- Every `closedInNeighborFinset` is nonempty. -/
theorem closedInNeighborFinset_nonempty {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    (closedInNeighborFinset D i).Nonempty :=
  ⟨i, self_mem_closedInNeighborFinset D i⟩

/-- Asynchronous max-consensus update at node `i` and step `t` using neighbor read times `τ`.
Node `i` reads its own current state (`τ i = t`) and delayed in-neighbor states (`τ j ≤ t`). -/
def IsAsyncMaxStep {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℕ → ℝ) (i : V) (t : ℕ)
    (τ : V → ℕ) : Prop :=
  τ i = t ∧ (∀ j ∈ D.closedInNeighborhood i, τ j ≤ t) ∧
    x i (t + 1) =
      (closedInNeighborFinset D i).sup' (closedInNeighborFinset_nonempty D i)
        (fun j ↦ x j (τ j))

/-- Definitional unfolding of `DistributedADMM.IsAsyncMaxStep`. -/
theorem isAsyncMaxStep_def {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℕ → ℝ) (i : V)
    (t : ℕ) (τ : V → ℕ) :
    IsAsyncMaxStep D x i t τ =
      (τ i = t ∧ (∀ j ∈ D.closedInNeighborhood i, τ j ≤ t) ∧
        x i (t + 1) =
          (closedInNeighborFinset D i).sup' (closedInNeighborFinset_nonempty D i)
            (fun j ↦ x j (τ j))) := rfl

/-- Characterization of `DistributedADMM.IsAsyncMaxStep`. -/
@[simp, grind =]
theorem isAsyncMaxStep_iff {V : Type*} [Fintype V] {D : Digraph V} {x : V → ℕ → ℝ} {i : V}
    {t : ℕ} {τ : V → ℕ} :
    IsAsyncMaxStep D x i t τ ↔
      τ i = t ∧ (∀ j ∈ D.closedInNeighborhood i, τ j ≤ t) ∧
        x i (t + 1) =
          (closedInNeighborFinset D i).sup' (closedInNeighborFinset_nonempty D i)
            (fun j ↦ x j (τ j)) := Iff.rfl

/-- Asynchronous max-consensus trajectory predicate on `D` with bounded update/delay window `B`:
`1 ≤ B`, every step is either a hold or a delayed max-update, and in every window `[t, t + B)`
each node executes a max-update reading all closed in-neighbors at times in `[t, t']`. -/
def IsAsyncMaxConsensus {V : Type*} [Fintype V] (D : Digraph V) (B : ℕ)
    (x : V → ℕ → ℝ) : Prop :=
  1 ≤ B ∧
    (∀ i : V, ∀ t : ℕ, x i (t + 1) = x i t ∨ ∃ τ : V → ℕ, IsAsyncMaxStep D x i t τ) ∧
    (∀ t : ℕ, ∀ i : V, ∃ t' ∈ Finset.Ico t (t + B), ∃ τ : V → ℕ,
      IsAsyncMaxStep D x i t' τ ∧ ∀ j ∈ D.closedInNeighborhood i, t ≤ τ j)

/-- Definitional unfolding of `DistributedADMM.IsAsyncMaxConsensus`. -/
theorem isAsyncMaxConsensus_def {V : Type*} [Fintype V] (D : Digraph V) (B : ℕ)
    (x : V → ℕ → ℝ) :
    IsAsyncMaxConsensus D B x =
      (1 ≤ B ∧
        (∀ i : V, ∀ t : ℕ, x i (t + 1) = x i t ∨ ∃ τ : V → ℕ, IsAsyncMaxStep D x i t τ) ∧
        (∀ t : ℕ, ∀ i : V, ∃ t' ∈ Finset.Ico t (t + B), ∃ τ : V → ℕ,
          IsAsyncMaxStep D x i t' τ ∧ ∀ j ∈ D.closedInNeighborhood i, t ≤ τ j)) := rfl

/-- Characterization of `DistributedADMM.IsAsyncMaxConsensus`. -/
@[simp, grind =]
theorem isAsyncMaxConsensus_iff {V : Type*} [Fintype V] {D : Digraph V} {B : ℕ}
    {x : V → ℕ → ℝ} :
    IsAsyncMaxConsensus D B x ↔
      1 ≤ B ∧
        (∀ i : V, ∀ t : ℕ, x i (t + 1) = x i t ∨ ∃ τ : V → ℕ, IsAsyncMaxStep D x i t τ) ∧
        (∀ t : ℕ, ∀ i : V, ∃ t' ∈ Finset.Ico t (t + B), ∃ τ : V → ℕ,
          IsAsyncMaxStep D x i t' τ ∧ ∀ j ∈ D.closedInNeighborhood i, t ≤ τ j) := Iff.rfl

/-- An asynchronous max-consensus trace has positive update/delay bound `1 ≤ B`. -/
theorem IsAsyncMaxConsensus.one_le_bound {V : Type*} [Fintype V] {D : Digraph V}
    {B : ℕ} {x : V → ℕ → ℝ} (h : IsAsyncMaxConsensus D B x) : 1 ≤ B :=
  h.1

/-- Step transition property extracted from `IsAsyncMaxConsensus`. -/
theorem IsAsyncMaxConsensus.step {V : Type*} [Fintype V] {D : Digraph V} {B : ℕ}
    {x : V → ℕ → ℝ} (h : IsAsyncMaxConsensus D B x) (i : V) (t : ℕ) :
    x i (t + 1) = x i t ∨ ∃ τ : V → ℕ, IsAsyncMaxStep D x i t τ :=
  h.2.1 i t

/-- Bounded-window update property extracted from `IsAsyncMaxConsensus`. -/
theorem IsAsyncMaxConsensus.window {V : Type*} [Fintype V] {D : Digraph V} {B : ℕ}
    {x : V → ℕ → ℝ} (h : IsAsyncMaxConsensus D B x) (t : ℕ) (i : V) :
    ∃ t' ∈ Finset.Ico t (t + B), ∃ τ : V → ℕ,
      IsAsyncMaxStep D x i t' τ ∧ ∀ j ∈ D.closedInNeighborhood i, t ≤ τ j :=
  h.2.2 t i

/-- Each node's state in an asynchronous max-consensus trace is nondecreasing in time. -/
theorem IsAsyncMaxConsensus.mono_time {V : Type*} [Fintype V] {D : Digraph V}
    {B : ℕ} {x : V → ℕ → ℝ} (h : IsAsyncMaxConsensus D B x) (i : V) {t s : ℕ} (hts : t ≤ s) :
    x i t ≤ x i s := by
  induction s, hts using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rcases h.step i k with hhold | ⟨τ, hτi, -, hupd⟩
    · exact hhold.ge
    · rw [hupd, ← hτi]
      exact Finset.le_sup' (fun j ↦ x j (τ j)) (self_mem_closedInNeighborFinset D i)

/-- Every node's state at any time `t` is bounded above by the initial network maximum. -/
theorem IsAsyncMaxConsensus.le_initial_sup {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    {B : ℕ} {x : V → ℕ → ℝ} (h : IsAsyncMaxConsensus D B x) (i : V) (t : ℕ) :
    x i t ≤ Finset.univ.sup' Finset.univ_nonempty (fun v ↦ x v 0) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun v ↦ x v 0)
  have hall : ∀ n : ℕ, ∀ s ≤ n, ∀ j : V, x j s ≤ M := by
    intro n
    induction n with
    | zero =>
      intro s hs j
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      exact Finset.le_sup' (fun v ↦ x v 0) (Finset.mem_univ j)
    | succ k ih =>
      intro s hs j
      rcases Nat.lt_or_eq_of_le hs with hlt | rfl
      · exact ih s (Nat.lt_succ_iff.mp hlt) j
      · rcases h.step j k with hhold | ⟨τ, -, hτ_le, hupd⟩
        · rw [hhold]
          exact ih k le_rfl j
        · rw [hupd]
          refine Finset.sup'_le (closedInNeighborFinset_nonempty D j) _ fun r hr ↦ ?_
          have hr' : r ∈ D.closedInNeighborhood j := mem_closedInNeighborFinset.mp hr
          exact ih (τ r) (hτ_le r hr') r
  exact hall t t le_rfl i

/-- If `v₀` attains the initial global maximum, every vertex `v` reaches the global maximum by
time `D.dist v₀ v * B` whenever `D` is strongly connected. -/
theorem IsAsyncMaxConsensus.eq_max_of_dist_mul_le {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} {B : ℕ} {x : V → ℕ → ℝ} (h : IsAsyncMaxConsensus D B x)
    (hD : D.IsStronglyConnected) {v₀ : V}
    (hv₀ : x v₀ 0 = Finset.univ.sup' Finset.univ_nonempty (fun u ↦ x u 0))
    (v : V) {s : ℕ} (hs : D.dist v₀ v * B ≤ s) :
    x v s = Finset.univ.sup' Finset.univ_nonempty (fun u ↦ x u 0) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u ↦ x u 0)
  have hbound : ∀ d : ℕ, ∀ w : V, D.dist v₀ w ≤ d → ∀ t : ℕ, d * B ≤ t → x w t = M := by
    intro d
    induction d with
    | zero =>
      intro w hw t _
      have hw0 : D.dist v₀ w = 0 := Nat.le_zero.mp hw
      obtain rfl : v₀ = w := hD.dist_eq_zero_iff.mp hw0
      refine le_antisymm (h.le_initial_sup v₀ t) ?_
      rw [← hv₀]
      exact h.mono_time v₀ (Nat.zero_le t)
    | succ d ih =>
      intro w hw t ht
      rcases Nat.lt_or_eq_of_le hw with hlt | heq
      · exact ih w (Nat.lt_succ_iff.mp hlt) t (le_trans (Nat.mul_le_mul_right B (Nat.le_succ d)) ht)
      · obtain ⟨p, -, hlen⟩ := hD.exists_isPath_length_eq_dist v₀ w
        rw [heq] at hlen
        have hstep : ∃ u : V, D.Adj u w ∧ D.dist v₀ u ≤ d := by
          refine @Quiver.Path.casesOn V ⟨D.AdjHom⟩ v₀
            (fun y (q : TauCeti.ArrowWalk D.AdjHom v₀ y) ↦
              TauCeti.ArrowWalk.length q = d + 1 → ∃ u : V, D.Adj u y ∧ D.dist v₀ u ≤ d)
            w p (fun h0 ↦ by simp at h0)
            (fun {u y} (q : TauCeti.ArrowWalk D.AdjHom v₀ u) e hlen' ↦ ?_) hlen
          have hqlen : TauCeti.ArrowWalk.length q = d := by
            dsimp only [TauCeti.ArrowWalk.length] at hlen' ⊢
            rw [@Quiver.Path.length_cons V ⟨D.AdjHom⟩] at hlen'
            exact Nat.succ.inj hlen'
          exact ⟨u, e.down, hqlen ▸ hD.dist_le_length q⟩
        obtain ⟨u, huw, hdu⟩ := hstep
        obtain ⟨t', ht', τ, ⟨-, -, hupd⟩, hτ_ge⟩ := h.window (d * B) w
        have ht'_mem : d * B ≤ t' ∧ t' < d * B + B := Finset.mem_Ico.mp ht'
        have hu_in : u ∈ D.closedInNeighborhood w :=
          D.mem_closedInNeighborhood_of_adj huw
        have hxu : x u (τ u) = M := ih u hdu (τ u) (hτ_ge u hu_in)
        have hle_next : M ≤ x w (t' + 1) := by
          rw [hupd, ← hxu]
          exact Finset.le_sup' (fun j ↦ x j (τ j)) (mem_closedInNeighborFinset.mpr hu_in)
        have ht'_succ : t' + 1 ≤ t := by
          have hmul : d * B + B = (d + 1) * B := by ring
          omega
        exact le_antisymm (h.le_initial_sup w t) (hle_next.trans (h.mono_time w ht'_succ))
  exact hbound (D.dist v₀ v) v le_rfl s hs

/-- **Asynchronous max-consensus convergence**: on a strongly connected finite nonempty digraph `D`,
every node equals the initial global maximum at all times `s ≥ D.diam * B`. -/
theorem asyncMaxConsensus_converges {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V} {B : ℕ}
    {x : V → ℕ → ℝ} (h : IsAsyncMaxConsensus D B x) (hD : D.IsStronglyConnected) {s : ℕ}
    (hs : D.diam * B ≤ s) (v : V) :
    x v s = Finset.univ.sup' Finset.univ_nonempty (fun u ↦ x u 0) := by
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ x u 0)
  have hdist : D.dist v₀ v * B ≤ s :=
    (Nat.mul_le_mul_right B (hD.dist_le_diam v₀ v)).trans hs
  exact h.eq_max_of_dist_mul_le hD hv₀.symm v hdist

/-- Asynchronous min-consensus update at node `i` and step `t` using neighbor read times `τ`. -/
def IsAsyncMinStep {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℕ → ℝ) (i : V) (t : ℕ)
    (τ : V → ℕ) : Prop :=
  τ i = t ∧ (∀ j ∈ D.closedInNeighborhood i, τ j ≤ t) ∧
    x i (t + 1) =
      (closedInNeighborFinset D i).inf' (closedInNeighborFinset_nonempty D i)
        (fun j ↦ x j (τ j))

/-- Definitional unfolding of `DistributedADMM.IsAsyncMinStep`. -/
theorem isAsyncMinStep_def {V : Type*} [Fintype V] (D : Digraph V) (x : V → ℕ → ℝ) (i : V)
    (t : ℕ) (τ : V → ℕ) :
    IsAsyncMinStep D x i t τ =
      (τ i = t ∧ (∀ j ∈ D.closedInNeighborhood i, τ j ≤ t) ∧
        x i (t + 1) =
          (closedInNeighborFinset D i).inf' (closedInNeighborFinset_nonempty D i)
            (fun j ↦ x j (τ j))) := rfl

/-- Characterization of `DistributedADMM.IsAsyncMinStep`. -/
@[simp, grind =]
theorem isAsyncMinStep_iff {V : Type*} [Fintype V] {D : Digraph V} {x : V → ℕ → ℝ} {i : V}
    {t : ℕ} {τ : V → ℕ} :
    IsAsyncMinStep D x i t τ ↔
      τ i = t ∧ (∀ j ∈ D.closedInNeighborhood i, τ j ≤ t) ∧
        x i (t + 1) =
          (closedInNeighborFinset D i).inf' (closedInNeighborFinset_nonempty D i)
            (fun j ↦ x j (τ j)) := Iff.rfl

/-- Asynchronous min-consensus trajectory predicate on `D` with bounded update/delay window `B`.
-/
def IsAsyncMinConsensus {V : Type*} [Fintype V] (D : Digraph V) (B : ℕ)
    (x : V → ℕ → ℝ) : Prop :=
  1 ≤ B ∧
    (∀ i : V, ∀ t : ℕ, x i (t + 1) = x i t ∨ ∃ τ : V → ℕ, IsAsyncMinStep D x i t τ) ∧
    (∀ t : ℕ, ∀ i : V, ∃ t' ∈ Finset.Ico t (t + B), ∃ τ : V → ℕ,
      IsAsyncMinStep D x i t' τ ∧ ∀ j ∈ D.closedInNeighborhood i, t ≤ τ j)

/-- Definitional unfolding of `DistributedADMM.IsAsyncMinConsensus`. -/
theorem isAsyncMinConsensus_def {V : Type*} [Fintype V] (D : Digraph V) (B : ℕ)
    (x : V → ℕ → ℝ) :
    IsAsyncMinConsensus D B x =
      (1 ≤ B ∧
        (∀ i : V, ∀ t : ℕ, x i (t + 1) = x i t ∨ ∃ τ : V → ℕ, IsAsyncMinStep D x i t τ) ∧
        (∀ t : ℕ, ∀ i : V, ∃ t' ∈ Finset.Ico t (t + B), ∃ τ : V → ℕ,
          IsAsyncMinStep D x i t' τ ∧ ∀ j ∈ D.closedInNeighborhood i, t ≤ τ j)) := rfl

/-- Characterization of `DistributedADMM.IsAsyncMinConsensus`. -/
@[simp, grind =]
theorem isAsyncMinConsensus_iff {V : Type*} [Fintype V] {D : Digraph V} {B : ℕ}
    {x : V → ℕ → ℝ} :
    IsAsyncMinConsensus D B x ↔
      1 ≤ B ∧
        (∀ i : V, ∀ t : ℕ, x i (t + 1) = x i t ∨ ∃ τ : V → ℕ, IsAsyncMinStep D x i t τ) ∧
        (∀ t : ℕ, ∀ i : V, ∃ t' ∈ Finset.Ico t (t + B), ∃ τ : V → ℕ,
          IsAsyncMinStep D x i t' τ ∧ ∀ j ∈ D.closedInNeighborhood i, t ≤ τ j) := Iff.rfl

private lemma finset_neg_inf'_eq_sup'_neg {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : -s.inf' hs f = s.sup' hs (fun a ↦ -f a) := by
  refine le_antisymm ?_ ?_
  · rw [neg_le]
    refine Finset.le_inf' hs _ fun a ha ↦ ?_
    rw [neg_le]
    exact Finset.le_sup' (fun b ↦ -f b) ha
  · refine Finset.sup'_le hs _ fun a ha ↦ ?_
    exact neg_le_neg (Finset.inf'_le f ha)

private lemma isAsyncMinStep_iff_neg {V : Type*} [Fintype V] {D : Digraph V} {x : V → ℕ → ℝ}
    {i : V} {t : ℕ} {τ : V → ℕ} :
    IsAsyncMinStep D x i t τ ↔ IsAsyncMaxStep D (fun j s ↦ -x j s) i t τ := by
  simp only [isAsyncMinStep_iff, isAsyncMaxStep_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← finset_neg_inf'_eq_sup'_neg, neg_inj]

/-- Duality between asynchronous min-consensus and asynchronous max-consensus under sign
negation. -/
theorem isAsyncMinConsensus_iff_neg {V : Type*} [Fintype V] {D : Digraph V}
    {B : ℕ} {x : V → ℕ → ℝ} :
    IsAsyncMinConsensus D B x ↔ IsAsyncMaxConsensus D B (fun i t ↦ -x i t) := by
  simp only [isAsyncMinConsensus_iff, isAsyncMaxConsensus_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun i t ↦ ?_
    simp only [neg_inj, isAsyncMinStep_iff_neg]
  · refine forall₂_congr fun t i ↦ ?_
    simp only [isAsyncMinStep_iff_neg]

/-- Each node's state in an asynchronous min-consensus trace is nonincreasing in time. -/
theorem IsAsyncMinConsensus.anti_time {V : Type*} [Fintype V] {D : Digraph V}
    {B : ℕ} {x : V → ℕ → ℝ} (h : IsAsyncMinConsensus D B x) (i : V) {t s : ℕ} (hts : t ≤ s) :
    x i s ≤ x i t := by
  have hmax := isAsyncMinConsensus_iff_neg.mp h
  exact neg_le_neg_iff.mp (hmax.mono_time i hts)

/-- Every node's state at any time `t` is bounded below by the initial network minimum. -/
theorem IsAsyncMinConsensus.initial_inf_le {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    {B : ℕ} {x : V → ℕ → ℝ} (h : IsAsyncMinConsensus D B x) (i : V) (t : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ x v 0) ≤ x i t := by
  have hmax := isAsyncMinConsensus_iff_neg.mp h
  have hle := hmax.le_initial_sup i t
  rw [← finset_neg_inf'_eq_sup'_neg] at hle
  exact neg_le_neg_iff.mp hle

/-- If `v₀` attains the initial global minimum, every vertex `v` reaches the global minimum by
time `D.dist v₀ v * B` whenever `D` is strongly connected. -/
theorem IsAsyncMinConsensus.eq_min_of_dist_mul_le {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} {B : ℕ} {x : V → ℕ → ℝ} (h : IsAsyncMinConsensus D B x)
    (hD : D.IsStronglyConnected) {v₀ : V}
    (hv₀ : x v₀ 0 = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ x u 0))
    (v : V) {s : ℕ} (hs : D.dist v₀ v * B ≤ s) :
    x v s = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ x u 0) := by
  have hmax := isAsyncMinConsensus_iff_neg.mp h
  have hv₀' : -x v₀ 0 = Finset.univ.sup' Finset.univ_nonempty (fun u ↦ -x u 0) := by
    rw [hv₀, finset_neg_inf'_eq_sup'_neg]
  have heq := hmax.eq_max_of_dist_mul_le hD hv₀' v hs
  rw [← finset_neg_inf'_eq_sup'_neg] at heq
  exact neg_inj.mp heq

/-- **Asynchronous min-consensus convergence**: on a strongly connected finite nonempty digraph `D`,
every node equals the initial global minimum at all times `s ≥ D.diam * B`. -/
theorem asyncMinConsensus_converges {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V} {B : ℕ}
    {x : V → ℕ → ℝ} (h : IsAsyncMinConsensus D B x) (hD : D.IsStronglyConnected) {s : ℕ}
    (hs : D.diam * B ≤ s) (v : V) :
    x v s = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ x u 0) := by
  have hmax := isAsyncMinConsensus_iff_neg.mp h
  have heq := asyncMaxConsensus_converges hmax hD hs v
  rw [← finset_neg_inf'_eq_sup'_neg] at heq
  exact neg_inj.mp heq

end AsyncMaxMinConsensus

/-! ### Splitting Quantized Average Consensus (Algorithm 2) -/

section SplittingConsensus

/-- Floor division `y.fdiv k` preserves integer interval containment `[m, M]` when `1 < k` and
`m * k ≤ y ≤ M * k`. -/
theorem int_fdiv_mem_Icc {k : ℕ} (hk : 1 < k) {m M y : ℤ} (hm : m * (k : ℤ) ≤ y)
    (hM : y ≤ M * (k : ℤ)) :
    m ≤ y.fdiv (k : ℤ) ∧ y.fdiv (k : ℤ) ≤ M := by
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  have hdiv : (k : ℤ) * y.fdiv (k : ℤ) + y.fmod (k : ℤ) = y := Int.mul_fdiv_add_fmod y (k : ℤ)
  have hmod_nn : 0 ≤ y.fmod (k : ℤ) := Int.fmod_nonneg_of_pos y hk_pos
  have hmod_lt : y.fmod (k : ℤ) < (k : ℤ) := Int.fmod_lt_of_pos y hk_pos
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have h1 : y.fdiv (k : ℤ) + 1 ≤ m := hlt
    nlinarith
  · by_contra! hlt
    have h1 : M + 1 ≤ y.fdiv (k : ℤ) := hlt
    nlinarith

/-- Remainder after removing one floor-split token `y.fdiv k` stays in
`[m * (k - 1), M * (k - 1)]` when `1 < k` and `m * k ≤ y ≤ M * k`. -/
theorem sub_int_fdiv_mem_Icc {k : ℕ} (hk : 1 < k) {m M y : ℤ} (hm : m * (k : ℤ) ≤ y)
    (hM : y ≤ M * (k : ℤ)) :
    m * ((k : ℤ) - 1) ≤ y - y.fdiv (k : ℤ) ∧ y - y.fdiv (k : ℤ) ≤ M * ((k : ℤ) - 1) := by
  have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
  have hk1_pos : (0 : ℤ) < (k : ℤ) - 1 := by omega
  have hdiv : (k : ℤ) * y.fdiv (k : ℤ) + y.fmod (k : ℤ) = y := Int.mul_fdiv_add_fmod y (k : ℤ)
  have hmod_nn : 0 ≤ y.fmod (k : ℤ) := Int.fmod_nonneg_of_pos y hk_pos
  have hmod_lt : y.fmod (k : ℤ) < (k : ℤ) := Int.fmod_lt_of_pos y hk_pos
  obtain ⟨hqm, hqM⟩ := int_fdiv_mem_Icc hk hm hM
  refine ⟨?_, ?_⟩
  · have hqmul : m * ((k : ℤ) - 1) ≤ y.fdiv (k : ℤ) * ((k : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right hqm hk1_pos.le
    linarith
  · rcases eq_or_lt_of_le hqM with hqeq | hqlt
    · have hr0 : y.fmod (k : ℤ) = 0 := by nlinarith
      nlinarith
    · have hq1 : y.fdiv (k : ℤ) + 1 ≤ M := hqlt
      have hr_le : y.fmod (k : ℤ) ≤ (k : ℤ) - 1 := by omega
      nlinarith

/-- In-flight token packet for quantized splitting average consensus, carrying destination vertex,
remaining processing/transmission delay, and integer payload. -/
@[ext]
structure SplitPacket (V : Type*) where
  /-- Destination vertex receiving the token. -/
  dest : V
  /-- Remaining delay steps before delivery. -/
  delay : ℕ
  /-- Integer payload carried by the unit-mass token. -/
  payload : ℤ

/-- Initial node mass numerators `y_i = 2 * q_Δ^a(u_i)` in QuAsAvCo. -/
noncomputable def initSplitY {V : Type*} (Δ : ℚ) (u : V → ℝ) (i : V) : ℤ :=
  2 * asymQuant Δ (u i)

/-- Definitional unfolding of `DistributedADMM.initSplitY`. -/
theorem initSplitY_def {V : Type*} (Δ : ℚ) (u : V → ℝ) (i : V) :
    initSplitY Δ u i = 2 * asymQuant Δ (u i) := rfl

/-- Initial node weights `ξ_i = 2` in QuAsAvCo. -/
def initSplitXi {V : Type*} (_ : V) : ℕ := 2

/-- Definitional unfolding of `DistributedADMM.initSplitXi`. -/
theorem initSplitXi_def {V : Type*} (i : V) : initSplitXi i = 2 := rfl

/-- Total initial mass numerator sum equals `2 * ∑ i, asymQuant Δ (u i)`. -/
theorem sum_initSplitY {V : Type*} [Fintype V] (Δ : ℚ) (u : V → ℝ) :
    ∑ i : V, initSplitY Δ u i = 2 * ∑ i : V, asymQuant Δ (u i) := by
  simp [initSplitY_def, Finset.mul_sum]

/-- Total initial node weight sum equals `2 * Fintype.card V`. -/
theorem sum_initSplitXi {V : Type*} [Fintype V] :
    ∑ i : V, initSplitXi i = 2 * Fintype.card V := by
  simp [initSplitXi_def, mul_comm]

/-- Total integer mass numerator across all nodes and in-flight packets. -/
def splitTotalY {V : Type*} [Fintype V] (y : V → ℤ) (packets : List (SplitPacket V)) : ℤ :=
  (∑ i : V, y i) + (packets.map SplitPacket.payload).sum

/-- Definitional unfolding of `DistributedADMM.splitTotalY`. -/
theorem splitTotalY_def {V : Type*} [Fintype V] (y : V → ℤ) (packets : List (SplitPacket V)) :
    splitTotalY y packets = (∑ i : V, y i) + (packets.map SplitPacket.payload).sum := rfl

/-- Total token weight across all nodes and in-flight packets. -/
def splitTotalXi {V : Type*} [Fintype V] (xi : V → ℕ) (packets : List (SplitPacket V)) : ℕ :=
  (∑ i : V, xi i) + packets.length

/-- Definitional unfolding of `DistributedADMM.splitTotalXi`. -/
theorem splitTotalXi_def {V : Type*} [Fintype V] (xi : V → ℕ) (packets : List (SplitPacket V)) :
    splitTotalXi xi packets = (∑ i : V, xi i) + packets.length := rfl

/-- Invariant asserting positive node weights and `[m, M]` ratio containment across all nodes
and all in-flight packets. -/
def IsSplitBounded {V : Type*} (m M : ℤ) (y : V → ℤ) (xi : V → ℕ)
    (packets : List (SplitPacket V)) : Prop :=
  (∀ i : V, 0 < xi i ∧ m * (xi i : ℤ) ≤ y i ∧ y i ≤ M * (xi i : ℤ)) ∧
    (∀ p ∈ packets, m ≤ p.payload ∧ p.payload ≤ M)

/-- Definitional unfolding of `DistributedADMM.IsSplitBounded`. -/
theorem isSplitBounded_def {V : Type*} (m M : ℤ) (y : V → ℤ) (xi : V → ℕ)
    (packets : List (SplitPacket V)) :
    IsSplitBounded m M y xi packets =
      ((∀ i : V, 0 < xi i ∧ m * (xi i : ℤ) ≤ y i ∧ y i ≤ M * (xi i : ℤ)) ∧
        (∀ p ∈ packets, m ≤ p.payload ∧ p.payload ≤ M)) := rfl

/-- Atomic transition relation for asynchronous splitting consensus over digraph `D`:
- `splitSend`: a node `i` with `1 < xi i` splits off `c = (y i).fdiv (xi i)` and sends a
  unit-mass packet to `dest` (`i ∈ D.closedInNeighborhood dest`, i.e., `dest = i ∨ D.Adj i dest`);
- `deliver`: a zero-delay in-flight packet arrives at `p.dest` and adds `(p.payload, 1)`;
- `tick`: one global discrete time tick decrements all positive in-flight packet delays by `1`. -/
inductive SplitStep {V : Type*} (D : Digraph V) :
    (V → ℤ) × (V → ℕ) × List (SplitPacket V) →
      (V → ℤ) × (V → ℕ) × List (SplitPacket V) → Prop
  | splitSend {y : V → ℤ} {xi : V → ℕ} {packets : List (SplitPacket V)}
      (i dest : V) (hreach : i ∈ D.closedInNeighborhood dest) (hxi : 1 < xi i) (delay : ℕ)
      [DecidableEq V] :
      SplitStep D (y, xi, packets)
        (Function.update y i (y i - (y i).fdiv (xi i : ℤ)), Function.update xi i (xi i - 1),
          ⟨dest, delay, (y i).fdiv (xi i : ℤ)⟩ :: packets)
  | deliver {y : V → ℤ} {xi : V → ℕ} (l₁ l₂ : List (SplitPacket V)) (p : SplitPacket V)
      (hp : p.delay = 0) [DecidableEq V] :
      SplitStep D (y, xi, l₁ ++ p :: l₂)
        (Function.update y p.dest (y p.dest + p.payload),
          Function.update xi p.dest (xi p.dest + 1), l₁ ++ l₂)
  | tick (y : V → ℤ) (xi : V → ℕ) (packets : List (SplitPacket V)) :
      SplitStep D (y, xi, packets)
        (y, xi, packets.map (fun p ↦ { p with delay := p.delay - 1 }))

/-- Every `SplitStep` transition preserves `splitTotalY`. -/
theorem SplitStep.totalY_eq {V : Type*} [Fintype V] {D : Digraph V}
    {s s' : (V → ℤ) × (V → ℕ) × List (SplitPacket V)} (h : SplitStep D s s') :
    splitTotalY s'.1 s'.2.2 = splitTotalY s.1 s.2.2 := by
  cases h with
  | @splitSend y xi packets i dest _ _ delay _ =>
    dsimp only
    rw [splitTotalY_def, splitTotalY_def, List.map_cons, List.sum_cons,
      ← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (Function.update y i _) (Finset.mem_univ i)]
    have hsum : ∑ j ∈ Finset.univ.erase i, Function.update y i (y i - (y i).fdiv (xi i : ℤ)) j =
        ∑ j ∈ Finset.univ.erase i, y j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hsum, Function.update_self]
    ring
  | @deliver y xi l₁ l₂ p _ _ =>
    simp only [splitTotalY_def, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ p.dest),
      ← Finset.add_sum_erase Finset.univ (Function.update y p.dest _) (Finset.mem_univ p.dest)]
    have hsum : ∑ j ∈ Finset.univ.erase p.dest, Function.update y p.dest (y p.dest + p.payload) j =
        ∑ j ∈ Finset.univ.erase p.dest, y j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hsum, Function.update_self]
    ring
  | tick y xi packets =>
    simp only [splitTotalY_def, List.map_map]
    rfl

/-- Every `SplitStep` transition preserves `splitTotalXi`. -/
theorem SplitStep.totalXi_eq {V : Type*} [Fintype V] {D : Digraph V}
    {s s' : (V → ℤ) × (V → ℕ) × List (SplitPacket V)} (h : SplitStep D s s') :
    splitTotalXi s'.2.1 s'.2.2 = splitTotalXi s.2.1 s.2.2 := by
  cases h with
  | @splitSend y xi packets i dest _ hxi delay _ =>
    dsimp only
    rw [splitTotalXi_def, splitTotalXi_def, List.length_cons,
      ← Finset.add_sum_erase Finset.univ xi (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (Function.update xi i _) (Finset.mem_univ i)]
    have hsum : ∑ j ∈ Finset.univ.erase i, Function.update xi i (xi i - 1) j =
        ∑ j ∈ Finset.univ.erase i, xi j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hsum, Function.update_self]
    omega
  | @deliver y xi l₁ l₂ p _ _ =>
    simp only [splitTotalXi_def, List.length_append, List.length_cons]
    rw [← Finset.add_sum_erase Finset.univ xi (Finset.mem_univ p.dest),
      ← Finset.add_sum_erase Finset.univ (Function.update xi p.dest _) (Finset.mem_univ p.dest)]
    have hsum : ∑ j ∈ Finset.univ.erase p.dest, Function.update xi p.dest (xi p.dest + 1) j =
        ∑ j ∈ Finset.univ.erase p.dest, xi j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hsum, Function.update_self]
    omega
  | tick y xi packets =>
    simp [splitTotalXi_def]

/-- Every `SplitStep` transition preserves `IsSplitBounded m M`. -/
theorem SplitStep.isSplitBounded {V : Type*} {D : Digraph V} {m M : ℤ}
    {s s' : (V → ℤ) × (V → ℕ) × List (SplitPacket V)} (h : SplitStep D s s')
    (hb : IsSplitBounded m M s.1 s.2.1 s.2.2) :
    IsSplitBounded m M s'.1 s'.2.1 s'.2.2 := by
  rcases hb with ⟨hnode, hpkt⟩
  cases h with
  | @splitSend y xi packets i dest _ hxi delay _ =>
    dsimp only at hnode hpkt ⊢
    obtain ⟨_, hlow, hhigh⟩ := hnode i
    obtain ⟨hc_low, hc_high⟩ := int_fdiv_mem_Icc hxi hlow hhigh
    obtain ⟨hrem_low, hrem_high⟩ := sub_int_fdiv_mem_Icc hxi hlow hhigh
    refine ⟨fun j ↦ ?_, fun q hq ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        refine ⟨by omega, ?_, ?_⟩
        · have hcast : ((xi j - 1 : ℕ) : ℤ) = (xi j : ℤ) - 1 := by omega
          rw [hcast]
          exact hrem_low
        · have hcast : ((xi j - 1 : ℕ) : ℤ) = (xi j : ℤ) - 1 := by omega
          rw [hcast]
          exact hrem_high
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact hnode j
    · rw [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨hc_low, hc_high⟩
      · exact hpkt q hq'
  | @deliver y xi l₁ l₂ p _ _ =>
    dsimp only at hnode hpkt ⊢
    have hp_bd := hpkt p (by simp)
    refine ⟨fun j ↦ ?_, fun q hq ↦ ?_⟩
    · by_cases hj : j = p.dest
      · subst hj
        obtain ⟨_, hlow, hhigh⟩ := hnode p.dest
        rw [Function.update_self, Function.update_self]
        refine ⟨by omega, ?_, ?_⟩
        · have hcast : ((xi p.dest + 1 : ℕ) : ℤ) = (xi p.dest : ℤ) + 1 := by omega
          rw [hcast]
          nlinarith [hp_bd.1]
        · have hcast : ((xi p.dest + 1 : ℕ) : ℤ) = (xi p.dest : ℤ) + 1 := by omega
          rw [hcast]
          nlinarith [hp_bd.2]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact hnode j
    · refine hpkt q ?_
      rw [List.mem_append, List.mem_cons]
      exact (List.mem_append.mp hq).imp_right .inr
  | tick y xi packets =>
    refine ⟨hnode, fun q hq ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact hpkt r hr

/-- Any reachable configuration under `Relation.ReflTransGen (SplitStep D)` from the QuAsAvCo
initial state conserves total `y`-mass and `ξ`-weight and remains bounded by the initial
quantized extrema. -/
theorem reflTransGen_splitStep_invariants {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (Δ : ℚ) (u : V → ℝ) {s : (V → ℤ) × (V → ℕ) × List (SplitPacket V)}
    (hreach : Relation.ReflTransGen (SplitStep D) (initSplitY Δ u, initSplitXi, []) s) :
    splitTotalY s.1 s.2.2 = 2 * ∑ i : V, asymQuant Δ (u i) ∧
      splitTotalXi s.2.1 s.2.2 = 2 * Fintype.card V ∧
      IsSplitBounded
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ asymQuant Δ (u i)))
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ asymQuant Δ (u i)))
        s.1 s.2.1 s.2.2 := by
  induction hreach with
  | refl =>
    refine ⟨?_, ?_, ?_⟩
    · simp [splitTotalY_def, sum_initSplitY]
    · simp [splitTotalXi_def, sum_initSplitXi]
    · refine ⟨fun i ↦ ?_, fun p hp ↦ by simp at hp⟩
      dsimp only
      rw [initSplitY_def, initSplitXi_def]
      refine ⟨by decide, ?_, ?_⟩
      · have hle : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ asymQuant Δ (u j)) ≤
            asymQuant Δ (u i) := Finset.inf'_le (fun j ↦ asymQuant Δ (u j)) (Finset.mem_univ i)
        change _ * ((2 : ℕ) : ℤ) ≤ _
        omega
      · have hle : asymQuant Δ (u i) ≤
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ asymQuant Δ (u j)) :=
          Finset.le_sup' (fun j ↦ asymQuant Δ (u j)) (Finset.mem_univ i)
        change _ ≤ _ * ((2 : ℕ) : ℤ)
        omega
  | @tail b c _ hstep ih =>
    exact ⟨hstep.totalY_eq.trans ih.1, hstep.totalXi_eq.trans ih.2.1, hstep.isSplitBounded ih.2.2⟩

/-- **Stopping approximation error bound (scalar)**: if positive node weights `xi i` conserve
total mass `∑ i, y i = 2 * ∑ i, asymQuant Δ (u i)` and `∑ i, xi i = 2 * |V|`, and all node
ratios `y i / xi i` lie in `[m, M]` with `M - m ≤ 1`, then `m * Δ` approximates the exact
network average within strict error `2 * Δ`. -/
theorem quasavco_stop_error_bound {V : Type*} [Fintype V] [Nonempty V] {Δ : ℚ} (hΔ : 0 < Δ)
    {u : V → ℝ} {y : V → ℤ} {xi : V → ℕ} {m M : ℤ} (hxi_pos : ∀ i : V, 0 < xi i)
    (hsum_y : ∑ i : V, y i = 2 * ∑ i : V, asymQuant Δ (u i))
    (hsum_xi : ∑ i : V, xi i = 2 * Fintype.card V) (hmM : M - m ≤ 1)
    (hbounds : ∀ i : V, (m : ℝ) ≤ (y i : ℝ) / xi i ∧ (y i : ℝ) / xi i ≤ (M : ℝ)) :
    |(m : ℝ) * (Δ : ℝ) - ((Fintype.card V : ℝ)⁻¹) * ∑ i : V, u i| < 2 * (Δ : ℝ) := by
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Rat.cast_pos.mpr hΔ
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_bounds : ∀ i : V,
      (m : ℝ) * (xi i : ℝ) ≤ (y i : ℝ) ∧ (y i : ℝ) ≤ (M : ℝ) * (xi i : ℝ) := fun i ↦ by
    have hxip : (0 : ℝ) < (xi i : ℝ) := Nat.cast_pos.mpr (hxi_pos i)
    exact ⟨(le_div_iff₀ hxip).mp (hbounds i).1, (div_le_iff₀ hxip).mp (hbounds i).2⟩
  have hsum_low : (m : ℝ) * ∑ i : V, (xi i : ℝ) ≤ ∑ i : V, (y i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hmul_bounds i).1
  have hsum_high : ∑ i : V, (y i : ℝ) ≤ (M : ℝ) * ∑ i : V, (xi i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ (hmul_bounds i).2
  have hsum_yR : (∑ i : V, (y i : ℝ)) = 2 * ∑ i : V, (asymQuant Δ (u i) : ℝ) := by
    exact_mod_cast hsum_y
  have hsum_xiR : (∑ i : V, (xi i : ℝ)) = 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast hsum_xi
  rw [hsum_yR, hsum_xiR] at hsum_low hsum_high
  have hm_le_Q : (m : ℝ) * (Fintype.card V : ℝ) ≤ ∑ i : V, (asymQuant Δ (u i) : ℝ) := by
    linarith
  have hQ_le_M : ∑ i : V, (asymQuant Δ (u i) : ℝ) ≤ (M : ℝ) * (Fintype.card V : ℝ) := by
    linarith
  have hM_le : (M : ℝ) ≤ (m : ℝ) + 1 := by
    have : M ≤ m + 1 := by omega
    exact_mod_cast this
  have hQ_le_m1 : ∑ i : V, (asymQuant Δ (u i) : ℝ) ≤ ((m : ℝ) + 1) * (Fintype.card V : ℝ) :=
    hQ_le_M.trans (mul_le_mul_of_nonneg_right hM_le hN_pos.le)
  have hquant_low : (∑ i : V, (asymQuant Δ (u i) : ℝ)) * (Δ : ℝ) ≤ ∑ i : V, u i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [asymQuantApprox_def] using asymQuantApprox_le hΔ (u i)
  have hquant_high :
      ∑ i : V, u i < (∑ i : V, (asymQuant Δ (u i) : ℝ)) * (Δ : ℝ) +
        (Fintype.card V : ℝ) * (Δ : ℝ) := by
    have hlt : ∑ i : V, u i < ∑ i : V, (asymQuantApprox Δ (u i) + (Δ : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ lt_asymQuantApprox_add hΔ (u i)
    have hrhs : ∑ i : V, (asymQuantApprox Δ (u i) + (Δ : ℝ)) =
        (∑ i : V, (asymQuant Δ (u i) : ℝ)) * (Δ : ℝ) + (Fintype.card V : ℝ) * (Δ : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul]
      simp [asymQuantApprox_def]
    exact hlt.trans_eq hrhs
  have hmΔ_le : (m : ℝ) * (Δ : ℝ) ≤ ((Fintype.card V : ℝ)⁻¹) * ∑ i : V, u i := by
    rw [← div_eq_inv_mul, le_div_iff₀ hN_pos]
    calc
      (m : ℝ) * (Δ : ℝ) * (Fintype.card V : ℝ)
        = (m : ℝ) * (Fintype.card V : ℝ) * (Δ : ℝ) := by ring
      _ ≤ (∑ i : V, (asymQuant Δ (u i) : ℝ)) * (Δ : ℝ) :=
          mul_le_mul_of_nonneg_right hm_le_Q hΔR.le
      _ ≤ ∑ i : V, u i := hquant_low
  have h_lt_m2Δ : ((Fintype.card V : ℝ)⁻¹) * ∑ i : V, u i < (m : ℝ) * (Δ : ℝ) + 2 * (Δ : ℝ) := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hN_pos]
    have hmul : (∑ i : V, (asymQuant Δ (u i) : ℝ)) * (Δ : ℝ) ≤
        ((m : ℝ) + 1) * (Fintype.card V : ℝ) * (Δ : ℝ) :=
      mul_le_mul_of_nonneg_right hQ_le_m1 hΔR.le
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-- Non-strict stopping approximation error bound `≤ 2 * Δ` derived from
`quasavco_stop_error_bound`. -/
theorem quasavco_stop_error_bound_le {V : Type*} [Fintype V] [Nonempty V] {Δ : ℚ} (hΔ : 0 < Δ)
    {u : V → ℝ} {y : V → ℤ} {xi : V → ℕ} {m M : ℤ} (hxi_pos : ∀ i : V, 0 < xi i)
    (hsum_y : ∑ i : V, y i = 2 * ∑ i : V, asymQuant Δ (u i))
    (hsum_xi : ∑ i : V, xi i = 2 * Fintype.card V) (hmM : M - m ≤ 1)
    (hbounds : ∀ i : V, (m : ℝ) ≤ (y i : ℝ) / xi i ∧ (y i : ℝ) / xi i ≤ (M : ℝ)) :
    |(m : ℝ) * (Δ : ℝ) - ((Fintype.card V : ℝ)⁻¹) * ∑ i : V, u i| ≤ 2 * (Δ : ℝ) :=
  (quasavco_stop_error_bound hΔ hxi_pos hsum_y hsum_xi hmM hbounds).le

/-- **Vector stopping approximation error bound**: running QuAsAvCo coordinatewise on
`EuclideanSpace ℝ (Fin p)` produces `zOut` within Euclidean distance `2 * Δ * √p` of the exact
vector average. -/
theorem quasavco_vec_stop_error_bound {V : Type*} [Fintype V] [Nonempty V] {p : ℕ} {Δ : ℚ}
    (hΔ : 0 < Δ) {u : V → EuclideanSpace ℝ (Fin p)} {y : Fin p → V → ℤ} {xi : Fin p → V → ℕ}
    {m M : Fin p → ℤ} (hxi_pos : ∀ k : Fin p, ∀ i : V, 0 < xi k i)
    (hsum_y : ∀ k : Fin p, ∑ i : V, y k i = 2 * ∑ i : V, asymQuant Δ ((u i) k))
    (hsum_xi : ∀ k : Fin p, ∑ i : V, xi k i = 2 * Fintype.card V)
    (hmM : ∀ k : Fin p, M k - m k ≤ 1)
    (hbounds : ∀ k : Fin p, ∀ i : V,
      (m k : ℝ) ≤ (y k i : ℝ) / xi k i ∧ (y k i : ℝ) / xi k i ≤ (M k : ℝ)) :
    let zOut : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun k ↦ (m k : ℝ) * (Δ : ℝ))
    ‖zOut - ((Fintype.card V : ℝ)⁻¹) • ∑ i : V, u i‖ ≤ 2 * (Δ : ℝ) * Real.sqrt p := by
  dsimp only
  set zOut : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun k ↦ (m k : ℝ) * (Δ : ℝ))
  set avg : EuclideanSpace ℝ (Fin p) := ((Fintype.card V : ℝ)⁻¹) • ∑ i : V, u i
  have hΔ_nn : (0 : ℝ) ≤ 2 * (Δ : ℝ) * Real.sqrt p :=
    mul_nonneg (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hΔ.le)) (Real.sqrt_nonneg p)
  have hcoord : ∀ k : Fin p, |zOut k - avg k| ≤ 2 * (Δ : ℝ) := fun k ↦ by
    have havg : avg k = ((Fintype.card V : ℝ)⁻¹) * ∑ i : V, (u i) k := by
      simp only [avg, PiLp.smul_apply, smul_eq_mul]
      congr 1
      change (∑ i : V, u i).ofLp k = ∑ i : V, (u i) k
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [havg]
    exact quasavco_stop_error_bound_le hΔ (hxi_pos k) (hsum_y k) (hsum_xi k) (hmM k) (hbounds k)
  have hsq : ‖zOut - avg‖ ^ 2 ≤ (2 * (Δ : ℝ) * Real.sqrt p) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ k : Fin p, ((zOut - avg) k) ^ 2 ≤ (2 * (Δ : ℝ)) ^ 2 := fun k ↦ by
      rw [PiLp.sub_apply, ← sq_abs (zOut k - avg k)]
      exact sq_le_sq' (by linarith [abs_nonneg (zOut k - avg k), hcoord k]) (hcoord k)
    calc
      ∑ k : Fin p, ((zOut - avg) k) ^ 2 ≤ ∑ _k : Fin p, (2 * (Δ : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (2 * (Δ : ℝ) * Real.sqrt p) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg p)]
        ring
  exact le_of_sq_le_sq hsq hΔ_nn

end SplittingConsensus

/-! ### Choice of Quantization Level and Tolerance Sets -/

section EpsilonChoice

/-- If every node state lies within distance `δ` of a common center and `2 * δ ≤ ε`, then the
network vector lies in `consensusToleranceSet V E ε`. -/
theorem mem_consensusToleranceSet_of_dist_le {V E : Type*} [SeminormedAddCommGroup E]
    {ε δ : ℝ} {z : NetworkVec V E} {center : E} (hz : ∀ i : V, ‖z i - center‖ ≤ δ)
    (hδε : 2 * δ ≤ ε) : z ∈ consensusToleranceSet V E ε :=
  mem_consensusToleranceSet_of_forall_norm_sub_le fun i ↦ (hz i).trans (by linarith)

/-- If `2 * Δ < ε` and pairwise node differences are bounded by `2 * Δ`, then `z` lies in
`consensusToleranceSet V E ε`. -/
theorem mem_consensusToleranceSet_of_half_eps {V E : Type*} [SeminormedAddCommGroup E]
    {Δ : ℚ} {ε : ℝ} {z : NetworkVec V E} (hΔ : 2 * (Δ : ℝ) < ε)
    (hz : ∀ i j : V, ‖z i - z j‖ ≤ 2 * (Δ : ℝ)) :
    z ∈ consensusToleranceSet V E ε :=
  mem_consensusToleranceSet_iff.mpr fun i j ↦ (hz i j).trans hΔ.le

/-- Specializing `Δ = ε / 3` for positive rational `ε > 0` ensures `2 * Δ < ε`, so any network
vector with pairwise differences bounded by `2 * Δ` lies in `consensusToleranceSet V E ε`. -/
theorem mem_consensusToleranceSet_of_div_three {V E : Type*} [SeminormedAddCommGroup E]
    {ε : ℚ} (hε : 0 < ε) {z : NetworkVec V E}
    (hz : ∀ i j : V, ‖z i - z j‖ ≤ 2 * ((ε / 3 : ℚ) : ℝ)) :
    z ∈ consensusToleranceSet V E (ε : ℝ) := by
  have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  have hhalf : 2 * ((ε / 3 : ℚ) : ℝ) < (ε : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat]
    linarith
  exact mem_consensusToleranceSet_of_half_eps hhalf hz

/-- When every node stops QuAsAvCo with the same quantized value `m * Δ`, the constant network
vector `constNetworkVec V ((Δ : ℝ) • ...)` lies in `consensusToleranceSet V _ ε` for any
`0 ≤ ε`. -/
theorem constNetworkVec_mem_consensusToleranceSet_of_quasavco (V : Type*) {p : ℕ} (Δ : ℚ)
    (m : Fin p → ℤ) {ε : ℝ} (hε : 0 ≤ ε) :
    constNetworkVec V ((Δ : ℝ) • WithLp.toLp 2 (fun k ↦ (m k : ℝ))) ∈
      consensusToleranceSet V (EuclideanSpace ℝ (Fin p)) ε :=
  constNetworkVec_mem_consensusToleranceSet V _ hε

end EpsilonChoice

/-! ### Concrete Nontrivial Witnesses on `Fin 3` -/

section Witnesses

/-- Explicit delayed asynchronous max-consensus trace on `Digraph.cycleFinThree` with `B = 2` and
initial values `(5, 1, 3)` (`diam = 2`, horizon `diam * B = 4`). -/
def cycle3MaxTrace : Fin 3 → ℕ → ℝ
  | 0, _ => 5
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, _ + 2 => 5
  | 2, 0 => 3
  | 2, 1 => 3
  | 2, 2 => 3
  | 2, 3 => 3
  | 2, _ + 4 => 5

private lemma cycle3MaxTrace_le_five : ∀ j : Fin 3, ∀ t : ℕ, cycle3MaxTrace j t ≤ 5 := by
  intro j t
  fin_cases j
  · norm_num [cycle3MaxTrace]
  · rcases t with _ | _ | _ <;> norm_num [cycle3MaxTrace]
  · rcases t with _ | _ | _ | _ | _ <;> norm_num [cycle3MaxTrace]

private lemma cycle3MaxTrace_sup_eq_five {i j : Fin 3} {τ : Fin 3 → ℕ}
    (hj : j ∈ Digraph.cycleFinThree.closedInNeighborhood i) (hval : cycle3MaxTrace j (τ j) = 5) :
    (closedInNeighborFinset Digraph.cycleFinThree i).sup'
        (closedInNeighborFinset_nonempty Digraph.cycleFinThree i)
        (fun k ↦ cycle3MaxTrace k (τ k)) = 5 := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le (closedInNeighborFinset_nonempty _ _) _ fun k _ ↦
      cycle3MaxTrace_le_five k (τ k)
  · exact hval ▸ Finset.le_sup' (fun k ↦ cycle3MaxTrace k (τ k)) (mem_closedInNeighborFinset.mpr hj)

private lemma cycle3MaxTrace_step_two_zero :
    IsAsyncMaxStep Digraph.cycleFinThree cycle3MaxTrace 2 0 (fun _ ↦ 0) := by
  refine ⟨rfl, fun _ _ ↦ le_rfl, ?_⟩
  refine le_antisymm ?_ ?_
  · have h2 : (2 : Fin 3) ∈ closedInNeighborFinset Digraph.cycleFinThree 2 :=
      self_mem_closedInNeighborFinset _ 2
    exact le_trans (by norm_num [cycle3MaxTrace]) (Finset.le_sup' (fun j ↦ cycle3MaxTrace j 0) h2)
  · refine Finset.sup'_le (closedInNeighborFinset_nonempty _ _) _ fun j hj ↦ ?_
    have hj' := mem_closedInNeighborFinset.mp hj
    rw [Digraph.mem_closedInNeighborhood_iff, Digraph.cycleFinThree_adj] at hj'
    fin_cases j
    · simp at hj'
    · norm_num [cycle3MaxTrace]
    · norm_num [cycle3MaxTrace]

private lemma cycle3MaxTrace_step_two_one :
    IsAsyncMaxStep Digraph.cycleFinThree cycle3MaxTrace 2 1 (fun _ ↦ 1) := by
  refine ⟨rfl, fun _ _ ↦ le_rfl, ?_⟩
  refine le_antisymm ?_ ?_
  · have h2 : (2 : Fin 3) ∈ closedInNeighborFinset Digraph.cycleFinThree 2 :=
      self_mem_closedInNeighborFinset _ 2
    exact le_trans (by norm_num [cycle3MaxTrace]) (Finset.le_sup' (fun j ↦ cycle3MaxTrace j 1) h2)
  · refine Finset.sup'_le (closedInNeighborFinset_nonempty _ _) _ fun j hj ↦ ?_
    have hj' := mem_closedInNeighborFinset.mp hj
    rw [Digraph.mem_closedInNeighborhood_iff, Digraph.cycleFinThree_adj] at hj'
    fin_cases j
    · simp at hj'
    · norm_num [cycle3MaxTrace]
    · norm_num [cycle3MaxTrace]

private lemma cycle3MaxTrace_isAsyncMaxConsensus :
    IsAsyncMaxConsensus Digraph.cycleFinThree 2 cycle3MaxTrace := by
  have hstep0 : ∀ t : ℕ, IsAsyncMaxStep Digraph.cycleFinThree cycle3MaxTrace 0 t (fun _ ↦ t) :=
    fun t ↦ ⟨rfl, fun _ _ ↦ le_rfl,
      (cycle3MaxTrace_sup_eq_five (Digraph.self_mem_closedInNeighborhood _ 0) rfl).symm⟩
  have hstep1_pos :
      ∀ t : ℕ, IsAsyncMaxStep Digraph.cycleFinThree cycle3MaxTrace 1 (t + 1) (fun _ ↦ t + 1) :=
    fun t ↦ ⟨rfl, fun _ _ ↦ le_rfl, by
      symm
      exact cycle3MaxTrace_sup_eq_five (j := 0) (Digraph.mem_closedInNeighborhood_of_adj (by simp))
        rfl⟩
  have hstep2_three : IsAsyncMaxStep Digraph.cycleFinThree cycle3MaxTrace 2 3
      (fun j ↦ if j = 1 then 2 else 3) := by
    refine ⟨rfl, fun j _ ↦ by dsimp only; split_ifs <;> omega, ?_⟩
    symm
    exact cycle3MaxTrace_sup_eq_five (j := 1) (Digraph.mem_closedInNeighborhood_of_adj (by simp))
      rfl
  have hstep2_ge4 : ∀ n : ℕ,
      IsAsyncMaxStep Digraph.cycleFinThree cycle3MaxTrace 2 (n + 4) (fun _ ↦ n + 4) :=
    fun n ↦ ⟨rfl, fun _ _ ↦ le_rfl, by
      symm
      exact cycle3MaxTrace_sup_eq_five (j := 1) (Digraph.mem_closedInNeighborhood_of_adj (by simp))
        rfl⟩
  refine ⟨by decide, fun i t ↦ ?_, fun t i ↦ ?_⟩
  · fin_cases i
    · exact .inr ⟨fun _ ↦ t, hstep0 t⟩
    · rcases t with _ | t'
      · exact .inl rfl
      · exact .inr ⟨fun _ ↦ t' + 1, hstep1_pos t'⟩
    · rcases t with _ | _ | _ | _ | n
      · exact .inr ⟨fun _ ↦ 0, cycle3MaxTrace_step_two_zero⟩
      · exact .inr ⟨fun _ ↦ 1, cycle3MaxTrace_step_two_one⟩
      · exact .inl rfl
      · exact .inr ⟨fun j ↦ if j = 1 then 2 else 3, hstep2_three⟩
      · exact .inr ⟨fun _ ↦ n + 4, hstep2_ge4 n⟩
  · fin_cases i
    · exact ⟨t, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, fun _ ↦ t, hstep0 t, fun _ _ ↦ le_rfl⟩
    · rcases t with _ | t'
      · exact ⟨1, Finset.mem_Ico.mpr ⟨by decide, by decide⟩, fun _ ↦ 1, hstep1_pos 0,
          fun _ _ ↦ by omega⟩
      · exact ⟨t' + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, fun _ ↦ t' + 1, hstep1_pos t',
          fun _ _ ↦ le_rfl⟩
    · rcases t with _ | _ | _ | _ | n
      · exact ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by decide⟩, fun _ ↦ 0,
          cycle3MaxTrace_step_two_zero, fun _ _ ↦ le_rfl⟩
      · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by decide⟩, fun _ ↦ 1,
          cycle3MaxTrace_step_two_one, fun _ _ ↦ le_rfl⟩
      · exact ⟨3, Finset.mem_Ico.mpr ⟨by decide, by decide⟩, fun j ↦ if j = 1 then 2 else 3,
          hstep2_three, fun j _ ↦ by dsimp only; split_ifs <;> omega⟩
      · exact ⟨4, Finset.mem_Ico.mpr ⟨by decide, by decide⟩, fun _ ↦ 4, hstep2_ge4 0,
          fun _ _ ↦ by dsimp only; omega⟩
      · exact ⟨n + 4, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, fun _ ↦ n + 4, hstep2_ge4 n,
          fun _ _ ↦ le_rfl⟩

/-- Nontrivial active witness on `Fin 3`: `Digraph.cycleFinThree` is strongly connected with
diameter `2`, `cycle3MaxTrace` is an asynchronous max-consensus trace with `B = 2` that has not
yet converged at `t = 3`, and `asyncMaxConsensus_converges` guarantees convergence to `5` at
`s = 4 = diam * B`. -/
theorem cycle3MaxTrace_witness :
    Digraph.cycleFinThree.IsStronglyConnected ∧
      Digraph.cycleFinThree.diam = 2 ∧
      IsAsyncMaxConsensus Digraph.cycleFinThree 2 cycle3MaxTrace ∧
      cycle3MaxTrace 2 3 = 3 ∧
      ∀ v : Fin 3, cycle3MaxTrace v 4 =
        Finset.univ.sup' Finset.univ_nonempty (fun u ↦ cycle3MaxTrace u 0) ∧
      cycle3MaxTrace v 4 = 5 := by
  have hsc := Digraph.isStronglyConnected_cycleFinThree
  have hdiam : Digraph.cycleFinThree.diam = 2 := Digraph.cycleFinThree_metric_witness.2.2.1
  have hmax := cycle3MaxTrace_isAsyncMaxConsensus
  refine ⟨hsc, hdiam, hmax, rfl, fun v ↦ ⟨?_, ?_⟩⟩
  · exact asyncMaxConsensus_converges hmax hsc (by rw [hdiam]) v
  · fin_cases v <;> rfl

private lemma fin3_splitSend_step {y y' : Fin 3 → ℤ} {xi xi' : Fin 3 → ℕ}
    {packets : List (SplitPacket (Fin 3))} (i dest : Fin 3)
    (hreach : i ∈ Digraph.cycleFinThree.closedInNeighborhood dest) (hxi : 1 < xi i) (delay : ℕ)
    (c : ℤ) (hc : (y i).fdiv (xi i : ℤ) = c)
    (hy : ∀ j : Fin 3, Function.update y i (y i - c) j = y' j)
    (hxi' : ∀ j : Fin 3, Function.update xi i (xi i - 1) j = xi' j) :
    SplitStep Digraph.cycleFinThree (y, xi, packets) (y', xi', ⟨dest, delay, c⟩ :: packets) := by
  have hy_eq : Function.update y i (y i - (y i).fdiv (xi i : ℤ)) = y' := by
    ext j
    rw [hc, hy j]
  have hxi_eq : Function.update xi i (xi i - 1) = xi' := funext hxi'
  rw [← hy_eq, ← hxi_eq, ← hc]
  exact SplitStep.splitSend i dest hreach hxi delay

private lemma fin3_deliver_step {y y' : Fin 3 → ℤ} {xi xi' : Fin 3 → ℕ}
    (p : SplitPacket (Fin 3)) (hp : p.delay = 0)
    (hy : ∀ j : Fin 3, Function.update y p.dest (y p.dest + p.payload) j = y' j)
    (hxi' : ∀ j : Fin 3, Function.update xi p.dest (xi p.dest + 1) j = xi' j) :
    SplitStep Digraph.cycleFinThree (y, xi, [p]) (y', xi', []) := by
  have hy_eq : Function.update y p.dest (y p.dest + p.payload) = y' := funext hy
  have hxi_eq : Function.update xi p.dest (xi p.dest + 1) = xi' := funext hxi'
  rw [← hy_eq, ← hxi_eq]
  exact SplitStep.deliver [] [] p hp

/-- Nontrivial active witness of QuAsAvCo token-splitting and `quasavco_stop_error_bound` on
`Digraph.cycleFinThree` with `Δ = 1 / 2` and initial values `![1 / 4, 3 / 4, 7 / 4]`, including
a delayed `SplitPacket`, `tick`, `splitSend`, `deliver`, and `M - m = 1`. -/
theorem cycle3_quasavco_witness :
    let Δ : ℚ := 1 / 2
    let u : Fin 3 → ℝ := ![1 / 4, 3 / 4, 7 / 4]
    let yFinal : Fin 3 → ℤ := ![1, 2, 5]
    let xiFinal : Fin 3 → ℕ := ![1, 2, 3]
    Relation.ReflTransGen (SplitStep Digraph.cycleFinThree)
      (initSplitY Δ u, initSplitXi, []) (yFinal, xiFinal, []) ∧
      |(1 : ℝ) * (Δ : ℝ) - ((Fintype.card (Fin 3) : ℝ)⁻¹) * ∑ i : Fin 3, u i| <
        2 * (Δ : ℝ) ∧
      constNetworkVec (Fin 3) ((Δ : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ ((1 : ℤ) : ℝ))) ∈
        consensusToleranceSet (Fin 3) (EuclideanSpace ℝ (Fin 1)) 1 := by
  dsimp only
  have hΔ : (0 : ℚ) < 1 / 2 := by norm_num
  have hq0 : asymQuant (1 / 2 : ℚ) (1 / 4 : ℝ) = 0 := by
    rw [asymQuant_def]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq1 : asymQuant (1 / 2 : ℚ) (3 / 4 : ℝ) = 1 := by
    rw [asymQuant_def]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq2 : asymQuant (1 / 2 : ℚ) (7 / 4 : ℝ) = 3 := by
    rw [asymQuant_def]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hinitY : initSplitY (1 / 2 : ℚ) ![1 / 4, 3 / 4, 7 / 4] = ![0, 2, 6] := by
    ext i
    rw [initSplitY_def]
    fin_cases i
    · change 2 * asymQuant (1 / 2 : ℚ) (1 / 4 : ℝ) = 0
      rw [hq0]; rfl
    · change 2 * asymQuant (1 / 2 : ℚ) (3 / 4 : ℝ) = 2
      rw [hq1]; rfl
    · change 2 * asymQuant (1 / 2 : ℚ) (7 / 4 : ℝ) = 6
      rw [hq2]; rfl
  have hinitXi : (initSplitXi : Fin 3 → ℕ) = ![2, 2, 2] := by
    ext i
    fin_cases i <;> rfl
  have hs1 : SplitStep Digraph.cycleFinThree (![0, 2, 6], ![2, 2, 2], [])
      (![0, 2, 3], ![2, 2, 1], [⟨0, 1, 3⟩]) :=
    fin3_splitSend_step 2 0 (Digraph.mem_closedInNeighborhood_of_adj (by simp)) (by decide) 1 3
      (by decide) (by decide) (by decide)
  have hs2 : SplitStep Digraph.cycleFinThree (![0, 2, 3], ![2, 2, 1], [⟨0, 1, 3⟩])
      (![0, 2, 3], ![2, 2, 1], [⟨0, 0, 3⟩]) :=
    SplitStep.tick ![0, 2, 3] ![2, 2, 1] [⟨0, 1, 3⟩]
  have hs3 : SplitStep Digraph.cycleFinThree (![0, 2, 3], ![2, 2, 1], [⟨0, 0, 3⟩])
      (![3, 2, 3], ![3, 2, 1], []) :=
    fin3_deliver_step ⟨0, 0, 3⟩ rfl (by decide) (by decide)
  have hs4 : SplitStep Digraph.cycleFinThree (![3, 2, 3], ![3, 2, 1], [])
      (![2, 2, 3], ![2, 2, 1], [⟨1, 0, 1⟩]) :=
    fin3_splitSend_step 0 1 (Digraph.mem_closedInNeighborhood_of_adj (by simp)) (by decide) 0 1
      (by decide) (by decide) (by decide)
  have hs5 : SplitStep Digraph.cycleFinThree (![2, 2, 3], ![2, 2, 1], [⟨1, 0, 1⟩])
      (![2, 3, 3], ![2, 3, 1], []) :=
    fin3_deliver_step ⟨1, 0, 1⟩ rfl (by decide) (by decide)
  have hs6 : SplitStep Digraph.cycleFinThree (![2, 3, 3], ![2, 3, 1], [])
      (![1, 3, 3], ![1, 3, 1], [⟨1, 0, 1⟩]) :=
    fin3_splitSend_step 0 1 (Digraph.mem_closedInNeighborhood_of_adj (by simp)) (by decide) 0 1
      (by decide) (by decide) (by decide)
  have hs7 : SplitStep Digraph.cycleFinThree (![1, 3, 3], ![1, 3, 1], [⟨1, 0, 1⟩])
      (![1, 4, 3], ![1, 4, 1], []) :=
    fin3_deliver_step ⟨1, 0, 1⟩ rfl (by decide) (by decide)
  have hs8 : SplitStep Digraph.cycleFinThree (![1, 4, 3], ![1, 4, 1], [])
      (![1, 3, 3], ![1, 3, 1], [⟨2, 0, 1⟩]) :=
    fin3_splitSend_step 1 2 (Digraph.mem_closedInNeighborhood_of_adj (by simp)) (by decide) 0 1
      (by decide) (by decide) (by decide)
  have hs9 : SplitStep Digraph.cycleFinThree (![1, 3, 3], ![1, 3, 1], [⟨2, 0, 1⟩])
      (![1, 3, 4], ![1, 3, 2], []) :=
    fin3_deliver_step ⟨2, 0, 1⟩ rfl (by decide) (by decide)
  have hs10 : SplitStep Digraph.cycleFinThree (![1, 3, 4], ![1, 3, 2], [])
      (![1, 2, 4], ![1, 2, 2], [⟨2, 0, 1⟩]) :=
    fin3_splitSend_step 1 2 (Digraph.mem_closedInNeighborhood_of_adj (by simp)) (by decide) 0 1
      (by decide) (by decide) (by decide)
  have hs11 : SplitStep Digraph.cycleFinThree (![1, 2, 4], ![1, 2, 2], [⟨2, 0, 1⟩])
      (![1, 2, 5], ![1, 2, 3], []) :=
    fin3_deliver_step ⟨2, 0, 1⟩ rfl (by decide) (by decide)
  have hreach : Relation.ReflTransGen (SplitStep Digraph.cycleFinThree)
      (initSplitY (1 / 2 : ℚ) ![1 / 4, 3 / 4, 7 / 4], initSplitXi, [])
      (![1, 2, 5], ![1, 2, 3], []) := by
    rw [hinitY, hinitXi]
    exact ((((((((((Relation.ReflTransGen.single hs1).tail hs2).tail hs3).tail hs4).tail
      hs5).tail hs6).tail hs7).tail hs8).tail hs9).tail hs10).tail hs11
  refine ⟨hreach, ?_, ?_⟩
  · have hinv := reflTransGen_splitStep_invariants (1 / 2 : ℚ) ![1 / 4, 3 / 4, 7 / 4] hreach
    have hsumY : ∑ i : Fin 3, (![1, 2, 5] : Fin 3 → ℤ) i =
        2 * ∑ i : Fin 3, asymQuant (1 / 2 : ℚ) ((![1 / 4, 3 / 4, 7 / 4] : Fin 3 → ℝ) i) := by
      simpa [splitTotalY_def] using hinv.1
    have hsumXi : ∑ i : Fin 3, (![1, 2, 3] : Fin 3 → ℕ) i = 2 * Fintype.card (Fin 3) := by
      simpa [splitTotalXi_def] using hinv.2.1
    have hbd := quasavco_stop_error_bound hΔ (y := ![1, 2, 5]) (xi := ![1, 2, 3]) (m := 1)
      (M := 2) (fun i ↦ by fin_cases i <;> decide) hsumY hsumXi (by decide) fun i ↦ by
        fin_cases i
        · simp
        · simp
        · simp; norm_num
    simpa using hbd
  · exact constNetworkVec_mem_consensusToleranceSet_of_quasavco (Fin 3) (1 / 2)
      (fun _ : Fin 1 ↦ (1 : ℤ)) (by norm_num)

end Witnesses

end Papers.arxiv_2309_04585
