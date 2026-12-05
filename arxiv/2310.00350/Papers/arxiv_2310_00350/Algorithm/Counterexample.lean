module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.Algorithm.Diagram

/-!
# Counterexample to Literal `main.tex:223` (`SIZE(u) + SIZE(v) > k`)

This module constructs an explicit connected 4-vertex path `0 —(1)— 1 —(3)— 2 —(2)— 3` with
strictly distinct positive edge weights and $k = 2$, proving that the literal condition
`SIZE(u) + SIZE(v) > k` printed at `main.tex:223` (Algorithm 1, line 8) of Bobrowski–Skraba,
*Cluster-Persistence for Weighted Graphs* (`arXiv:2310.00350v1`), fails to compute both the
$k$-cluster vertex filtration $\tau_k$ and the $k$-cluster persistence diagram $\mathrm{Dgm}_0$
under either $\top$-initialization (`main.tex:161`) or $0$-initialization (`main.tex:188, 217`),
whereas the repaired condition `SIZE(u) + SIZE(v) ≥ k` computes both exactly.

## Main declarations

- `Papers.arxiv_2310_00350.onePassStepLiteral`, `Papers.arxiv_2310_00350.onePassRunLiteral`,
  `Papers.arxiv_2310_00350.onePassRunLiteralZeroInit`: literal Algorithm 1 with strict `> k`.
- `Papers.arxiv_2310_00350.counterexamplePath4`,
  `Papers.arxiv_2310_00350.counterexampleWeight4`,
  `Papers.arxiv_2310_00350.counterexampleEdges4`: 4-vertex path with distinct positive weights.
- `Papers.arxiv_2310_00350.onePassRunLiteral_counterexample_tau_ne`,
  `Papers.arxiv_2310_00350.onePassRunLiteral_counterexample_dgm_ne`,
  `Papers.arxiv_2310_00350.onePassRunLiteralZeroInit_counterexample_tau_ne`,
  `Papers.arxiv_2310_00350.onePassRunLiteralZeroInit_counterexample_dgm_ne`:
  refutations of literal `SIZE(u) + SIZE(v) > k`.

## Source correspondence

- `main.tex` Section 4 (`sec:alg`, Algorithm 1 line 8, `main.tex:223`).

## Formalization Notes

- Refutes the literal `SIZE(u) + SIZE(v) > k` printed at `main.tex:223` (contradicting the prose
  at `main.tex:196, 251`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal

universe u

section LiteralCounterexample

variable {V : Type u}

/-- Literal Algorithm 1 transition with strict `SIZE(u) + SIZE(v) > k` as printed at
`main.tex:223` (differing from `onePassStep` solely in `k < Cu.card + Cv.card` vs
`k ≤ Cu.card + Cv.card`). -/
noncomputable def onePassStepLiteral [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (s : OnePassState V) (e : V × V) : OnePassState V :=
  let u := e.1
  let v := e.2
  let w := W s(u, v)
  if s.root u = s.root v then s
  else
    let Cu := s.component u
    let Cv := s.component v
    let mst' := s.mst ⊔ SimpleGraph.edge u v
    let tau' : V → WithTop ℝ≥0 :=
      if k < Cu.card + Cv.card then
        fun x ↦
          if (Cu.card < k ∧ x ∈ Cu) ∨ (Cv.card < k ∧ x ∈ Cv) then (w : WithTop ℝ≥0)
          else s.tau x
      else s.tau
    let upd : ℕ :=
      if k < Cu.card + Cv.card then
        (if Cu.card < k then Cu.card else 0) + (if Cv.card < k then Cv.card else 0)
      else 0
    let dgm' : Multiset (ℝ≥0 × ℝ≥0) :=
      if k < Cu.card + Cv.card ∧ k ≤ Cu.card ∧ k ≤ Cv.card then
        (max ((s.tau (s.root u)).untopD 0) ((s.tau (s.root v)).untopD 0), w) ::ₘ s.dgm
      else s.dgm
    let newRoot : V :=
      if filtrationVertexKey tau' (s.root u) ≤ filtrationVertexKey tau' (s.root v) then
        s.root u
      else s.root v
    let root' : V → V := fun x ↦ if x ∈ Cu ∨ x ∈ Cv then newRoot else s.root x
    ⟨mst', tau', root', dgm', s.tauUpdates + upd⟩

/-- Full run of literal Algorithm 1 (`main.tex:223`) starting from `⊤`-initialized `τ`
(`main.tex:161`). -/
noncomputable def onePassRunLiteral [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (edges : List (V × V)) : OnePassState V :=
  edges.foldl (onePassStepLiteral W k) (OnePassState.init V)

/-- Full run of literal Algorithm 1 (`main.tex:223`) starting from `0`-initialized `τ`
(`main.tex:188, 217`). -/
noncomputable def onePassRunLiteralZeroInit [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (edges : List (V × V)) : OnePassState V :=
  edges.foldl (onePassStepLiteral W k) (OnePassState.initZero V)

/-- The 4-vertex path `0 — 1 — 2 — 3` on `Fin 4`. -/
def counterexamplePath4 : SimpleGraph (Fin 4) :=
  SimpleGraph.edge (0 : Fin 4) 1 ⊔ SimpleGraph.edge (1 : Fin 4) 2 ⊔ SimpleGraph.edge (2 : Fin 4) 3

/-- Distinct positive edge weights `W(0, 1) = 1`, `W(2, 3) = 2`, `W(1, 2) = 3` (and `0` on
non-edges). -/
def counterexampleWeight4 (e : Sym2 (Fin 4)) : ℝ≥0 :=
  if e = s(0, 1) then 1
  else if e = s(2, 3) then 2
  else if e = s(1, 2) then 3
  else 0

/-- Edge list of `counterexamplePath4` sorted by increasing `counterexampleWeight4`. -/
def counterexampleEdges4 : List (Fin 4 × Fin 4) :=
  [(0, 1), (2, 3), (1, 2)]

/-- `counterexamplePath4` is connected. -/
theorem counterexamplePath4_connected : counterexamplePath4.Connected := by
  have h01 : counterexamplePath4.Adj 0 1 := by
    left; left; simp [SimpleGraph.edge_adj]
  have h12 : counterexamplePath4.Adj 1 2 := by
    left; right; simp [SimpleGraph.edge_adj]
  have h23 : counterexamplePath4.Adj 2 3 := by
    right; simp [SimpleGraph.edge_adj]
  have h0 : ∀ v : Fin 4, counterexamplePath4.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Every edge of `counterexamplePath4` has strictly positive weight. -/
theorem counterexampleWeight4_pos (u v : Fin 4) (h : counterexamplePath4.Adj u v) :
    0 < counterexampleWeight4 s(u, v) := by
  fin_cases u <;> fin_cases v <;>
    simp [counterexamplePath4, SimpleGraph.edge_adj] at h <;>
    simp [counterexampleWeight4]

private lemma mem_counterexamplePath4_edgeSet (e : Sym2 (Fin 4)) :
    e ∈ counterexamplePath4.edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  induction e using Sym2.ind with
  | _ a b =>
    change counterexamplePath4.Adj a b ↔
      s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3)
    fin_cases a <;> fin_cases b <;>
      simp [counterexamplePath4, SimpleGraph.edge_adj]

/-- `counterexampleWeight4` is injective on `counterexamplePath4.edgeSet`. -/
theorem counterexampleWeight4_injOn :
    Set.InjOn counterexampleWeight4 counterexamplePath4.edgeSet := by
  intro e₁ he₁ e₂ he₂ heq
  rw [mem_counterexamplePath4_edgeSet] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;>
    simp [counterexampleWeight4] at heq ⊢

/-- `counterexampleEdges4` is a valid sorted edge list for
`(counterexamplePath4, counterexampleWeight4)`. -/
theorem counterexampleEdges4_sorted :
    IsSortedEdgeList counterexamplePath4 counterexampleWeight4 counterexampleEdges4 := by
  rw [isSortedEdgeList_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [counterexampleEdges4, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · left; left; simp [SimpleGraph.edge_adj]
    · right; simp [SimpleGraph.edge_adj]
    · left; right; simp [SimpleGraph.edge_adj]
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [counterexamplePath4, SimpleGraph.edge_adj] at huv <;>
      simp [counterexampleEdges4]
  · simp [counterexampleEdges4, counterexampleWeight4]
    norm_num

private lemma counterexample_onePassRun_eval :
    (onePassRun counterexampleWeight4 2 counterexampleEdges4).tau 0 = (1 : WithTop ℝ≥0) ∧
    (onePassRun counterexampleWeight4 2 counterexampleEdges4).dgm = {(2, 3)} := by
  let W := counterexampleWeight4
  have hW01 : W s(0, 1) = 1 := by simp [W, counterexampleWeight4]
  have hW23 : W s(2, 3) = 2 := by simp [W, counterexampleWeight4]
  have hW12 : W s(1, 2) = 3 := by simp [W, counterexampleWeight4]
  let s₀ := OnePassState.init (Fin 4)
  let s₁ := onePassStep W 2 s₀ (0, 1)
  let s₂ := onePassStep W 2 s₁ (2, 3)
  let s₃ := onePassStep W 2 s₂ (1, 2)
  have hrun : onePassRun W 2 counterexampleEdges4 = s₃ := by
    rw [onePassRun_def]
    rfl
  have hC0 : s₀.component 0 = {0} := by ext y; simp [s₀]
  have hC1 : s₀.component 1 = {1} := by ext y; simp [s₀]
  have h01 : s₀.root 0 ≠ s₀.root 1 := by simp [s₀]
  have hs₁_tau : s₁.tau = fun x : Fin 4 ↦ if x = 0 ∨ x = 1 then (1 : WithTop ℝ≥0) else ⊤ := by
    funext x
    rw [show s₁ = onePassStep W 2 s₀ (0, 1) from rfl,
      onePassStep_tau_of_root_ne W 2 s₀ (0, 1) h01 x]
    simp [hC0, hC1, hW01, s₀]
  have hs₁_root : s₁.root = fun x : Fin 4 ↦ if x = 0 ∨ x = 1 then 0 else x := by
    funext x
    have hkey : filtrationVertexKey (onePassStep W 2 s₀ (0, 1)).tau 0 ≤
        filtrationVertexKey (onePassStep W 2 s₀ (0, 1)).tau 1 := by
      change filtrationVertexKey s₁.tau 0 ≤ filtrationVertexKey s₁.tau 1
      rw [filtrationVertexKey_le_iff, hs₁_tau]; right; exact ⟨by simp, by decide⟩
    rw [show s₁ = onePassStep W 2 s₀ (0, 1) from rfl,
      onePassStep_root_of_root_ne W 2 s₀ (0, 1) h01 x]
    simp only [hC0, hC1, Finset.mem_singleton]
    simp only [s₀, OnePassState.init_root, hkey, ↓reduceIte]
  have hs₁_dgm : s₁.dgm = 0 := by
    rw [show s₁ = onePassStep W 2 s₀ (0, 1) from rfl,
      onePassStep_dgm_of_root_ne W 2 s₀ (0, 1) h01]
    simp [hC0, hC1, s₀]
  have hC2 : s₁.component 2 = {2} := by
    ext y
    simp only [OnePassState.mem_component, hs₁_root, Finset.mem_singleton]
    fin_cases y <;> decide
  have hC3 : s₁.component 3 = {3} := by
    ext y
    simp only [OnePassState.mem_component, hs₁_root, Finset.mem_singleton]
    fin_cases y <;> decide
  have h23 : s₁.root 2 ≠ s₁.root 3 := by simp [hs₁_root]
  have hs₂_tau : s₂.tau =
      fun x : Fin 4 ↦ if x = 0 ∨ x = 1 then (1 : WithTop ℝ≥0) else ((2 : ℝ≥0) : WithTop ℝ≥0) := by
    funext x
    rw [show s₂ = onePassStep W 2 s₁ (2, 3) from rfl,
      onePassStep_tau_of_root_ne W 2 s₁ (2, 3) h23 x]
    simp only [hC2, hC3, hW23]
    fin_cases x <;> simp [hs₁_tau]
  have hs₂_root : s₂.root = fun x : Fin 4 ↦ if x = 0 ∨ x = 1 then 0 else 2 := by
    funext x
    have hkey : filtrationVertexKey (onePassStep W 2 s₁ (2, 3)).tau 2 ≤
        filtrationVertexKey (onePassStep W 2 s₁ (2, 3)).tau 3 := by
      change filtrationVertexKey s₂.tau 2 ≤ filtrationVertexKey s₂.tau 3
      rw [filtrationVertexKey_le_iff, hs₂_tau]; right; exact ⟨by simp, by decide⟩
    rw [show s₂ = onePassStep W 2 s₁ (2, 3) from rfl,
      onePassStep_root_of_root_ne W 2 s₁ (2, 3) h23 x]
    have hr2 : s₁.root 2 = 2 := by simp [hs₁_root]
    have hr3 : s₁.root 3 = 3 := by simp [hs₁_root]
    rw [hC2, hC3, hr2, hr3]
    simp only [Finset.mem_singleton, hkey, ↓reduceIte]
    fin_cases x <;> simp [hs₁_root]
  have hs₂_dgm : s₂.dgm = 0 := by
    rw [show s₂ = onePassStep W 2 s₁ (2, 3) from rfl,
      onePassStep_dgm_of_root_ne W 2 s₁ (2, 3) h23]
    simp [hC2, hC3, hs₁_dgm]
  have hC1' : s₂.component 1 = {0, 1} := by
    ext y
    simp only [OnePassState.mem_component, hs₂_root, Finset.mem_insert, Finset.mem_singleton]
    fin_cases y <;> decide
  have hC2' : s₂.component 2 = {2, 3} := by
    ext y
    simp only [OnePassState.mem_component, hs₂_root, Finset.mem_insert, Finset.mem_singleton]
    fin_cases y <;> decide
  have h12 : s₂.root 1 ≠ s₂.root 2 := by simp [hs₂_root]
  rw [hrun]
  constructor
  · rw [show s₃ = onePassStep W 2 s₂ (1, 2) from rfl,
      onePassStep_tau_of_root_ne W 2 s₂ (1, 2) h12 0]
    simp [hC1', hC2', hs₂_tau]
  · rw [show s₃ = onePassStep W 2 s₂ (1, 2) from rfl,
      onePassStep_dgm_of_root_ne W 2 s₂ (1, 2) h12]
    have hr1 : s₂.root 1 = 0 := by simp [hs₂_root]
    have hr2 : s₂.root 2 = 2 := by simp [hs₂_root]
    have ht0 : (s₂.tau 0).untopD 0 = 1 := by simp [hs₂_tau]
    have ht2 : (s₂.tau 2).untopD 0 = 2 := by
      rw [hs₂_tau]
      simp only [Fin.reduceEq, or_self, ↓reduceIte, WithTop.untopD_coe]
    simp [hC1', hC2', hW12, hs₂_dgm, hr1, hr2, ht0, ht2]

/-- Exact $2$-cluster vertex birth time of vertex `0` on `counterexamplePath4` is `1`. -/
theorem counterexample_kClusterVertexTime_zero :
    kClusterVertexTime counterexamplePath4 counterexampleWeight4 2 0 = (1 : WithTop ℝ≥0) := by
  rw [← onePassRun_tau_eq_kClusterVertexTime counterexampleEdges4_sorted le_rfl 0]
  exact counterexample_onePassRun_eval.1

/-- Exact $2$-cluster persistence diagram of `counterexamplePath4` is `{(2, 3)}`. -/
theorem counterexample_kClusterDiagram_eq :
    kClusterDiagram counterexamplePath4 counterexampleWeight4 2 = {(2, 3)} := by
  rw [← onePassRun_dgm_eq_kClusterDiagram_of_injOn counterexampleWeight4_injOn
    counterexampleEdges4_sorted le_rfl]
  exact counterexample_onePassRun_eval.2

/-- Helper evaluating literal Algorithm 1 (`SIZE(u) + SIZE(v) > k`) from any constant initial
vertex filtration `τ₀ : WithTop ℝ≥0` on `counterexamplePath4` with `k = 2`. -/
private lemma counterexample_literal_eval (τ₀ : WithTop ℝ≥0) :
    let st := counterexampleEdges4.foldl (onePassStepLiteral counterexampleWeight4 2)
      ⟨⊥, fun _ ↦ τ₀, id, 0, 0⟩
    st.tau 0 = τ₀ ∧ st.dgm = {(τ₀.untopD 0, 3)} := by
  let W := counterexampleWeight4
  have hW12 : W s(1, 2) = 3 := by simp [W, counterexampleWeight4]
  let s₀ : OnePassState (Fin 4) := ⟨⊥, fun _ ↦ τ₀, id, 0, 0⟩
  let s₁ := onePassStepLiteral W 2 s₀ (0, 1)
  let s₂ := onePassStepLiteral W 2 s₁ (2, 3)
  let s₃ := onePassStepLiteral W 2 s₂ (1, 2)
  have hC0 : s₀.component 0 = {0} := by ext y; simp [s₀, OnePassState.mem_component]
  have hC1 : s₀.component 1 = {1} := by ext y; simp [s₀, OnePassState.mem_component]
  have h01 : s₀.root 0 ≠ s₀.root 1 := by simp [s₀]
  have hs₁_tau : s₁.tau = fun _ ↦ τ₀ := by
    funext x
    dsimp only [s₁, onePassStepLiteral]
    simp only [h01, ↓reduceIte, hC0, hC1]
    simp [s₀]
  have hs₁_dgm : s₁.dgm = 0 := by
    dsimp only [s₁, onePassStepLiteral]
    simp only [h01, ↓reduceIte, hC0, hC1]
    simp [s₀]
  have hs₁_root : s₁.root = fun x : Fin 4 ↦ if x = 0 ∨ x = 1 then 0 else x := by
    funext x
    have hkey : filtrationVertexKey (fun _ : Fin 4 ↦ τ₀) 0 ≤
        filtrationVertexKey (fun _ : Fin 4 ↦ τ₀) 1 := by
      rw [filtrationVertexKey_le_iff]; right; exact ⟨rfl, by decide⟩
    dsimp only [s₁, onePassStepLiteral]
    simp only [h01, ↓reduceIte, hC0, hC1]
    simp [s₀, hkey]
  have hC2 : s₁.component 2 = {2} := by
    ext y
    simp only [OnePassState.mem_component, hs₁_root, Finset.mem_singleton]
    fin_cases y <;> decide
  have hC3 : s₁.component 3 = {3} := by
    ext y
    simp only [OnePassState.mem_component, hs₁_root, Finset.mem_singleton]
    fin_cases y <;> decide
  have h23 : s₁.root 2 ≠ s₁.root 3 := by simp [hs₁_root]
  have hs₂_tau : s₂.tau = fun _ ↦ τ₀ := by
    funext x
    dsimp only [s₂, onePassStepLiteral]
    simp only [h23, ↓reduceIte, hC2, hC3]
    simp [hs₁_tau]
  have hs₂_dgm : s₂.dgm = 0 := by
    dsimp only [s₂, onePassStepLiteral]
    simp only [h23, ↓reduceIte, hC2, hC3]
    simp [hs₁_dgm]
  have hs₂_root : s₂.root = fun x : Fin 4 ↦ if x = 0 ∨ x = 1 then 0 else 2 := by
    funext x
    have hkey : filtrationVertexKey (fun _ : Fin 4 ↦ τ₀) 2 ≤
        filtrationVertexKey (fun _ : Fin 4 ↦ τ₀) 3 := by
      rw [filtrationVertexKey_le_iff]; right; exact ⟨rfl, by decide⟩
    have hr2 : s₁.root 2 = 2 := by simp [hs₁_root]
    have hr3 : s₁.root 3 = 3 := by simp [hs₁_root]
    dsimp only [s₂, onePassStepLiteral]
    simp only [h23, ↓reduceIte]
    rw [hC2, hC3, hr2, hr3]
    simp only [Finset.card_singleton, Nat.reduceAdd, lt_self_iff_false, ↓reduceIte, hs₁_tau, hkey,
      Finset.mem_singleton]
    fin_cases x <;> simp [hs₁_root]
  have hC1' : s₂.component 1 = {0, 1} := by
    ext y
    simp only [OnePassState.mem_component, hs₂_root, Finset.mem_insert, Finset.mem_singleton]
    fin_cases y <;> decide
  have hC2' : s₂.component 2 = {2, 3} := by
    ext y
    simp only [OnePassState.mem_component, hs₂_root, Finset.mem_insert, Finset.mem_singleton]
    fin_cases y <;> decide
  have h12 : s₂.root 1 ≠ s₂.root 2 := by simp [hs₂_root]
  change s₃.tau 0 = τ₀ ∧ s₃.dgm = {(τ₀.untopD 0, 3)}
  constructor
  · dsimp only [s₃, onePassStepLiteral]
    simp only [h12, ↓reduceIte, hC1', hC2']
    simp [hs₂_tau]
  · dsimp only [s₃, onePassStepLiteral]
    simp only [h12, ↓reduceIte, hC1', hC2', hW12, hs₂_dgm]
    simp [hs₂_tau]

/-- **Counterexample to Literal `main.tex:223` (Vertex Filtration, `⊤`-Init)**: literal
`SIZE(u) + SIZE(v) > k` leaves `τ(0) = ⊤ ≠ 1 = kClusterVertexTime`. -/
theorem onePassRunLiteral_counterexample_tau_ne :
    (onePassRunLiteral counterexampleWeight4 2 counterexampleEdges4).tau 0 ≠
      kClusterVertexTime counterexamplePath4 counterexampleWeight4 2 0 := by
  have hev : (onePassRunLiteral counterexampleWeight4 2 counterexampleEdges4).tau 0 = ⊤ := by
    rw [onePassRunLiteral, OnePassState.init_eq]
    exact (counterexample_literal_eval ⊤).1
  rw [hev, counterexample_kClusterVertexTime_zero]
  exact WithTop.top_ne_coe

/-- **Counterexample to Literal `main.tex:223` (Persistence Diagram, `⊤`-Init)**: literal
`SIZE(u) + SIZE(v) > k` produces `{(0, 3)} ≠ {(2, 3)} = kClusterDiagram`. -/
theorem onePassRunLiteral_counterexample_dgm_ne :
    (onePassRunLiteral counterexampleWeight4 2 counterexampleEdges4).dgm ≠
      kClusterDiagram counterexamplePath4 counterexampleWeight4 2 := by
  have hev : (onePassRunLiteral counterexampleWeight4 2 counterexampleEdges4).dgm = {(0, 3)} := by
    rw [onePassRunLiteral, OnePassState.init_eq]
    exact (counterexample_literal_eval ⊤).2
  rw [hev, counterexample_kClusterDiagram_eq]
  intro h
  have hmem : ((0 : ℝ≥0), (3 : ℝ≥0)) ∈ ({(2, 3)} : Multiset (ℝ≥0 × ℝ≥0)) := by
    rw [← h]; simp
  simp at hmem

/-- **Counterexample to Literal `main.tex:223` (Vertex Filtration, `0`-Init)**: literal
`SIZE(u) + SIZE(v) > k` with `0`-initialization (`main.tex:188, 217`) leaves
`τ(0) = 0 ≠ 1 = kClusterVertexTime`. -/
theorem onePassRunLiteralZeroInit_counterexample_tau_ne :
    (onePassRunLiteralZeroInit counterexampleWeight4 2 counterexampleEdges4).tau 0 ≠
      kClusterVertexTime counterexamplePath4 counterexampleWeight4 2 0 := by
  have hev : (onePassRunLiteralZeroInit counterexampleWeight4 2 counterexampleEdges4).tau 0 =
      (0 : WithTop ℝ≥0) := by
    rw [onePassRunLiteralZeroInit, OnePassState.initZero_eq]
    exact (counterexample_literal_eval (0 : WithTop ℝ≥0)).1
  rw [hev, counterexample_kClusterVertexTime_zero]
  simp

/-- Under `0`-initialization (`main.tex:188, 217`), literal `SIZE(u) + SIZE(v) > k` outputs
`{(0, 3)}` on `counterexamplePath4` for `k = 2`. -/
theorem onePassRunLiteralZeroInit_counterexample_dgm_eq :
    (onePassRunLiteralZeroInit counterexampleWeight4 2 counterexampleEdges4).dgm = {(0, 3)} := by
  rw [onePassRunLiteralZeroInit, OnePassState.initZero_eq]
  exact (counterexample_literal_eval (0 : WithTop ℝ≥0)).2

/-- **Counterexample to Literal `main.tex:223` (Persistence Diagram, `0`-Init)**: literal
`SIZE(u) + SIZE(v) > k` produces `{(0, 3)} ≠ {(2, 3)} = kClusterDiagram`. -/
theorem onePassRunLiteralZeroInit_counterexample_dgm_ne :
    (onePassRunLiteralZeroInit counterexampleWeight4 2 counterexampleEdges4).dgm ≠
      kClusterDiagram counterexamplePath4 counterexampleWeight4 2 := by
  rw [onePassRunLiteralZeroInit_counterexample_dgm_eq, counterexample_kClusterDiagram_eq]
  intro h
  have hmem : ((0 : ℝ≥0), (3 : ℝ≥0)) ∈ ({(2, 3)} : Multiset (ℝ≥0 × ℝ≥0)) := by
    rw [← h]; simp
  simp at hmem

end LiteralCounterexample

end Papers.arxiv_2310_00350
