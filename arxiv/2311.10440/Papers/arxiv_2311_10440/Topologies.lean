module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Oswald, Brandon Rozek, "Parallel
   Verification of Natural Deduction Proof Graphs", arXiv:2311.10440,
   https://arxiv.org/abs/2311.10440, DOI: https://doi.org/10.4204/EPTCS.396.4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10440.ParallelVerification

/-!
# Directed Acyclic Network Topologies (DANTs) and Scaling Analysis

Formalizes Section 4 (`main.tex:775-879`) of Oswald and Rozek (`arXiv:2311.10440`):
- **Straight Line `(n)`** (`straightDANT`, `main.tex:811-816, 852, 864`): `1` assumption followed
  by `n - 1` disjunction introductions, yielding `n` total vertices across `n` singleton layers of
  width `1`.
- **Parallel Branches `(b, n)`** (`branchDANT`, `main.tex:818-825, 853, 864`): `b` independent
  assumptions each followed by `n` disjunction introductions (`n + 1` layers of width `b`),
  combined via `b - 1` iterative conjunction introductions into a single conclusion (`(n + 1) * b +
  (b - 1)` total vertices across `n + b` layers).
- **Tree `(h)`** (`treeDANT`, `main.tex:826-829, 854-855, 864, 867`): balanced binary tree of
  `2 ^ h` Layer-0 assumptions combined through `h` levels of conjunction introductions (`2 ^ (h +
  1) - 1` total vertices across `h + 1` layers of widths `2 ^ (h - k)`).
- Exact acyclicity, validity, acceptance by all four verifiers (`Algorithms 1–4`), layer equations,
  per-layer widths, PRAM work/span comparisons, and concrete strong-scaling benchmark instances
  (`n = 150`, `(b, n) = (150, 100)`, `h = 16`).
-/

namespace Papers.arxiv_2311_10440

@[expose] public section

/-! ### Reusable List Layer-Filtering Lemmas -/

private theorem filter_flatMap {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp [List.flatMap_cons, List.filter_append, ih]

private theorem flatMap_range_eq_single {β : Type*} (m k : ℕ) (hk : k < m) (g : ℕ → List β)
    (hZero : ∀ j < m, j ≠ k → g j = []) :
    (List.range m).flatMap g = g k := by
  induction m with
  | zero => omega
  | succ m' ih =>
      rw [List.range_succ, List.flatMap_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
      · have hm' : g m' = [] := hZero m' (Nat.lt_succ_self m') (Nat.ne_of_gt hlt)
        rw [ih hlt (fun j hj hne => hZero j (Nat.lt_succ_of_lt hj) hne)]
        simp [hm']
      · subst hEq
        have hLeft : (List.range k).flatMap g = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j hj
          have hjlt : j < k := List.mem_range.mp hj
          exact hZero j (Nat.lt_succ_of_lt hjlt) (Nat.ne_of_lt hjlt)
        rw [hLeft]
        simp

private theorem filter_range_eq_singleton {n k : ℕ} (hk : k < n) {p : ℕ → Bool}
    (hIff : ∀ m < n, p m = true ↔ m = k) :
    (List.range n).filter p = [k] := by
  have hFlat : ∀ r : ℕ, (List.range r).filter p =
      (List.range r).flatMap (fun m => if p m then [m] else []) := by
    intro r
    induction r with
    | zero => rfl
    | succ r' ih =>
        rw [List.range_succ, List.filter_append, List.flatMap_append, ih]
        cases hpr : p r'
        · simp [List.filter, hpr]
        · simp [List.filter, hpr]
  rw [hFlat n]
  rw [flatMap_range_eq_single n k hk (fun m => if p m then [m] else [])]
  · have hkTrue : p k = true := (hIff k hk).mpr rfl
    simp [hkTrue]
  · intro j hj hne
    have hjFalse : p j = false := by
      cases hpj : p j
      · rfl
      · exact False.elim (hne ((hIff j hj).mp hpj))
    simp [hjFalse]

private theorem sum_replicate_nat (m c : ℕ) : (List.replicate m c).sum = m * c := by
  induction m with
  | zero => simp
  | succ m' ih =>
      simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
      omega

private theorem listMax_le_of_forall {xs : List ℕ} {B : ℕ} (h : ∀ x ∈ xs, x ≤ B) :
    ProofGraph.listMax xs ≤ B := by
  induction xs with
  | nil => exact Nat.zero_le B
  | cons x xs ih =>
      simp only [ProofGraph.listMax_cons, Nat.max_le]
      exact ⟨h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-! ### 1. Straight Line `(n)` Topology (`main.tex:811-816`) -/

/-- Formula chain at node `k` in `Straight Line (n)`: `atom 0` at `k = 0`, followed by iterated
right-disjunction introductions `(⋯ ((p₀ ∨ p₁) ∨ p₂) ⋯ ∨ p_k)` (`main.tex:812-814`). -/
def straightFormula : ℕ → Formula ℕ
  | 0 => .atom 0
  | k + 1 => .disj (straightFormula k) (.atom (k + 1))

/-- **Straight Line `(n)`** DANT proof graph (`main.tex:811-816`): parameterized by total node
count `n`, with a single assumption at `0` and `n - 1` chained disjunction introductions. -/
def straightDANT (n : ℕ) : ProofGraph ℕ ℕ where
  nodeList := List.range n
  nodeList_nodup := List.nodup_range
  formula := straightFormula
  just := fun k => if k == 0 then .assume else .disjIntroRight
  parents := fun k => if 0 < k ∧ k < n then [k - 1] else []
  parents_mem := by
    intro k _ m hm
    split_ifs at hm with hk
    · simp only [List.mem_singleton] at hm
      subst hm
      rw [List.mem_range]
      omega
    · cases hm
  parents_outside := by
    intro k hkOut
    rw [List.mem_range] at hkOut
    have hNot : ¬ (0 < k ∧ k < n) := fun h => hkOut h.2
    simp [hNot]

/-- Exact vertex count of `Straight Line (n)`: `n` vertices (`main.tex:811-812`). -/
@[simp]
theorem straightDANT_nodeList_length (n : ℕ) :
    (straightDANT n).nodeList.length = n :=
  List.length_range

/-- `Straight Line (n)` is acyclic for every `n`. -/
theorem straightDANT_isAcyclic (n : ℕ) : (straightDANT n).IsAcyclic := by
  have hSub : Subrelation (straightDANT n).EdgeRel (· < ·) := by
    intro m k hmk
    rw [ProofGraph.EdgeRel_def] at hmk
    unfold straightDANT at hmk
    dsimp only at hmk
    split_ifs at hmk with hk
    · simp only [List.mem_singleton] at hmk
      omega
    · cases hmk
  exact Subrelation.wf hSub wellFounded_lt

/-- `Straight Line (n)` is a valid natural deduction proof graph for every `n`. -/
theorem straightDANT_isValid (n : ℕ) : (straightDANT n).IsValidProofGraph := by
  refine ⟨fun _ => {.atom 0}, ?_⟩
  intro k hk
  have hkn : k < n := List.mem_range.mp hk
  cases k with
  | zero =>
      rfl
  | succ j =>
      have hj : 0 < j + 1 ∧ j + 1 < n := ⟨Nat.succ_pos j, hkn⟩
      simp [straightDANT, hj, straightFormula]

/-- All four verification algorithms (`Algorithms 1–4`) accept `Straight Line (n)`. -/
theorem straightDANT_verified_all (numThreads n : ℕ) :
    verifySingle (straightDANT n) (straightDANT_isAcyclic n) = true ∧
      verifyParallel numThreads (straightDANT n) (straightDANT_isAcyclic n) = true ∧
      verifyLoadBalance numThreads (straightDANT n) (straightDANT_isAcyclic n) = true ∧
      verifySyntaxFirst numThreads (straightDANT n) (straightDANT_isAcyclic n) = true := by
  have hV := straightDANT_isValid n
  exact ⟨(verifySingle_correct _ _).mpr hV,
    (verifyParallel_correct numThreads _ _).mpr hV,
    (verifyLoadBalance_correct numThreads _ _).mpr hV,
    (verifySyntaxFirst_correct numThreads _ _).mpr hV⟩

/-- Equation (1) layer assignment on `Straight Line (n)`: node `k < n` lies on layer `k`. -/
theorem straightDANT_layer (n : ℕ) {k : ℕ} (hk : k < n) :
    (straightDANT n).layer (straightDANT_isAcyclic n) k = k := by
  induction k with
  | zero =>
      exact (straightDANT n).layer_of_assume (straightDANT_isAcyclic n) rfl
  | succ j ih =>
      rw [(straightDANT n).layer_eq_listMax (straightDANT_isAcyclic n) (j + 1)]
      have hJust : ((straightDANT n).just (j + 1) == .assume) = false := rfl
      have hPar : (straightDANT n).parents (j + 1) = [j] := by
        simp [straightDANT, hk]
      rw [hJust, hPar]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        ProofGraph.listMax_cons, ProofGraph.listMax_nil, ih (Nat.lt_of_succ_lt hk)]
      omega

/-- Singleton layer property of `Straight Line (n)` (`main.tex:815-816, 857`): every layer `k < n`
contains the single node `[k]` (layer width `1`). -/
theorem straightDANT_layerNodesList (n : ℕ) {k : ℕ} (hk : k < n) :
    (straightDANT n).layerNodesList (straightDANT_isAcyclic n) k = [k] := by
  rw [ProofGraph.layerNodesList_def]
  change (List.range n).filter _ = [k]
  apply filter_range_eq_singleton hk
  intro m hm
  rw [beq_iff_eq, straightDANT_layer n hm]

/-- Every layer `k < n` of `Straight Line (n)` has width `1`, preventing intra-layer parallelism
(`main.tex:815-816, 865`). -/
theorem straightDANT_layer_width_one (n : ℕ) {k : ℕ} (hk : k < n) :
    ((straightDANT n).layerNodesList (straightDANT_isAcyclic n) k).length = 1 := by
  rw [straightDANT_layerNodesList n hk]
  rfl

/-- Number of layers in `Straight Line (n)` for `0 < n` equals `n`. -/
theorem straightDANT_numLayers {n : ℕ} (hn : 0 < n) :
    (straightDANT n).numLayers (straightDANT_isAcyclic n) = n := by
  rw [ProofGraph.numLayers_def]
  have hNonEmpty : (straightDANT n).nodeList.isEmpty = false := by
    simp [straightDANT, Nat.ne_of_gt hn]
  rw [hNonEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hMaxLe : ProofGraph.listMax
      ((straightDANT n).nodeList.map ((straightDANT n).layer (straightDANT_isAcyclic n))) ≤
        n - 1 := by
    apply listMax_le_of_forall
    intro x hx
    rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
    have hmn : m < n := List.mem_range.mp hm
    rw [straightDANT_layer n hmn]
    omega
  have hMaxGe : n - 1 ≤ ProofGraph.listMax
      ((straightDANT n).nodeList.map ((straightDANT n).layer (straightDANT_isAcyclic n))) := by
    have hMem : n - 1 ∈ (straightDANT n).nodeList := by
      simp only [straightDANT, List.mem_range]
      omega
    have hLay : (straightDANT n).layer (straightDANT_isAcyclic n) (n - 1) = n - 1 :=
      straightDANT_layer n (by omega)
    have hMemMap : (straightDANT n).layer (straightDANT_isAcyclic n) (n - 1) ∈
        (straightDANT n).nodeList.map ((straightDANT n).layer (straightDANT_isAcyclic n)) :=
      List.mem_map_of_mem hMem
    have hLe := ProofGraph.le_listMax_of_mem hMemMap
    omega
  omega

/-- No parallel critical-path reduction for Algorithm 2 on `Straight Line (n)`:
`parallelSpanAlg2 = serialWork = 2 * n` (`main.tex:815-816`). -/
theorem straightDANT_spanAlg2_eq_serialWork {n : ℕ} (hn : 0 < n) :
    parallelSpanAlg2 (straightDANT n) (straightDANT_isAcyclic n) = serialWork (straightDANT n) := by
  simp [parallelSpanAlg2_def, serialWork_def, straightDANT_numLayers hn]

/-- Strong-scaling benchmark witness `Straight Line (150)` (`main.tex:852`): `150` nodes, `150`
layers, and width `1` on every layer. -/
theorem straightDANT_150_profile :
    (straightDANT 150).nodeList.length = 150 ∧
      (straightDANT 150).numLayers (straightDANT_isAcyclic 150) = 150 ∧
      ∀ k < 150, ((straightDANT 150).layerNodesList (straightDANT_isAcyclic 150) k).length = 1 :=
  ⟨rfl, straightDANT_numLayers (by decide), fun _ hk => straightDANT_layer_width_one 150 hk⟩

/-! ### 2. Parallel Branches `(b, n)` Topology (`main.tex:818-825`) -/

/-- Formula along branch `j` at step `k ≤ n` in `Parallel Branches (b, n)`. -/
def branchChainFormula : ℕ → ℕ → Formula (ℕ × ℕ)
  | 0, j => .atom (0, j)
  | k + 1, j => .disj (branchChainFormula k j) (.atom (k + 1, j))

/-- Iterative left-associated conjunction of completed branch conclusions `0 .. s`
(`main.tex:821-823`). -/
def branchCombineFormula (n : ℕ) : ℕ → Formula (ℕ × ℕ)
  | 0 => branchChainFormula n 0
  | s + 1 => .conj (branchCombineFormula n s) (branchChainFormula n (s + 1))

/-- Formula labelling each vertex `u = (k, j)` in `Parallel Branches (b, n)`. -/
def branchFormula (n : ℕ) (u : ℕ × ℕ) : Formula (ℕ × ℕ) :=
  if u.1 ≤ n then
    branchChainFormula u.1 u.2
  else
    branchCombineFormula n (u.1 - n)

private theorem branchFormula_combine (n s : ℕ) :
    branchFormula n (n + s, 0) = branchCombineFormula n s := by
  cases s with
  | zero =>
      simp [branchFormula, branchCombineFormula]
  | succ t =>
      have hNotLe : ¬ (n + (t + 1) ≤ n) := by omega
      have hSub : n + (t + 1) - n = t + 1 := by omega
      simp [branchFormula, hNotLe, hSub]

/-- Accumulated assumption set of combined branches `0 .. s`. -/
def branchCombineAssump : ℕ → Finset (Formula (ℕ × ℕ))
  | 0 => {.atom (0, 0)}
  | s + 1 => branchCombineAssump s ∪ {.atom (0, s + 1)}

/-- Canonical assumption assignment at vertex `u = (k, j)` in `Parallel Branches (b, n)`. -/
def branchAssump (n : ℕ) (u : ℕ × ℕ) : Finset (Formula (ℕ × ℕ)) :=
  if u.1 ≤ n then
    {.atom (0, u.2)}
  else
    branchCombineAssump (u.1 - n)

private theorem branchAssump_combine (n s : ℕ) :
    branchAssump n (n + s, 0) = branchCombineAssump s := by
  cases s with
  | zero =>
      simp [branchAssump, branchCombineAssump]
  | succ t =>
      have hNotLe : ¬ (n + (t + 1) ≤ n) := by omega
      have hSub : n + (t + 1) - n = t + 1 := by omega
      simp [branchAssump, hNotLe, hSub]

/-- Nodes on layer `k` of `Parallel Branches (b, n)`. -/
def branchLayerList (b n k : ℕ) : List (ℕ × ℕ) :=
  if b == 0 then
    []
  else if k ≤ n then
    (List.range b).map (fun j => (k, j))
  else if k < n + b then
    [(k, 0)]
  else
    []

/-- Incoming parents of vertex `u` in `Parallel Branches (b, n)`. -/
def branchParents (b n : ℕ) (u : ℕ × ℕ) : List (ℕ × ℕ) :=
  if 0 < b then
    if 0 < u.1 ∧ u.1 ≤ n ∧ u.2 < b then
      [(u.1 - 1, u.2)]
    else if n < u.1 ∧ u.1 < n + b ∧ u.2 = 0 then
      [(u.1 - 1, 0), (n, u.1 - n)]
    else
      []
  else
    []

private theorem mem_branchNodeList_iff (b n : ℕ) (u : ℕ × ℕ) :
    u ∈ (if b == 0 then [] else (List.range (n + b)).flatMap (branchLayerList b n)) ↔
      0 < b ∧ ((u.1 ≤ n ∧ u.2 < b) ∨ (n < u.1 ∧ u.1 < n + b ∧ u.2 = 0)) := by
  cases b with
  | zero =>
      simp
  | succ b' =>
      have hb : 0 < b' + 1 := Nat.succ_pos b'
      have hBeq : ((b' + 1) == 0) = false := rfl
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range, hb,
        true_and]
      constructor
      · rintro ⟨k, hklt, huL⟩
        unfold branchLayerList at huL
        rw [hBeq] at huL
        simp only [Bool.false_eq_true, ↓reduceIte] at huL
        split_ifs at huL with hkn
        · rcases List.mem_map.mp huL with ⟨j, hj, rfl⟩
          exact Or.inl ⟨hkn, List.mem_range.mp hj⟩
        · simp only [List.mem_singleton] at huL
          subst huL
          exact Or.inr ⟨by omega, hklt, rfl⟩
      · intro hCond
        rcases hCond with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · refine ⟨u.1, by omega, ?_⟩
          unfold branchLayerList
          rw [hBeq]
          simp only [Bool.false_eq_true, ↓reduceIte, h1, List.mem_map, List.mem_range]
          exact ⟨u.2, h2, Prod.ext rfl rfl⟩
        · refine ⟨u.1, h2, ?_⟩
          have hNotLe : ¬ u.1 ≤ n := by omega
          unfold branchLayerList
          rw [hBeq]
          simp only [Bool.false_eq_true, ↓reduceIte, hNotLe, h2, List.mem_singleton]
          exact Prod.ext rfl h3

/-- **Parallel Branches `(b, n)`** DANT proof graph (`main.tex:818-825`): `b` independent
assumptions each extended by `n` disjunction introductions, followed by `b - 1` iterative
conjunction introductions combining all branches into one conclusion. -/
def branchDANT (b n : ℕ) : ProofGraph (ℕ × ℕ) (ℕ × ℕ) where
  nodeList := if b == 0 then [] else (List.range (n + b)).flatMap (branchLayerList b n)
  nodeList_nodup := by
    cases b with
    | zero => simp
    | succ b' =>
        have hBeq : ((b' + 1) == 0) = false := rfl
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro k _
          unfold branchLayerList
          rw [hBeq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2)
          · exact List.nodup_singleton _
          · exact List.nodup_nil
        · apply List.nodup_range.pairwise_of_forall_ne
          intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [List.disjoint_left]
          intro u hu₁ hu₂
          have hfst : ∀ {k}, u ∈ branchLayerList (b' + 1) n k → u.1 = k := by
            intro k hu
            unfold branchLayerList at hu
            rw [hBeq] at hu
            simp only [Bool.false_eq_true, ↓reduceIte] at hu
            split_ifs at hu
            · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
              rfl
            · simp only [List.mem_singleton] at hu
              subst hu
              rfl
            · cases hu
          exact hne ((hfst hu₁).symm.trans (hfst hu₂))
  formula := branchFormula n
  just := fun u =>
    if u.1 == 0 then .assume else if u.1 ≤ n then .disjIntroRight else .conjIntro
  parents := branchParents b n
  parents_mem := by
    intro u _ m hm
    rw [mem_branchNodeList_iff]
    unfold branchParents at hm
    split_ifs at hm with hb hCh hComb
    · simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨hb, Or.inl ⟨by omega, hCh.2.2⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · by_cases hEqN : u.1 - 1 ≤ n
        · exact ⟨hb, Or.inl ⟨hEqN, hb⟩⟩
        · exact ⟨hb, Or.inr ⟨by omega, by omega, rfl⟩⟩
      · exact ⟨hb, Or.inl ⟨Nat.le_refl n, by omega⟩⟩
    · cases hm
    · cases hm
  parents_outside := by
    intro u huOut
    rw [mem_branchNodeList_iff] at huOut
    unfold branchParents
    split_ifs with hb hCh hComb
    · exact False.elim (huOut ⟨hb, Or.inl ⟨hCh.2.1, hCh.2.2⟩⟩)
    · exact False.elim (huOut ⟨hb, Or.inr hComb⟩)
    · rfl
    · rfl

/-- Characterization of vertex membership in `branchDANT b n`. -/
theorem mem_branchDANT_nodeList (b n : ℕ) (u : ℕ × ℕ) :
    u ∈ (branchDANT b n).nodeList ↔
      0 < b ∧ ((u.1 ≤ n ∧ u.2 < b) ∨ (n < u.1 ∧ u.1 < n + b ∧ u.2 = 0)) :=
  mem_branchNodeList_iff b n u

/-- `Parallel Branches (b, n)` is acyclic for all `b, n`. -/
theorem branchDANT_isAcyclic (b n : ℕ) : (branchDANT b n).IsAcyclic := by
  have hSub : Subrelation (branchDANT b n).EdgeRel (InvImage (· < ·) Prod.fst) := by
    intro m u hmu
    rw [ProofGraph.EdgeRel_def] at hmu
    unfold branchDANT branchParents at hmu
    dsimp only at hmu
    split_ifs at hmu with hb hCh hComb
    · simp only [List.mem_singleton] at hmu
      subst hmu
      change u.1 - 1 < u.1
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmu
      rcases hmu with rfl | rfl
      · change u.1 - 1 < u.1
        omega
      · change n < u.1
        exact hComb.1
    · cases hmu
    · cases hmu
  exact Subrelation.wf hSub (InvImage.wf Prod.fst wellFounded_lt)

/-- `Parallel Branches (b, n)` is a valid natural deduction proof graph for all `b, n`. -/
theorem branchDANT_isValid (b n : ℕ) : (branchDANT b n).IsValidProofGraph := by
  refine ⟨branchAssump n, ?_⟩
  intro u hu
  rcases (mem_branchDANT_nodeList b n u).mp hu with ⟨hb, hCase⟩
  rcases u with ⟨k, j⟩
  rcases hCase with ⟨hkn, hjb⟩ | ⟨hnk, hknb, hj0⟩
  · dsimp only at hkn hjb
    cases k with
    | zero =>
        simp [branchDANT, branchParents, hb, branchFormula, branchChainFormula, branchAssump]
    | succ k' =>
        have hCh : 0 < k' + 1 ∧ k' + 1 ≤ n ∧ j < b := ⟨Nat.succ_pos k', hkn, hjb⟩
        have hk'Le : k' ≤ n := Nat.le_of_succ_le hkn
        simp [branchDANT, branchParents, hb, hCh, hk'Le, branchFormula,
          branchChainFormula, branchAssump]
  · dsimp only at hnk hknb hj0
    subst hj0
    obtain ⟨s, rfl⟩ : ∃ s, k = n + (s + 1) := ⟨k - n - 1, by omega⟩
    have hNotZero : ((n + (s + 1)) == 0) = false := by
      rw [beq_eq_false_iff_ne]
      omega
    have hNotLe : ¬ (n + (s + 1) ≤ n) := by omega
    have hComb : n < n + (s + 1) ∧ n + (s + 1) < n + b ∧ (0 : ℕ) = 0 := ⟨hnk, hknb, rfl⟩
    have hParEq : branchParents b n (n + (s + 1), 0) = [(n + s, 0), (n, s + 1)] := by
      unfold branchParents
      have hSub1 : n + (s + 1) - 1 = n + s := by omega
      have hSub2 : n + (s + 1) - n = s + 1 := by omega
      simp [hb, hNotLe, hComb, hSub1, hSub2]
    change ProofGraph.evalStep
        (if (n + (s + 1)) == 0 then .assume
          else if n + (s + 1) ≤ n then .disjIntroRight else .conjIntro)
        (branchFormula n (n + (s + 1), 0))
        ((branchParents b n (n + (s + 1), 0)).map
          (fun m => (branchFormula n m, branchAssump n m))) =
        some (branchAssump n (n + (s + 1), 0))
    rw [hNotZero, hParEq]
    simp only [hNotLe, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    rw [branchFormula_combine n (s + 1), branchFormula_combine n s,
      branchAssump_combine n (s + 1), branchAssump_combine n s]
    have hRightF : branchFormula n (n, s + 1) = branchChainFormula n (s + 1) := by
      simp [branchFormula]
    have hRightA : branchAssump n (n, s + 1) = {.atom (0, s + 1)} := by
      simp [branchAssump]
    rw [hRightF, hRightA]
    simp [branchCombineFormula, branchCombineAssump]

/-- All four verification algorithms (`Algorithms 1–4`) accept `Parallel Branches (b, n)`. -/
theorem branchDANT_verified_all (numThreads b n : ℕ) :
    verifySingle (branchDANT b n) (branchDANT_isAcyclic b n) = true ∧
      verifyParallel numThreads (branchDANT b n) (branchDANT_isAcyclic b n) = true ∧
      verifyLoadBalance numThreads (branchDANT b n) (branchDANT_isAcyclic b n) = true ∧
      verifySyntaxFirst numThreads (branchDANT b n) (branchDANT_isAcyclic b n) = true := by
  have hV := branchDANT_isValid b n
  exact ⟨(verifySingle_correct _ _).mpr hV,
    (verifyParallel_correct numThreads _ _).mpr hV,
    (verifyLoadBalance_correct numThreads _ _).mpr hV,
    (verifySyntaxFirst_correct numThreads _ _).mpr hV⟩

/-- Equation (1) layer assignment on `Parallel Branches (b, n)`: every vertex `u = (k, j)` in
`branchDANT b n` lies on layer `k`. -/
theorem branchDANT_layer (b n : ℕ) :
    ∀ {u : ℕ × ℕ}, u ∈ (branchDANT b n).nodeList →
      (branchDANT b n).layer (branchDANT_isAcyclic b n) u = u.1 := by
  suffices hStrong : ∀ K (u : ℕ × ℕ), u.1 = K → u ∈ (branchDANT b n).nodeList →
      (branchDANT b n).layer (branchDANT_isAcyclic b n) u = K by
    intro u hu
    exact hStrong u.1 u rfl hu
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
      rintro ⟨k, j⟩ rfl hu
      have huMem := (mem_branchDANT_nodeList b n (k, j)).mp hu
      rcases huMem with ⟨hb, hCase⟩
      cases k with
      | zero =>
          exact (branchDANT b n).layer_of_assume (branchDANT_isAcyclic b n) rfl
      | succ k' =>
          rw [(branchDANT b n).layer_eq_listMax (branchDANT_isAcyclic b n) (k' + 1, j)]
          have hNotAssm : ((branchDANT b n).just (k' + 1, j) == .assume) = false := by
            have hZ : ((k' + 1) == 0) = false := rfl
            unfold branchDANT
            dsimp only
            rw [hZ]
            simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · rfl
            · rfl
          rw [hNotAssm]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hCase with ⟨hkn, hjb⟩ | ⟨hnk, hknb, hj0⟩
          · dsimp only at hkn hjb
            have hCh : 0 < k' + 1 ∧ k' + 1 ≤ n ∧ j < b := ⟨Nat.succ_pos k', hkn, hjb⟩
            have hPar : (branchDANT b n).parents (k' + 1, j) = [(k', j)] := by
              simp [branchDANT, branchParents, hb, hCh]
            have hk'Mem : (k', j) ∈ (branchDANT b n).nodeList := by
              rw [mem_branchDANT_nodeList]
              exact ⟨hb, Or.inl ⟨Nat.le_of_succ_le hkn, hjb⟩⟩
            have hLayPrev := ih k' (Nat.lt_succ_self k') (k', j) rfl hk'Mem
            rw [hPar]
            simp only [List.map_cons, List.map_nil, ProofGraph.listMax_cons,
              ProofGraph.listMax_nil, hLayPrev]
            omega
          · dsimp only at hnk hknb hj0
            subst hj0
            have hNotLe : ¬ (k' + 1 ≤ n) := by omega
            have hComb : n < k' + 1 ∧ k' + 1 < n + b ∧ (0 : ℕ) = 0 := ⟨hnk, hknb, rfl⟩
            have hPar : (branchDANT b n).parents (k' + 1, 0) = [(k', 0), (n, k' + 1 - n)] := by
              simp [branchDANT, branchParents, hb, hNotLe, hComb]
            have hk'Mem : (k', 0) ∈ (branchDANT b n).nodeList := by
              rw [mem_branchDANT_nodeList]
              by_cases hk'Le : k' ≤ n
              · exact ⟨hb, Or.inl ⟨hk'Le, hb⟩⟩
              · exact ⟨hb, Or.inr ⟨by omega, by omega, rfl⟩⟩
            have hnMem : (n, k' + 1 - n) ∈ (branchDANT b n).nodeList := by
              rw [mem_branchDANT_nodeList]
              exact ⟨hb, Or.inl ⟨Nat.le_refl n, by omega⟩⟩
            have hLay1 := ih k' (Nat.lt_succ_self k') (k', 0) rfl hk'Mem
            have hLay2 := ih n hnk (n, k' + 1 - n) rfl hnMem
            rw [hPar]
            simp only [List.map_cons, List.map_nil, ProofGraph.listMax_cons,
              ProofGraph.listMax_nil, hLay1, hLay2]
            omega

/-- Exact layer list of `Parallel Branches (b, n)` on layer `k < n + b` for `0 < b`. -/
theorem branchDANT_layerNodesList {b n k : ℕ} (hb : 0 < b) (hk : k < n + b) :
    (branchDANT b n).layerNodesList (branchDANT_isAcyclic b n) k = branchLayerList b n k := by
  have hBeq : (b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hb)
  rw [ProofGraph.layerNodesList_def]
  change (if b == 0 then [] else (List.range (n + b)).flatMap (branchLayerList b n)).filter _ = _
  rw [hBeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [filter_flatMap]
  have hSubMem : ∀ j < n + b, ∀ u ∈ branchLayerList b n j,
      u ∈ (branchDANT b n).nodeList ∧ u.1 = j := by
    intro j hj u hu
    have huFlat : u ∈ (branchDANT b n).nodeList := by
      change u ∈ if b == 0 then [] else (List.range (n + b)).flatMap (branchLayerList b n)
      rw [hBeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_range]
      exact ⟨j, hj, hu⟩
    refine ⟨huFlat, ?_⟩
    unfold branchLayerList at hu
    rw [hBeq] at hu
    simp only [Bool.false_eq_true, ↓reduceIte] at hu
    split_ifs at hu
    · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
      rfl
    · simp only [List.mem_singleton] at hu
      subst hu
      rfl
  rw [flatMap_range_eq_single (n + b) k hk]
  · rw [List.filter_eq_self]
    intro u hu
    rcases hSubMem k hk u hu with ⟨huNode, huFst⟩
    rw [beq_iff_eq, branchDANT_layer b n huNode, huFst]
  · intro j hj hne
    rw [List.filter_eq_nil_iff]
    intro u hu hTrue
    rcases hSubMem j hj u hu with ⟨huNode, huFst⟩
    rw [beq_iff_eq, branchDANT_layer b n huNode, huFst] at hTrue
    exact hne hTrue

/-- Each parallel-branch layer `k ≤ n` (`0 < b`) has exact width `b` (`main.tex:820-824, 861`). -/
theorem branchDANT_branch_layer_width {b n k : ℕ} (hb : 0 < b) (hk : k ≤ n) :
    ((branchDANT b n).layerNodesList (branchDANT_isAcyclic b n) k).length = b := by
  have hBeq : (b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hb)
  rw [branchDANT_layerNodesList hb (by omega)]
  simp [branchLayerList, hBeq, hk]

/-- Exact total vertex count of `Parallel Branches (b, n)` for `0 < b`:
`(n + 1) * b + (b - 1)` vertices (`(n + 1) * b` branch nodes plus `b - 1` binary `∧I` mergers). -/
theorem branchDANT_nodeList_length {b n : ℕ} (hb : 0 < b) :
    (branchDANT b n).nodeList.length = (n + 1) * b + (b - 1) := by
  have hBeq : (b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hb)
  have hSplit : n + b = (n + 1) + (b - 1) := by omega
  change (if b == 0 then [] else (List.range (n + b)).flatMap (branchLayerList b n)).length = _
  rw [hBeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hSplit, List.range_add, List.flatMap_append, List.length_append]
  have hFirst : ((List.range (n + 1)).flatMap (branchLayerList b n)).length = (n + 1) * b := by
    rw [List.length_flatMap]
    have hMapEq : (List.range (n + 1)).map (fun k => (branchLayerList b n k).length) =
        List.replicate (n + 1) b := by
      apply List.ext_getElem (by simp)
      intro i hi₁ _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hiLe : i ≤ n := by
        simp only [List.length_map, List.length_range] at hi₁
        omega
      simp [branchLayerList, hBeq, hiLe]
    rw [hMapEq, sum_replicate_nat]
  have hSecond : (((List.range (b - 1)).map ((n + 1) + ·)).flatMap (branchLayerList b n)).length =
      b - 1 := by
    rw [List.flatMap_map, List.length_flatMap]
    have hMapOne : (List.range (b - 1)).map (fun i => (branchLayerList b n ((n + 1) + i)).length) =
        List.replicate (b - 1) 1 := by
      apply List.ext_getElem (by simp)
      intro i hi₁ _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hiLt : i < b - 1 := by
        simp only [List.length_map, List.length_range] at hi₁
        exact hi₁
      have hNotLe : ¬ ((n + 1) + i ≤ n) := by omega
      have hLtNB : (n + 1) + i < n + b := by omega
      simp [branchLayerList, hBeq, hNotLe, hLtNB]
    rw [hMapOne, sum_replicate_nat, Nat.mul_one]
  rw [hFirst, hSecond]

/-- Strong-scaling benchmark witness `Parallel Branches (150, 100)` (`main.tex:853, 861`):
`15,299` vertices, width `150` across all `101` branch layers, and `3` underloaded threads per
branch layer on AiMOS's `9` worker threads (`150 % 9 = 6`). -/
theorem branchDANT_150_100_profile :
    (branchDANT 150 100).nodeList.length = 15299 ∧
      (∀ k ≤ 100,
        ((branchDANT 150 100).layerNodesList (branchDANT_isAcyclic 150 100) k).length = 150) ∧
      underloadedThreadCount 150 9 = 3 := by
  refine ⟨?_, ?_, rfl⟩
  · rw [branchDANT_nodeList_length (by decide)]
  · intro k hk
    exact branchDANT_branch_layer_width (by decide) hk

/-! ### 3. Tree `(h)` Balanced Binary Conjunction Topology (`main.tex:826-829`) -/

/-- Balanced binary conjunction formula at level `k` and index `i` (`main.tex:826-828`). -/
def treeFormula : ℕ → ℕ → Formula (ℕ × ℕ)
  | 0, i => .atom (0, i)
  | k + 1, i => .conj (treeFormula k (2 * i)) (treeFormula k (2 * i + 1))

/-- Assumption set accumulated by subtree `(k, i)` in `Tree (h)`. -/
def treeAssump : ℕ → ℕ → Finset (Formula (ℕ × ℕ))
  | 0, i => {.atom (0, i)}
  | k + 1, i => treeAssump k (2 * i) ∪ treeAssump k (2 * i + 1)

/-- Nodes on level `k` of `Tree (h)` (`2 ^ (h - k)` vertices `(k, 0), ..., (k, 2^(h-k) - 1)`). -/
def treeLayerList (h k : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ (h - k))).map (fun i => (k, i))

private theorem mem_treeNodeList_iff (h : ℕ) (u : ℕ × ℕ) :
    u ∈ (List.range (h + 1)).flatMap (treeLayerList h) ↔ u.1 ≤ h ∧ u.2 < 2 ^ (h - u.1) := by
  simp only [List.mem_flatMap, List.mem_range, treeLayerList, List.mem_map]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩
    exact ⟨Nat.lt_succ_iff.mp hk, hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨u.1, Nat.lt_succ_of_le h1, u.2, h2, Prod.ext rfl rfl⟩

/-- **Tree `(h)`** DANT proof graph (`main.tex:826-829`): balanced binary tree starting from `2 ^ h`
Layer-0 assumptions and applying `h` levels of binary conjunction introductions until reaching a
single root conclusion `(h, 0)`. -/
def treeDANT (h : ℕ) : ProofGraph (ℕ × ℕ) (ℕ × ℕ) where
  nodeList := (List.range (h + 1)).flatMap (treeLayerList h)
  nodeList_nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      exact List.nodup_range.map (fun _ _ hEq => (Prod.mk.inj hEq).2)
    · apply List.nodup_range.pairwise_of_forall_ne
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro u hu₁ hu₂
      rcases List.mem_map.mp hu₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hu₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  formula := fun u => treeFormula u.1 u.2
  just := fun u => if u.1 == 0 then .assume else .conjIntro
  parents := fun u =>
    if 0 < u.1 ∧ u.1 ≤ h ∧ u.2 < 2 ^ (h - u.1) then
      [(u.1 - 1, 2 * u.2), (u.1 - 1, 2 * u.2 + 1)]
    else
      []
  parents_mem := by
    intro u _ m hm
    rw [mem_treeNodeList_iff]
    split_ifs at hm with huCond
    · rcases huCond with ⟨huPos, huLe, huLt⟩
      have hSub : h - (u.1 - 1) = (h - u.1) + 1 := by omega
      have hPow : 2 ^ (h - (u.1 - 1)) = 2 ^ (h - u.1) * 2 := by
        rw [hSub, Nat.pow_succ]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · dsimp only
        exact ⟨by omega, by omega⟩
      · dsimp only
        exact ⟨by omega, by omega⟩
    · cases hm
  parents_outside := by
    intro u huOut
    rw [mem_treeNodeList_iff] at huOut
    have hNot : ¬ (0 < u.1 ∧ u.1 ≤ h ∧ u.2 < 2 ^ (h - u.1)) :=
      fun hc => huOut ⟨hc.2.1, hc.2.2⟩
    simp [hNot]

/-- Characterization of vertex membership in `treeDANT h`. -/
theorem mem_treeDANT_nodeList (h : ℕ) (u : ℕ × ℕ) :
    u ∈ (treeDANT h).nodeList ↔ u.1 ≤ h ∧ u.2 < 2 ^ (h - u.1) :=
  mem_treeNodeList_iff h u

/-- `Tree (h)` is acyclic for every height `h`. -/
theorem treeDANT_isAcyclic (h : ℕ) : (treeDANT h).IsAcyclic := by
  have hSub : Subrelation (treeDANT h).EdgeRel (InvImage (· < ·) Prod.fst) := by
    intro m u hmu
    rw [ProofGraph.EdgeRel_def] at hmu
    unfold treeDANT at hmu
    dsimp only at hmu
    split_ifs at hmu with huCond
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmu
      rcases hmu with rfl | rfl
      · change u.1 - 1 < u.1
        omega
      · change u.1 - 1 < u.1
        omega
    · cases hmu
  exact Subrelation.wf hSub (InvImage.wf Prod.fst wellFounded_lt)

/-- `Tree (h)` is a valid natural deduction proof graph for every height `h`. -/
theorem treeDANT_isValid (h : ℕ) : (treeDANT h).IsValidProofGraph := by
  refine ⟨fun u => treeAssump u.1 u.2, ?_⟩
  intro u hu
  rcases (mem_treeDANT_nodeList h u).mp hu with ⟨huLe, huLt⟩
  rcases u with ⟨k, i⟩
  dsimp only at huLe huLt
  cases k with
  | zero =>
      simp [treeDANT, treeFormula, treeAssump]
  | succ k' =>
      have hCond : 0 < k' + 1 ∧ k' + 1 ≤ h ∧ i < 2 ^ (h - (k' + 1)) :=
        ⟨Nat.succ_pos k', huLe, huLt⟩
      simp [treeDANT, hCond, treeFormula, treeAssump]

/-- All four verification algorithms (`Algorithms 1–4`) accept `Tree (h)`. -/
theorem treeDANT_verified_all (numThreads h : ℕ) :
    verifySingle (treeDANT h) (treeDANT_isAcyclic h) = true ∧
      verifyParallel numThreads (treeDANT h) (treeDANT_isAcyclic h) = true ∧
      verifyLoadBalance numThreads (treeDANT h) (treeDANT_isAcyclic h) = true ∧
      verifySyntaxFirst numThreads (treeDANT h) (treeDANT_isAcyclic h) = true := by
  have hV := treeDANT_isValid h
  exact ⟨(verifySingle_correct _ _).mpr hV,
    (verifyParallel_correct numThreads _ _).mpr hV,
    (verifyLoadBalance_correct numThreads _ _).mpr hV,
    (verifySyntaxFirst_correct numThreads _ _).mpr hV⟩

/-- Equation (1) layer assignment on `Tree (h)`: vertex `(k, i)` lies on layer `k`. -/
theorem treeDANT_layer (h : ℕ) {u : ℕ × ℕ} (hu : u ∈ (treeDANT h).nodeList) :
    (treeDANT h).layer (treeDANT_isAcyclic h) u = u.1 := by
  rcases u with ⟨k, i⟩
  have hMem : k ≤ h ∧ i < 2 ^ (h - k) := (mem_treeDANT_nodeList h (k, i)).mp hu
  induction k generalizing i with
  | zero =>
      exact (treeDANT h).layer_of_assume (treeDANT_isAcyclic h) rfl
  | succ k' ih =>
      rcases hMem with ⟨hkLe, hiLt⟩
      have hCond : 0 < k' + 1 ∧ k' + 1 ≤ h ∧ i < 2 ^ (h - (k' + 1)) :=
        ⟨Nat.succ_pos k', hkLe, hiLt⟩
      have hSub : h - k' = (h - (k' + 1)) + 1 := by omega
      have hPow : 2 ^ (h - k') = 2 ^ (h - (k' + 1)) * 2 := by
        rw [hSub, Nat.pow_succ]
      have hm₀ : (k', 2 * i) ∈ (treeDANT h).nodeList := by
        rw [mem_treeDANT_nodeList]
        dsimp only
        exact ⟨by omega, by omega⟩
      have hm₁ : (k', 2 * i + 1) ∈ (treeDANT h).nodeList := by
        rw [mem_treeDANT_nodeList]
        dsimp only
        exact ⟨by omega, by omega⟩
      rw [(treeDANT h).layer_eq_listMax (treeDANT_isAcyclic h) (k' + 1, i)]
      have hJust : ((treeDANT h).just (k' + 1, i) == .assume) = false := rfl
      have hPar : (treeDANT h).parents (k' + 1, i) = [(k', 2 * i), (k', 2 * i + 1)] := by
        simp [treeDANT, hCond]
      have hLay₀ : (treeDANT h).layer (treeDANT_isAcyclic h) (k', 2 * i) = k' :=
        ih (2 * i) hm₀ ⟨by omega, by omega⟩
      have hLay₁ : (treeDANT h).layer (treeDANT_isAcyclic h) (k', 2 * i + 1) = k' :=
        ih (2 * i + 1) hm₁ ⟨by omega, by omega⟩
      rw [hJust, hPar]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        ProofGraph.listMax_cons, ProofGraph.listMax_nil, hLay₀, hLay₁]
      omega

/-- Exact layer list of `Tree (h)` at level `k ≤ h`. -/
theorem treeDANT_layerNodesList (h : ℕ) {k : ℕ} (hk : k ≤ h) :
    (treeDANT h).layerNodesList (treeDANT_isAcyclic h) k = treeLayerList h k := by
  rw [ProofGraph.layerNodesList_def]
  change ((List.range (h + 1)).flatMap (treeLayerList h)).filter _ = treeLayerList h k
  rw [filter_flatMap]
  rw [flatMap_range_eq_single (h + 1) k (Nat.lt_succ_of_le hk)]
  · rw [List.filter_eq_self]
    intro u hu
    rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    have huMem : (k, i) ∈ (treeDANT h).nodeList := by
      rw [mem_treeDANT_nodeList]
      exact ⟨hk, List.mem_range.mp hi⟩
    rw [beq_iff_eq, treeDANT_layer h huMem]
  · intro j hj hne
    rw [List.filter_eq_nil_iff]
    intro u hu hTrue
    rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    have huMem : (j, i) ∈ (treeDANT h).nodeList := by
      rw [mem_treeDANT_nodeList]
      exact ⟨Nat.lt_succ_iff.mp hj, List.mem_range.mp hi⟩
    rw [beq_iff_eq, treeDANT_layer h huMem] at hTrue
    exact hne hTrue

/-- Level `k ≤ h` of `Tree (h)` has exact width `2 ^ (h - k)` (`2 ^ h` Layer-0 assumptions down to
`1` Layer-`h` conclusion, `main.tex:826-828`). -/
theorem treeDANT_layer_width (h : ℕ) {k : ℕ} (hk : k ≤ h) :
    ((treeDANT h).layerNodesList (treeDANT_isAcyclic h) k).length = 2 ^ (h - k) := by
  rw [treeDANT_layerNodesList h hk]
  simp [treeLayerList]

/-- Layer 0 of `Tree (h)` contains `2 ^ h` assumption nodes (`main.tex:826`). -/
theorem treeDANT_assumption_count (h : ℕ) :
    ((treeDANT h).layerNodesList (treeDANT_isAcyclic h) 0).length = 2 ^ h := by
  simpa using treeDANT_layer_width h (Nat.zero_le h)

private theorem sum_pow_range_succ (h : ℕ) :
    ((List.range (h + 1)).map (fun k => 2 ^ (h - k))).sum + 1 = 2 ^ (h + 1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      have hComp : (fun k => 2 ^ (h + 1 - (k + 1))) = (fun k => 2 ^ (h - k)) := by
        ext k
        congr 1
        omega
      have hPow : 2 ^ (h + 2) = 2 ^ (h + 1) * 2 := Nat.pow_succ (2 : ℕ) (h + 1)
      change 2 ^ (h + 1) + ((List.range (h + 1)).map (fun k => 2 ^ (h + 1 - (k + 1)))).sum + 1 =
        2 ^ (h + 2)
      rw [hComp, add_assoc, ih, hPow]
      omega

/-- Exact binary-tree identity `(treeDANT h).nodeList.length + 1 = 2 ^ (h + 1)`
(`2 ^ (h + 1) - 1` total vertices). -/
theorem treeDANT_nodeList_length_succ (h : ℕ) :
    (treeDANT h).nodeList.length + 1 = 2 ^ (h + 1) := by
  unfold treeDANT
  dsimp only
  rw [List.length_flatMap]
  have hMap : (List.range (h + 1)).map (fun k => (treeLayerList h k).length) =
      (List.range (h + 1)).map (fun k => 2 ^ (h - k)) := by
    apply List.map_congr_left
    intro k _
    simp [treeLayerList]
  rw [hMap]
  exact sum_pow_range_succ h

/-- Exact total vertex count of `Tree (h)`: `2 ^ (h + 1) - 1`. -/
theorem treeDANT_nodeList_length (h : ℕ) :
    (treeDANT h).nodeList.length = 2 ^ (h + 1) - 1 := by
  have hEq := treeDANT_nodeList_length_succ h
  omega

/-- Number of layers in `Tree (h)` equals `h + 1`. -/
theorem treeDANT_numLayers (h : ℕ) :
    (treeDANT h).numLayers (treeDANT_isAcyclic h) = h + 1 := by
  rw [ProofGraph.numLayers_def]
  have hRootMem : (h, 0) ∈ (treeDANT h).nodeList := by
    rw [mem_treeDANT_nodeList]
    simp
  have hNonEmpty : (treeDANT h).nodeList.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hRootMem)
  rw [hNonEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hMaxLe : ProofGraph.listMax
      ((treeDANT h).nodeList.map ((treeDANT h).layer (treeDANT_isAcyclic h))) ≤ h := by
    apply listMax_le_of_forall
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    rw [treeDANT_layer h hu]
    exact ((mem_treeDANT_nodeList h u).mp hu).1
  have hMaxGe : h ≤ ProofGraph.listMax
      ((treeDANT h).nodeList.map ((treeDANT h).layer (treeDANT_isAcyclic h))) := by
    have hLayRoot : (treeDANT h).layer (treeDANT_isAcyclic h) (h, 0) = h :=
      treeDANT_layer h hRootMem
    have hMemMap : (treeDANT h).layer (treeDANT_isAcyclic h) (h, 0) ∈
        (treeDANT h).nodeList.map ((treeDANT h).layer (treeDANT_isAcyclic h)) :=
      List.mem_map_of_mem hRootMem
    have hLe := ProofGraph.le_listMax_of_mem hMemMap
    omega
  omega

/-- Exponential PRAM critical-path speedup on `Tree (h)` (`main.tex:829, 861, 867`): for `2 ≤ h`,
`parallelSpanAlg2` (`2 * (h + 1)`) is strictly smaller than `serialWork`
(`2 * (2 ^ (h + 1) - 1)`), and `parallelSpanAlg4` (`h + 2`) is strictly smaller still. -/
theorem treeDANT_exponential_span_speedup {h : ℕ} (hh : 2 ≤ h) :
    parallelSpanAlg4 (treeDANT h) (treeDANT_isAcyclic h) <
        parallelSpanAlg2 (treeDANT h) (treeDANT_isAcyclic h) ∧
      parallelSpanAlg2 (treeDANT h) (treeDANT_isAcyclic h) < serialWork (treeDANT h) := by
  refine ⟨parallelSpanAlg4_lt_alg2 (treeDANT h) (treeDANT_isAcyclic h) ?_, ?_⟩
  · rw [treeDANT_numLayers h]
    omega
  · rw [parallelSpanAlg2_def, serialWork_def, treeDANT_numLayers h, treeDANT_nodeList_length h]
    have hGrow : ∀ m, 2 ≤ m → m + 3 ≤ 2 ^ (m + 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
          rcases Nat.eq_or_lt_of_le hm with hEq | hLt
          · have hk1 : k = 1 := by omega
            subst hk1
            decide
          · have hk2 : 2 ≤ k := by omega
            have hPrev := ih hk2
            have hPow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ (2 : ℕ) (k + 1)
            omega
    have hBound := hGrow h hh
    omega

/-- Strong-scaling benchmark witness `Tree (16)` (`main.tex:854-855`): `2 ^ 16 = 65,536` Layer-0
assumptions, `2 ^ 17 - 1 = 131,071` total vertices, and `17` layers. -/
theorem treeDANT_16_profile :
    ((treeDANT 16).layerNodesList (treeDANT_isAcyclic 16) 0).length = 2 ^ 16 ∧
      (treeDANT 16).nodeList.length = 131071 ∧
      (treeDANT 16).numLayers (treeDANT_isAcyclic 16) = 17 := by
  refine ⟨treeDANT_assumption_count 16, ?_, treeDANT_numLayers 16⟩
  rw [treeDANT_nodeList_length 16]
  decide

end

end Papers.arxiv_2311_10440
