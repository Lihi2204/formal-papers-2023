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

public import Papers.arxiv_2311_10440.Verification

/-!
# Multi-Threaded Proof-Graph Verification Algorithms (Algorithms 2, 3, and 4)

Formalizes Section 2.3 and Sections 3.2–3.4 of Oswald and Rozek (`arXiv:2311.10440`,
`main.tex:290-305, 486-773`):
- SPMD multiprocessing primitives (`threadItems`, `parallelAndReduce`, `parallelSumReduce`,
  `main.tex:290-305`).
- Algorithm 2 (`verifyParallel`, non-optimized multi-threaded verifier with shared `aIds` vector,
  thread-disjoint write safety, and `AND`-reduction, `main.tex:486-601`).
- Static load-imbalance arithmetic (`threadNodeCount`, `underloaded_threads_exact`,
  `main.tex:610-615`) and Algorithm 3 (`verifyLoadBalance`, multi-threaded static load-balanced
  verifier, `main.tex:603-705`).
- Algorithm 4 (`verifySyntaxFirst`, multi-threaded syntax-check-first verifier,
  `main.tex:707-772`), exact 4-way verifier equivalence (`all_four_verifiers_eq`), and PRAM
  work-span bounds (`serialWork`, `parallelSpanAlg2`, `parallelSpanAlg4`).
-/

namespace Papers.arxiv_2311_10440

@[expose] public section

/-- SPMD strided distribution of work items `xs` to thread `tid` among `max 1 numThreads` threads
(`main.tex:294-297, 500-502`). -/
def threadItems {β : Type*} (numThreads tid : ℕ) (xs : List β) : List β :=
  let T := max 1 numThreads
  (xs.zipIdx.filter (fun p => p.2 % T == tid)).map Prod.fst

/-- Parallel `AND`-reduction across `numThreads` threads (`AND_reduce`,
`main.tex:304, 509, 591`). -/
def parallelAndReduce (numThreads : ℕ) (xs : List Bool) : Bool :=
  let T := max 1 numThreads
  (List.range T).all (fun tid => (threadItems numThreads tid xs).all id)

/-- Parallel `SUM`-reduction across `numThreads` threads (`SUM_reduce`, `main.tex:304, 645`). -/
def parallelSumReduce (numThreads : ℕ) (xs : List ℕ) : ℕ :=
  let T := max 1 numThreads
  ((List.range T).map (fun tid => (threadItems numThreads tid xs).sum)).sum

/-- Concrete 2-thread parallel sum witness `(1 + 2) + (3 + 4) = 10` matching `main.tex:304`. -/
theorem parallelSumReduce_example_one_to_four :
    parallelSumReduce 2 [1, 2, 3, 4] = 10 := rfl

/-- Correctness of `parallelAndReduce`: reduces to `true` iff all elements in `xs` are `true`. -/
theorem parallelAndReduce_eq_all (numThreads : ℕ) (xs : List Bool) :
    parallelAndReduce numThreads xs = xs.all id := by
  apply Bool.eq_iff_iff.mpr
  unfold parallelAndReduce threadItems
  set T := max 1 numThreads
  have hT : 0 < T := Nat.le_max_left 1 numThreads
  simp only [List.all_eq_true, List.mem_range, List.mem_map, List.mem_filter, id_eq,
    beq_iff_eq]
  constructor
  · intro h b hb
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    have htid : i % T < T := Nat.mod_lt i hT
    have hMemZip : (xs[i], i) ∈ xs.zipIdx := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hi], ?_⟩
      simp
    exact h (i % T) htid xs[i] ⟨(xs[i], i), ⟨hMemZip, rfl⟩, rfl⟩
  · rintro h tid _ b ⟨⟨x, idx⟩, ⟨hZip, _⟩, rfl⟩
    rw [List.mem_iff_getElem] at hZip
    rcases hZip with ⟨j, hj, hEq⟩
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hEq
    have hjx : xs[j]'(by simpa using hj) = x := hEq.1
    exact hjx ▸ h _ (List.getElem_mem _)

/-- Evaluates a single node against a read-only `assump` snapshot (used to populate `aIds` in
Algorithms 2–4 without mutating `assump` concurrently, `main.tex:497-507, 585-590`). -/
def evalNodeReadOnly {α V : Type*} [DecidableEq α] (p : ProofGraph α V)
    (assump : AssumpMap α V) (n : V) : Option (Finset (Formula α)) :=
  match lookupParents p.formula assump (p.parents n) with
  | none => none
  | some ruleInfo => ProofGraph.evalStep (p.just n) (p.formula n) ruleInfo

theorem evalNodeReadOnly_def {α V : Type*} [DecidableEq α] (p : ProofGraph α V)
    (assump : AssumpMap α V) (n : V) :
    evalNodeReadOnly p assump n =
      match lookupParents p.formula assump (p.parents n) with
      | none => none
      | some ruleInfo => ProofGraph.evalStep (p.just n) (p.formula n) ruleInfo :=
  rfl

/-- Shared-memory per-layer vector `aIds` of length `layerNodes.length`
(`main.tex:497-500, 582`). -/
def computeLayerAIds {α V : Type*} [DecidableEq α] (p : ProofGraph α V)
    (assump : AssumpMap α V) (layerNodes : List V) : List (Option (Finset (Formula α))) :=
  layerNodes.map (evalNodeReadOnly p assump)

/-- Thread-safety property of `aIds` (`main.tex:300, 506-507`): `aIds` has exact length
`layerNodes.length`, and distinct thread-assigned indices `i ≠ j` correspond to distinct proof
nodes `layerNodes[i] ≠ layerNodes[j]` writing to disjoint slots `i ≠ j` of `aIds`. -/
theorem computeLayerAIds_thread_safe {α V : Type*} [DecidableEq α]
    (p : ProofGraph α V) (hAcyc : p.IsAcyclic) (assump : AssumpMap α V) (k : ℕ) :
    let layerNodes := p.layerNodesList hAcyc k
    (computeLayerAIds p assump layerNodes).length = layerNodes.length ∧
      ∀ (i j : ℕ) (hi : i < layerNodes.length) (hj : j < layerNodes.length),
        i ≠ j → layerNodes[i] ≠ layerNodes[j] := by
  intro layerNodes
  refine ⟨List.length_map .., ?_⟩
  intro i j hi hj hij hEq
  have hNodup : layerNodes.Nodup := p.layerNodesList_nodup hAcyc k
  exact hij ((List.Nodup.getElem_inj_iff hNodup).mp hEq)

/-- Post-barrier commit copying `aIds` into global `assumptions` (`main.tex:514, 544-546, 596`). -/
def commitAIds {α V : Type*} [DecidableEq V] (assump : AssumpMap α V) :
    List V → List (Option (Finset (Formula α))) → AssumpMap α V
  | [], _ => assump
  | _, [] => assump
  | n :: ns, a :: as => commitAIds (Function.update assump n a) ns as

private theorem commitAIds_apply_not_mem {α V : Type*} [DecidableEq V] :
    ∀ (ns : List V) (as : List (Option (Finset (Formula α)))) (assump : AssumpMap α V) (u : V),
      u ∉ ns → commitAIds assump ns as u = assump u
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | n :: ns, a :: as, assump, u, hu => by
      have hun : u ≠ n := fun hEq => hu (hEq ▸ List.mem_cons_self ..)
      have huNs : u ∉ ns := fun hMem => hu (List.mem_cons_of_mem _ hMem)
      simp only [commitAIds]
      rw [commitAIds_apply_not_mem ns as _ u huNs]
      exact Function.update_of_ne hun a assump

private theorem commitAIds_map_apply_mem {α V : Type*} [DecidableEq V]
    (f : V → Option (Finset (Formula α))) :
    ∀ (ns : List V) (assump : AssumpMap α V),
      ns.Nodup → ∀ n ∈ ns, commitAIds assump ns (ns.map f) n = f n
  | [], _, _, _, hn => by cases hn
  | m :: ms, assump, hNodup, n, hn => by
      rw [List.nodup_cons] at hNodup
      rcases hNodup with ⟨hmNot, hMsNodup⟩
      simp only [List.map_cons, commitAIds]
      rcases List.mem_cons.mp hn with rfl | hnMs
      · rw [commitAIds_apply_not_mem ms (ms.map f) _ n hmNot]
        simp
      · exact commitAIds_map_apply_mem f ms (Function.update assump m (f m)) hMsNodup n hnMs

/-- One parallel layer execution in Algorithm 2 (`main.tex:580-597`). -/
def verifyParallelLayer {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) :
    Option (AssumpMap α V) → List V → Option (AssumpMap α V)
  | none, _ => none
  | some assump, layerNodes =>
      let aIds := computeLayerAIds p assump layerNodes
      let layerValid := parallelAndReduce numThreads (aIds.map Option.isSome)
      if layerValid then
        some (commitAIds assump layerNodes aIds)
      else
        none

/-- Outer loop over `layerMap` for Algorithm 2 (`main.tex:580-597`). -/
def verifyParallelLayers {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) :
    Option (AssumpMap α V) → List (List V) → Option (AssumpMap α V)
  | state, [] => state
  | state, layerNodes :: rest =>
      verifyParallelLayers numThreads p
        (verifyParallelLayer numThreads p state layerNodes) rest

/-- **Algorithm 2** (`Multi-Threaded Algorithm`, `main.tex:572-601`): verifies all nodes within
each topological layer in parallel using thread-safe `aIds` slots and `AND`-reduction. -/
def verifyParallel {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) : Bool :=
  (verifyParallelLayers numThreads p (some emptyAssumpMap) (p.layerMap hAcyc)).isSome

private theorem verifyParallelLayers_none {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (layers : List (List V)) :
    verifyParallelLayers numThreads p none layers = none := by
  induction layers with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem verifyParallelLayers_append {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (state : Option (AssumpMap α V))
    (l₁ l₂ : List (List V)) :
    verifyParallelLayers numThreads p state (l₁ ++ l₂) =
      verifyParallelLayers numThreads p (verifyParallelLayers numThreads p state l₁) l₂ := by
  induction l₁ generalizing state with
  | nil => rfl
  | cons l _ ih => exact ih (verifyParallelLayer numThreads p state l)

private theorem verifyParallelLayers_prefix_invariant {α V : Type*}
    [DecidableEq α] [DecidableEq V] (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (hAssmArity : ∀ u ∈ p.nodeList, p.just u = .assume → p.parents u = []) :
    ∀ (K : ℕ),
      ((verifyParallelLayers numThreads p (some emptyAssumpMap)
          ((List.range K).map (p.layerNodesList hAcyc))).isSome = true ↔
        ∀ u ∈ p.nodeList, p.layer hAcyc u < K →
          ProofGraph.stepValid (p.just u) (p.formula u)
            ((p.parents u).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true) ∧
      (∀ assump,
        verifyParallelLayers numThreads p (some emptyAssumpMap)
          ((List.range K).map (p.layerNodesList hAcyc)) = some assump →
        ∀ u ∈ p.nodeList, p.layer hAcyc u < K →
          assump u = some (p.canonicalAssumptions hAcyc u))
  | 0 => by
      refine ⟨by simp [verifyParallelLayers], ?_⟩
      intro _ _ _ _ hlt
      omega
  | K + 1 => by
      rcases verifyParallelLayers_prefix_invariant numThreads p hAcyc hAssmArity K with
        ⟨ihiff, ihstate⟩
      rw [List.range_succ, List.map_append, verifyParallelLayers_append]
      cases hPrev : verifyParallelLayers numThreads p (some emptyAssumpMap)
          ((List.range K).map (p.layerNodesList hAcyc)) with
      | none =>
          have hNotPrev : ¬ ∀ u ∈ p.nodeList, p.layer hAcyc u < K →
              ProofGraph.stepValid (p.just u) (p.formula u)
                ((p.parents u).map
                  (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true := by
            intro hAll
            have hSome := ihiff.mpr hAll
            rw [hPrev] at hSome
            cases hSome
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, verifyParallelLayers, verifyParallelLayer,
              Option.isSome_none, Bool.false_eq_true, false_iff]
            intro hAll
            exact hNotPrev (fun u hu hlt => hAll u hu (Nat.lt_succ_of_lt hlt))
          · intro assump hEq
            simp [verifyParallelLayers, verifyParallelLayer] at hEq
      | some assumpK =>
          have hPrevOk : ∀ u ∈ p.nodeList, p.layer hAcyc u < K →
              ProofGraph.stepValid (p.just u) (p.formula u)
                ((p.parents u).map
                  (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true :=
            ihiff.mp (by rw [hPrev]; rfl)
          have hPriorK := ihstate assumpK hPrev
          let layerNodes := p.layerNodesList hAcyc K
          have hEvalNode : ∀ n ∈ layerNodes,
              evalNodeReadOnly p assumpK n =
                ProofGraph.evalStep (p.just n) (p.formula n)
                  ((p.parents n).map (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) := by
            intro n hn
            rcases (p.mem_layerNodesList_iff hAcyc K n).mp hn with ⟨hnNode, hnEq⟩
            have hParents : ∀ m ∈ p.parents n,
                assumpK m = some (p.canonicalAssumptions hAcyc m) := by
              intro m hm
              have hmNode : m ∈ p.nodeList := p.parents_mem n hnNode m hm
              have hlt : p.layer hAcyc m < K := by
                by_cases hA : p.just n = .assume
                · rw [hAssmArity n hnNode hA] at hm
                  cases hm
                · rw [← hnEq]
                  exact p.layer_lt_of_mem_parents hAcyc hA hm
              exact hPriorK m hmNode hlt
            unfold evalNodeReadOnly
            rw [lookupParents_eq_some_of_forall p.formula assumpK
              (p.canonicalAssumptions hAcyc) (p.parents n) hParents]
          have hLayerValidIff :
              parallelAndReduce numThreads
                  ((computeLayerAIds p assumpK layerNodes).map Option.isSome) = true ↔
                ∀ n ∈ layerNodes,
                  ProofGraph.stepValid (p.just n) (p.formula n)
                    ((p.parents n).map
                      (fun m => (p.formula m, p.canonicalAssumptions hAcyc m))) = true := by
            rw [parallelAndReduce_eq_all]
            simp only [computeLayerAIds, List.map_map, List.all_eq_true, List.mem_map, id_eq,
              Function.comp_apply]
            constructor
            · intro h n hn
              have hSome := h _ ⟨n, hn, rfl⟩
              rw [hEvalNode n hn] at hSome
              exact hSome
            · rintro h _ ⟨n, hn, rfl⟩
              rw [hEvalNode n hn]
              exact h n hn
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, verifyParallelLayers, verifyParallelLayer]
            split_ifs with hLV
            · simp only [Option.isSome_some, true_iff]
              have hK := hLayerValidIff.mp hLV
              intro u hu hlt
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hltK | hEqK
              · exact hPrevOk u hu hltK
              · exact hK u ((p.mem_layerNodesList_iff hAcyc K u).mpr ⟨hu, hEqK⟩)
            · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
              intro hAll
              apply hLV
              apply hLayerValidIff.mpr
              intro n hn
              rcases (p.mem_layerNodesList_iff hAcyc K n).mp hn with ⟨hnNode, hnEq⟩
              exact hAll n hnNode (by omega)
          · intro assumpNext hEq u hu hlt
            simp only [List.map_cons, List.map_nil, verifyParallelLayers, verifyParallelLayer]
              at hEq
            split_ifs at hEq with hLV
            simp only [Option.some.injEq] at hEq
            subst hEq
            have hK := hLayerValidIff.mp hLV
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hltK | hEqK
            · have hNotMem : u ∉ layerNodes := by
                intro hMem
                have hEqL := ((p.mem_layerNodesList_iff hAcyc K u).mp hMem).2
                omega
              rw [commitAIds_apply_not_mem layerNodes _ assumpK u hNotMem]
              exact hPriorK u hu hltK
            · have huMem : u ∈ layerNodes :=
                (p.mem_layerNodesList_iff hAcyc K u).mpr ⟨hu, hEqK⟩
              unfold computeLayerAIds
              rw [commitAIds_map_apply_mem (evalNodeReadOnly p assumpK) layerNodes assumpK
                (p.layerNodesList_nodup hAcyc K) u huMem]
              rw [hEvalNode u huMem]
              have hSt := hK u huMem
              rw [ProofGraph.stepValid_def] at hSt
              rcases Option.isSome_iff_exists.mp hSt with ⟨Γu, hEu⟩
              rw [hEu, p.canonicalAssumptions_eq hAcyc u, ProofGraph.nextAssumptions_def, hEu]
              rfl

/-- Correctness of Algorithm 2 (`verifyParallel`), extending **Theorem 1** (`main.tex:430-433,
486-601`) to arbitrary thread counts `numThreads`. -/
theorem verifyParallel_correct {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    verifyParallel numThreads p hAcyc = true ↔ p.IsValidProofGraph := by
  by_cases hAssmArity : ∀ u ∈ p.nodeList, p.just u = .assume → p.parents u = []
  · unfold verifyParallel
    rw [ProofGraph.layerMap_def]
    rw [(verifyParallelLayers_prefix_invariant numThreads p hAcyc hAssmArity
      (p.numLayers hAcyc)).1]
    rw [p.isValidProofGraph_iff_forall_stepValid hAcyc]
    constructor
    · intro h u hu
      exact h u hu (p.layer_lt_numLayers hAcyc hu)
    · intro h u hu _
      exact h u hu
  · have hEx : ∃ u ∈ p.nodeList, p.just u = .assume ∧ p.parents u ≠ [] := by
      by_contra hNo
      apply hAssmArity
      intro u hu hA
      by_contra hNe
      exact hNo ⟨u, hu, hA, hNe⟩
    rcases hEx with ⟨u, hu, hA, hNe⟩
    have huL0 : u ∈ p.layerNodesList hAcyc 0 :=
      (p.mem_layerNodesList_iff hAcyc 0 u).mpr ⟨hu, p.layer_of_assume hAcyc hA⟩
    have hPos : 0 < p.numLayers hAcyc := by
      have hlt := p.layer_lt_numLayers hAcyc hu
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
    have hEvalNone : evalNodeReadOnly p emptyAssumpMap u = none := by
      unfold evalNodeReadOnly
      cases hp : p.parents u with
      | nil => exact False.elim (hNe hp)
      | cons x xs => simp
    have hLVFalse :
        parallelAndReduce numThreads
          ((computeLayerAIds p emptyAssumpMap (p.layerNodesList hAcyc 0)).map Option.isSome) =
          false := by
      rw [parallelAndReduce_eq_all, Bool.eq_false_iff]
      intro hAll
      simp only [computeLayerAIds, List.map_map, List.all_eq_true, List.mem_map, id_eq,
        Function.comp_apply] at hAll
      have hSome := hAll _ ⟨u, huL0, rfl⟩
      rw [hEvalNone] at hSome
      cases hSome
    have hFalse : verifyParallel numThreads p hAcyc = false := by
      unfold verifyParallel
      rw [ProofGraph.layerMap_def, hm, List.range_succ_eq_map, List.map_cons,
        verifyParallelLayers, verifyParallelLayer]
      simp only [hLVFalse, Bool.false_eq_true, ↓reduceIte, verifyParallelLayers_none,
        Option.isSome_none]
    rw [hFalse]
    simp only [Bool.false_eq_true, false_iff]
    intro hValid
    exact hNe (hValid.assume_parents_nil hu hA)

/-- Exact observational equivalence between multi-threaded Algorithm 2 (`verifyParallel`) and
single-threaded Algorithm 1 (`verifySingle`). -/
theorem verifyParallel_eq_verifySingle {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    verifyParallel numThreads p hAcyc = verifySingle p hAcyc :=
  Bool.eq_iff_iff.mpr ((verifyParallel_correct numThreads p hAcyc).trans
    (verifySingle_correct p hAcyc).symm)

/-! ### Section 3.3: Static Load Balancing Arithmetic & Algorithm 3 (`main.tex:603-705`) -/

/-- Number of nodes on a layer of size `nl` statically assigned to thread `tid < T`
(`main.tex:610-615`). -/
def threadNodeCount (nl T tid : ℕ) : ℕ :=
  nl / T + if tid < nl % T then 1 else 0

/-- Number of underloaded threads on a layer of size `nl` across `T` threads (`T - m` when
`m = nl % T ≠ 0`, and `0` when `m = 0`, `main.tex:614-615`). -/
def underloadedThreadCount (nl T : ℕ) : ℕ :=
  let m := nl % T
  if m == 0 then 0 else T - m

/-- Exact static load-imbalance characterization (`main.tex:610-615`): for `0 < T` and
`m = nl % T ≠ 0`, the `m` threads `tid < m` receive `nl / T + 1` nodes while the remaining
`T - m` threads `m ≤ tid < T` receive `nl / T` nodes (one fewer node). -/
theorem underloaded_threads_exact {nl T : ℕ} (hT : 0 < T) (hm : nl % T ≠ 0) :
    underloadedThreadCount nl T = T - nl % T ∧
      0 < underloadedThreadCount nl T ∧
      (∀ tid < nl % T, threadNodeCount nl T tid = nl / T + 1) ∧
      (∀ tid, nl % T ≤ tid → tid < T → threadNodeCount nl T tid + 1 = nl / T + 1) := by
  have hlt : nl % T < T := Nat.mod_lt nl hT
  have hBeq : (nl % T == 0) = false := beq_false_of_ne hm
  refine ⟨by simp [underloadedThreadCount, hBeq], ?_, ?_, ?_⟩
  · simp only [underloadedThreadCount, hBeq, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro tid htid
    simp [threadNodeCount, htid]
  · intro tid hge _
    have hnot : ¬ tid < nl % T := by omega
    simp [threadNodeCount, hnot]

/-- Purely syntactic node check on `p` (`syntaxVerify(extraN, parents(extraN))`,
`main.tex:642, 739`). -/
def checkNodeSyntax {α V : Type*} [DecidableEq α] (p : ProofGraph α V) (n : V) : Bool :=
  ProofGraph.syntaxValid (p.just n) (p.formula n) ((p.parents n).map p.formula)

/-- Layer-by-layer loop for **Algorithm 3** (`Multi-Threaded Load Balance Algorithm`,
`main.tex:617-657`) using a bounds-checked future-node cursor from the tail of
`allNodes = (p.layerMap hAcyc).flatten` so underloaded threads pre-verify distinct future-layer
nodes without out-of-bounds indexing. -/
def verifyLoadBalanceLayers {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (allNodes : List V) :
    Option (AssumpMap α V × ℕ × ℕ) → List (List V) → Option (AssumpMap α V × ℕ × ℕ)
  | state, [] => state
  | none, _ :: _ => none
  | some (assump, seenNodes, tailBound), layerNodes :: rest =>
      let T := max 1 numThreads
      let nl := layerNodes.length
      let aIds := computeLayerAIds p assump layerNodes
      let underloaded := underloadedThreadCount nl T
      let availFuture := tailBound - (seenNodes + nl)
      let extraCount := min underloaded availFuture
      let extraStart := tailBound - extraCount
      let extraSlice := (allNodes.drop extraStart).take extraCount
      let extraChecks := extraSlice.map (checkNodeSyntax p)
      let perItemSyntaxCounts := List.replicate nl 1 ++ List.replicate extraSlice.length 1
      let layerSyntaxVerified := parallelSumReduce numThreads perItemSyntaxCounts
      let layerValid :=
        parallelAndReduce numThreads (aIds.map Option.isSome ++ extraChecks)
      if layerValid then
        verifyLoadBalanceLayers numThreads p allNodes
          (some (commitAIds assump layerNodes aIds,
            seenNodes + layerSyntaxVerified, extraStart))
          rest
      else
        none

/-- **Algorithm 3** (`Multi-Threaded Load Balance Algorithm`, `main.tex:617-657`). -/
def verifyLoadBalance {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) : Bool :=
  let layers := p.layerMap hAcyc
  let allNodes := layers.flatten
  (verifyLoadBalanceLayers numThreads p allNodes
    (some (emptyAssumpMap, 0, allNodes.length)) layers).isSome

private theorem verifyLoadBalance_sub_sync {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (allNodes : List V)
    (hAllSyntax : ∀ u ∈ allNodes, checkNodeSyntax p u = true) :
    ∀ (layers : List (List V)) (assump : AssumpMap α V) (seen tailB : ℕ),
      (verifyLoadBalanceLayers numThreads p allNodes
          (some (assump, seen, tailB)) layers).isSome =
        (verifyParallelLayers numThreads p (some assump) layers).isSome
  | [], _, _, _ => rfl
  | layerNodes :: rest, assump, seen, tailB => by
      simp only [verifyLoadBalanceLayers, verifyParallelLayers, verifyParallelLayer]
      set aIds := computeLayerAIds p assump layerNodes
      set T := max 1 numThreads
      set nl := layerNodes.length
      set extraCount := min (underloadedThreadCount nl T) (tailB - (seen + nl))
      set extraStart := tailB - extraCount
      set extraSlice := (allNodes.drop extraStart).take extraCount
      have hExtraTrue : ∀ b ∈ extraSlice.map (checkNodeSyntax p), b = true := by
        intro b hb
        rcases List.mem_map.mp hb with ⟨u, huSlice, rfl⟩
        have huDrop : u ∈ allNodes.drop extraStart := List.mem_of_mem_take huSlice
        exact hAllSyntax u (List.mem_of_mem_drop huDrop)
      have hRedEq :
          parallelAndReduce numThreads
              (aIds.map Option.isSome ++ extraSlice.map (checkNodeSyntax p)) =
            parallelAndReduce numThreads (aIds.map Option.isSome) := by
        rw [parallelAndReduce_eq_all, parallelAndReduce_eq_all, List.all_append]
        have hRight : (extraSlice.map (checkNodeSyntax p)).all id = true := by
          rw [List.all_eq_true]
          intro b hb
          exact hExtraTrue b hb
        rw [hRight, Bool.and_true]
      rw [hRedEq]
      split_ifs with hLV
      · exact verifyLoadBalance_sub_sync numThreads p allNodes hAllSyntax rest _ _ _
      · rw [verifyParallelLayers_none]
        rfl

private theorem verifyLoadBalance_imp_parallel {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (allNodes : List V) :
    ∀ (layers : List (List V)) (assump : AssumpMap α V) (seen tailB : ℕ),
      (verifyLoadBalanceLayers numThreads p allNodes
          (some (assump, seen, tailB)) layers).isSome = true →
        (verifyParallelLayers numThreads p (some assump) layers).isSome = true
  | [], _, _, _, _ => rfl
  | layerNodes :: rest, assump, seen, tailB, hOk => by
      simp only [verifyLoadBalanceLayers] at hOk
      split_ifs at hOk with hLV
      · have hAIdsOk :
            parallelAndReduce numThreads
              ((computeLayerAIds p assump layerNodes).map Option.isSome) = true := by
          rw [parallelAndReduce_eq_all, List.all_append, Bool.and_eq_true] at hLV
          rw [parallelAndReduce_eq_all]
          exact hLV.1
        simp only [verifyParallelLayers, verifyParallelLayer, hAIdsOk, ↓reduceIte]
        exact verifyLoadBalance_imp_parallel numThreads p allNodes rest _ _ _ hOk
      · cases hOk

/-- Correctness of Algorithm 3 (`verifyLoadBalance`) with respect to **Theorem 1**
(`main.tex:430-433, 617-657`). -/
theorem verifyLoadBalance_correct {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    verifyLoadBalance numThreads p hAcyc = true ↔ p.IsValidProofGraph := by
  constructor
  · intro hLB
    unfold verifyLoadBalance at hLB
    have hPar := verifyLoadBalance_imp_parallel numThreads p (p.layerMap hAcyc).flatten
      (p.layerMap hAcyc) emptyAssumpMap 0 (p.layerMap hAcyc).flatten.length hLB
    exact (verifyParallel_correct numThreads p hAcyc).mp hPar
  · intro hValid
    have hPar : verifyParallel numThreads p hAcyc = true :=
      (verifyParallel_correct numThreads p hAcyc).mpr hValid
    have hStepAll := (p.isValidProofGraph_iff_forall_stepValid hAcyc).mp hValid
    have hSyntaxAll : ∀ u ∈ (p.layerMap hAcyc).flatten, checkNodeSyntax p u = true := by
      intro u hu
      rcases List.mem_flatten.mp hu with ⟨l, hlMap, huL⟩
      rw [ProofGraph.layerMap_def] at hlMap
      rcases List.mem_map.mp hlMap with ⟨k, _, rfl⟩
      have huNode : u ∈ p.nodeList := ((p.mem_layerNodesList_iff hAcyc k u).mp huL).1
      have hStep := hStepAll u huNode
      have hSyn := ProofGraph.syntaxValid_of_stepValid hStep
      unfold checkNodeSyntax
      rw [List.map_map] at hSyn
      exact hSyn
    unfold verifyLoadBalance
    rw [verifyLoadBalance_sub_sync numThreads p (p.layerMap hAcyc).flatten hSyntaxAll]
    exact hPar

/-- Exact observational equivalence between Algorithm 3 (`verifyLoadBalance`) and Algorithm 1
(`verifySingle`). -/
theorem verifyLoadBalance_eq_verifySingle {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    verifyLoadBalance numThreads p hAcyc = verifySingle p hAcyc :=
  Bool.eq_iff_iff.mpr ((verifyLoadBalance_correct numThreads p hAcyc).trans
    (verifySingle_correct p hAcyc).symm)

/-! ### Section 3.4: Algorithm 4 (Syntax-Check-First) & 4-Way Equivalence (`main.tex:707-772`) -/

/-- Phase 1 of Algorithm 4 (`main.tex:737-745`): parallel syntactic check across all nodes in
`p.nodeList` before any topological layer computation. -/
def verifySyntaxAll {α V : Type*} [DecidableEq α] (numThreads : ℕ) (p : ProofGraph α V) : Bool :=
  parallelAndReduce numThreads (p.nodeList.map (checkNodeSyntax p))

/-- **Algorithm 4** (`Multi-Threaded Syntax Check First Algorithm`, `main.tex:732-772`): first
performs parallel syntactic verification over all nodes, terminating early on any syntax error,
and then runs parallel layer-by-layer assumption verification. -/
def verifySyntaxFirst {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) : Bool :=
  if verifySyntaxAll numThreads p then
    verifyParallel numThreads p hAcyc
  else
    false

/-- Early-exit property of Algorithm 4 (`main.tex:714-715, 743-745`): any syntactic error in
`p.nodeList` causes `verifySyntaxFirst` to fail immediately without layer traversal. -/
theorem verifySyntaxFirst_early_exit {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    {n : V} (hn : n ∈ p.nodeList) (hBad : checkNodeSyntax p n = false) :
    verifySyntaxAll numThreads p = false ∧ verifySyntaxFirst numThreads p hAcyc = false := by
  have hSynFalse : verifySyntaxAll numThreads p = false := by
    unfold verifySyntaxAll
    rw [parallelAndReduce_eq_all, Bool.eq_false_iff]
    intro hAll
    simp only [List.all_eq_true, List.mem_map, id_eq] at hAll
    have hTrue := hAll (checkNodeSyntax p n) ⟨n, hn, rfl⟩
    rw [hBad] at hTrue
    cases hTrue
  exact ⟨hSynFalse, by simp [verifySyntaxFirst, hSynFalse]⟩

/-- Correctness of Algorithm 4 (`verifySyntaxFirst`) with respect to **Theorem 1**
(`main.tex:430-433, 732-772`). -/
theorem verifySyntaxFirst_correct {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    verifySyntaxFirst numThreads p hAcyc = true ↔ p.IsValidProofGraph := by
  unfold verifySyntaxFirst
  split_ifs with hSyn
  · exact verifyParallel_correct numThreads p hAcyc
  · simp only [false_iff]
    intro hValid
    apply hSyn
    unfold verifySyntaxAll
    rw [parallelAndReduce_eq_all, List.all_eq_true]
    intro b hb
    rcases List.mem_map.mp hb with ⟨n, hn, rfl⟩
    have hStep := (p.isValidProofGraph_iff_forall_stepValid hAcyc).mp hValid n hn
    have hSynN := ProofGraph.syntaxValid_of_stepValid hStep
    unfold checkNodeSyntax
    rw [List.map_map] at hSynN
    exact hSynN

/-- Exact observational equivalence between Algorithm 4 (`verifySyntaxFirst`) and Algorithm 1
(`verifySingle`). -/
theorem verifySyntaxFirst_eq_verifySingle {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    verifySyntaxFirst numThreads p hAcyc = verifySingle p hAcyc :=
  Bool.eq_iff_iff.mpr ((verifySyntaxFirst_correct numThreads p hAcyc).trans
    (verifySingle_correct p hAcyc).symm)

/-- Master 4-way equivalence theorem across all four verification algorithms in Section 3
(`Algorithms 1, 2, 3, and 4`, `main.tex:377-772`). -/
theorem all_four_verifiers_eq {α V : Type*} [DecidableEq α] [DecidableEq V]
    (numThreads : ℕ) (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    verifyParallel numThreads p hAcyc = verifySingle p hAcyc ∧
      verifyLoadBalance numThreads p hAcyc = verifySingle p hAcyc ∧
      verifySyntaxFirst numThreads p hAcyc = verifySingle p hAcyc :=
  ⟨verifyParallel_eq_verifySingle numThreads p hAcyc,
   verifyLoadBalance_eq_verifySingle numThreads p hAcyc,
   verifySyntaxFirst_eq_verifySingle numThreads p hAcyc⟩

/-! ### PRAM Work and Parallel Critical-Path Depth Model (`main.tex:612-615, 712-716`) -/

/-- Total serial verification work (`2` units per node: `1` syntactic check + `1` assumption check,
`main.tex:612-613`). -/
def serialWork {α V : Type*} (p : ProofGraph α V) : ℕ :=
  2 * p.nodeList.length

theorem serialWork_def {α V : Type*} (p : ProofGraph α V) :
    serialWork p = 2 * p.nodeList.length :=
  rfl

/-- Idealized PRAM parallel span (critical-path depth with unbounded processors) of Algorithm 2:
`2` units per topological layer (`main.tex:580-597, 612-613`). -/
def parallelSpanAlg2 {α V : Type*} (p : ProofGraph α V) (hAcyc : p.IsAcyclic) : ℕ :=
  2 * p.numLayers hAcyc

theorem parallelSpanAlg2_def {α V : Type*} (p : ProofGraph α V) (hAcyc : p.IsAcyclic) :
    parallelSpanAlg2 p hAcyc = 2 * p.numLayers hAcyc :=
  rfl

/-- Idealized PRAM parallel span of Algorithm 4 (`Syntax-First`): `1` global parallel syntax round
followed by `1` assumption-check round per topological layer (`main.tex:737-768`). -/
def parallelSpanAlg4 {α V : Type*} (p : ProofGraph α V) (hAcyc : p.IsAcyclic) : ℕ :=
  if p.nodeList.isEmpty then 0 else 1 + p.numLayers hAcyc

/-- On any proof graph with at least 2 topological layers, Algorithm 4 has strictly smaller
idealized parallel span than Algorithm 2 (`1 + L < 2 * L`). -/
theorem parallelSpanAlg4_lt_alg2 {α V : Type*} (p : ProofGraph α V) (hAcyc : p.IsAcyclic)
    (hLayers : 2 ≤ p.numLayers hAcyc) :
    parallelSpanAlg4 p hAcyc < parallelSpanAlg2 p hAcyc := by
  unfold parallelSpanAlg4 parallelSpanAlg2
  have hNonEmpty : p.nodeList.isEmpty = false := by
    cases h : p.nodeList.isEmpty
    · rfl
    · rw [ProofGraph.numLayers_def, h] at hLayers
      simp at hLayers
  rw [hNonEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

end

end Papers.arxiv_2311_10440
