module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvador Pineda, Juan Miguel Morales,
   Álvaro Porras, Concepción Domínguez, "Tight Big-Ms for Optimal Transmission Switching",
   arXiv:2306.02784, https://arxiv.org/abs/2306.02784v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02784.BoundTightening
public import Papers.arxiv_2306_02784.CostBounds

/-!
# Cost-Driven Bound Tightening Algorithm and Optimality Preservation

This module formalizes Algorithm 1 (Section III-C) and the sequential Gauss–Seidel dynamic update
variant (Section IV) of Pineda, Morales, Porras, and Domínguez (`arXiv:2306.02784v2`):

1. **Algorithm 1 and its four methodological variants**: initialization `algInit`, single-iteration
   step `algStep` (for `TighteningVariant` modes `spOC`, `spRC`, `btOC`, `btRC`), and
   `K`-iteration schedule `algIter`.
2. **Global DC-OTS optimality equivalence**: for any cost bound `cBar` admitting at least one
   MINLP solution with cost `≤ cBar`, every iteration `K` of every variant (both Jacobi and
   sequential Gauss–Seidel) preserves all cost-sublevel MINLP solutions and yields the exact same
   minimum generation cost (`algIter_optCost_eq`) and optimal solution set (`algIter_optimalSet_eq`)
   as the original DC-OTS problem.
3. **Sequential Gauss–Seidel dynamic updates (Section IV)**: single-edge update operators
   `bmUpdateEdge`, `blUpdateEdge`, line-by-line sweeps `seqBMSweep`, `seqBLSweep`, iterative
   schedule `seqBTRCIter`, and global optimality equivalence (`seqBTRCIter_optCost_eq`,
   `seqBTRCIter_optimalSet_eq`).

## Main declarations

- `algInit`, `algInit_fst`, `algInit_snd`, `algStep`, `algIter`, `algIter_zero`, `algIter_succ`.
- `algIter_preserves_costSublevel`, `algIter_mip_subset_minlp`, `algIter_optCost_eq`,
  `algIter_optimalSet_eq`.
- `bmUpdateEdge`, `blUpdateEdge`, `seqBMSweep`, `seqBLSweep`, `seqBTRCStep`, `seqBTRCIter`.
- `seqBTRCIter_preserves_costSublevel`, `seqBTRCIter_mip_subset_minlp`, `seqBTRCIter_optCost_eq`,
  `seqBTRCIter_optimalSet_eq`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2306.02784v2`):
- `\label{alg:bound_tight}` (Algorithm 1): `algInit`, `algStep`, `algIter`.
- Section III-C (optimality preservation across `SP-OC`, `SP-RC`, `BT-OC`, `BT-RC`):
  `algIter_preserves_costSublevel`, `algIter_mip_subset_minlp`, `algIter_optCost_eq`,
  `algIter_optimalSet_eq`.
- Section IV (sequential dynamic updates): `bmUpdateEdge`, `blUpdateEdge`, `seqBMSweep`,
  `seqBLSweep`, `seqBTRCStep`, `seqBTRCIter`, `seqBTRCIter_optCost_eq`,
  `seqBTRCIter_optimalSet_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02784

open scoped BigOperators

section AlgorithmDefinitions

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Initialization `k = 0` of Algorithm 1: `F⁰ = G.cap` and `M⁰ = 𝒮𝒫(F⁰)`. -/
noncomputable def algInit (G : PowerGrid V E) : DirectionalCap E × DirectionalCap E :=
  (G.cap, spBounds G G.cap)

lemma algInit_fst (G : PowerGrid V E) : (algInit G).1 = G.cap := by
  simp only [algInit]

lemma algInit_snd (G : PowerGrid V E) : (algInit G).2 = spBounds G G.cap := by
  simp only [algInit]

/-- One iteration `k - 1 ↦ k` of Algorithm 1 for each methodological variant in Section III-C:
- `spOC`: keeps `F^k = F^{k-1}` and sets `M^k = 𝒮𝒫(F^{k-1})`.
- `spRC`: updates `F^k = ℬℒ(F^{k-1}, M^{k-1}, C̄)` (step 3ii) and then `M^k = 𝒮𝒫(F^k)` (step 2i).
- `btOC`: updates `M^k = ℬℳ(F^{k-1}, M^{k-1}, C̄)` (step 2ii) and keeps `F^k = F^{k-1}` (step 3i).
- `btRC`: updates `M^k = ℬℳ(F^{k-1}, M^{k-1}, C̄)` (step 2ii) and
  `F^k = ℬℒ(F^{k-1}, M^{k-1}, C̄)` (step 3ii). -/
noncomputable def algStep [DecidableEq V] (G : PowerGrid V E) (cBar : ℝ)
    (v : TighteningVariant) (st : DirectionalCap E × DirectionalCap E) :
    DirectionalCap E × DirectionalCap E :=
  match v with
  | .spOC => (st.1, spBounds G st.1)
  | .spRC =>
      let F' := blUpdate G st.1 st.2 cBar
      (F', spBounds G F')
  | .btOC => (st.1, bmUpdate G st.1 st.2 cBar)
  | .btRC => (blUpdate G st.1 st.2 cBar, bmUpdate G st.1 st.2 cBar)

@[simp]
lemma algStep_spOC [DecidableEq V] (G : PowerGrid V E) (cBar : ℝ)
    (st : DirectionalCap E × DirectionalCap E) :
    algStep G cBar .spOC st = (st.1, spBounds G st.1) := by
  simp only [algStep]

@[simp]
lemma algStep_spRC [DecidableEq V] (G : PowerGrid V E) (cBar : ℝ)
    (st : DirectionalCap E × DirectionalCap E) :
    algStep G cBar .spRC st =
      (blUpdate G st.1 st.2 cBar, spBounds G (blUpdate G st.1 st.2 cBar)) := by
  simp only [algStep]

@[simp]
lemma algStep_btOC [DecidableEq V] (G : PowerGrid V E) (cBar : ℝ)
    (st : DirectionalCap E × DirectionalCap E) :
    algStep G cBar .btOC st = (st.1, bmUpdate G st.1 st.2 cBar) := by
  simp only [algStep]

@[simp]
lemma algStep_btRC [DecidableEq V] (G : PowerGrid V E) (cBar : ℝ)
    (st : DirectionalCap E × DirectionalCap E) :
    algStep G cBar .btRC st = (blUpdate G st.1 st.2 cBar, bmUpdate G st.1 st.2 cBar) := by
  simp only [algStep]

/-- Output `(F^K, M^K)` of Algorithm 1 after `K` iterations from `(F⁰, M⁰) = algInit G`. -/
noncomputable def algIter [DecidableEq V] (G : PowerGrid V E) (cBar : ℝ)
    (v : TighteningVariant) (K : ℕ) : DirectionalCap E × DirectionalCap E :=
  (algStep G cBar v)^[K] (algInit G)

@[simp]
lemma algIter_zero [DecidableEq V] (G : PowerGrid V E) (cBar : ℝ) (v : TighteningVariant) :
    algIter G cBar v 0 = algInit G := by
  simp only [algIter, Function.iterate_zero, id_eq]

lemma algIter_succ [DecidableEq V] (G : PowerGrid V E) (cBar : ℝ) (v : TighteningVariant)
    (k : ℕ) :
    algIter G cBar v (k + 1) = algStep G cBar v (algIter G cBar v k) := by
  simp only [algIter, Function.iterate_succ_apply']

end AlgorithmDefinitions

section OptimalityEquivalence

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Every state `(F^k, M^k)` produced by Algorithm 1 satisfies `F^k ≤ G.cap` and contains
`costSublevelMINLP G cBar` inside its MILP feasible set `mipFeasibleSet G F^k M^k`. -/
theorem algIter_preserves_costSublevel {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ) (v : TighteningVariant) (k : ℕ) :
    (algIter G cBar v k).1 ≤ G.cap ∧
      costSublevelMINLP G cBar ⊆
        mipFeasibleSet G (algIter G cBar v k).1 (algIter G cBar v k).2 := by
  induction k with
  | zero =>
      simp only [algIter_zero, algInit_fst, algInit_snd]
      refine ⟨le_rfl, fun pt hpt ↦ ?_⟩
      rw [mem_costSublevelMINLP_iff] at hpt
      exact (minlpFeasibleSet_eq_mipFeasibleSet (isValidBigM_spBounds hconn G.cap)) ▸ hpt.1
  | succ k ih =>
      rw [algIter_succ]
      rcases ih with ⟨hFk, hinv⟩
      have hcore : ∀ pt ∈ costSublevelMINLP G cBar,
          SatisfiesCoreConstraints G (algIter G cBar v k).1 pt := fun pt hpt ↦
        ((mem_relaxedSet_iff _ _ _ _).mp ((mem_mipFeasibleSet_iff _ _ _ _).mp (hinv hpt)).1).1
      have hrel : costSublevelMINLP G cBar ⊆
          relaxedSet G (algIter G cBar v k).1 (algIter G cBar v k).2 := fun pt hpt ↦
        ((mem_mipFeasibleSet_iff _ _ _ _).mp (hinv hpt)).1
      cases v with
      | spOC =>
          simp only [algStep_spOC]
          exact ⟨hFk, costSublevelMINLP_subset_mip_of_core_valid hcore
            (isValidBigMOn_costSublevel_spBounds hconn hcore)⟩
      | spRC =>
          simp only [algStep_spRC]
          have hF' : blUpdate G (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 cBar ≤
              G.cap :=
            blUpdate_le_of_le hFk G.cap_nonneg _ cBar
          have hcore' : ∀ pt ∈ costSublevelMINLP G cBar,
              SatisfiesCoreConstraints G
                (blUpdate G (algIter G cBar .spRC k).1 (algIter G cBar .spRC k).2 cBar) pt :=
            fun pt hpt ↦ satisfiesCoreConstraints_blUpdate_of_mem hconn hpt (hinv hpt)
          exact ⟨hF', costSublevelMINLP_subset_mip_of_core_valid hcore'
            (isValidBigMOn_costSublevel_spBounds hconn hcore')⟩
      | btOC =>
          simp only [algStep_btOC]
          exact ⟨hFk, costSublevelMINLP_subset_mip_of_core_valid hcore
            (isValidBigMOn_costSublevel_bmUpdate hconn hrel)⟩
      | btRC =>
          simp only [algStep_btRC]
          have hF' : blUpdate G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 cBar ≤
              G.cap :=
            blUpdate_le_of_le hFk G.cap_nonneg _ cBar
          have hcore' : ∀ pt ∈ costSublevelMINLP G cBar,
              SatisfiesCoreConstraints G
                (blUpdate G (algIter G cBar .btRC k).1 (algIter G cBar .btRC k).2 cBar) pt :=
            fun pt hpt ↦ satisfiesCoreConstraints_blUpdate_of_mem hconn hpt (hinv hpt)
          exact ⟨hF', costSublevelMINLP_subset_mip_of_core_valid hcore'
            (isValidBigMOn_costSublevel_bmUpdate hconn hrel)⟩

/-- Every solution of the tightened MILP reformulation at iteration `K` of Algorithm 1 is feasible
for the original nonconvex MINLP DC-OTS problem `minlpFeasibleSet G G.cap`. -/
theorem algIter_mip_subset_minlp {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ) (v : TighteningVariant) (K : ℕ) :
    mipFeasibleSet G (algIter G cBar v K).1 (algIter G cBar v K).2 ⊆
      minlpFeasibleSet G G.cap :=
  mipFeasibleSet_subset_minlpFeasibleSet_of_le (algIter_preserves_costSublevel hconn cBar v K).1 _

/-- Theorem (Section III-C): whenever `cBar` is a valid cost upper bound admitting at least one
MINLP solution with `genCost G pt ≤ cBar`, solving the tightened MILP (3) with `(F^K, M^K)`
from any iteration `K` of any variant of Algorithm 1 yields the exact same optimal generation
cost as the original DC-OTS problem (1). -/
theorem algIter_optCost_eq {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {cBar : ℝ}
    (hne : (costSublevelMINLP G cBar).Nonempty) (v : TighteningVariant) (K : ℕ) :
    sInf (genCost G '' mipFeasibleSet G (algIter G cBar v K).1 (algIter G cBar v K).2) =
      otsOptCost G G.cap := by
  rw [otsOptCost_def]
  have hsub1 := (algIter_preserves_costSublevel hconn cBar v K).2
  have hsub2 := algIter_mip_subset_minlp hconn cBar v K
  have hne_mip : (genCost G ''
      mipFeasibleSet G (algIter G cBar v K).1 (algIter G cBar v K).2).Nonempty :=
    (hne.mono hsub1).image _
  have hne_minlp : (genCost G '' minlpFeasibleSet G G.cap).Nonempty :=
    ((hne.mono hsub1).mono hsub2).image _
  apply le_antisymm
  · rcases hne with ⟨pt₀, hpt₀⟩
    have hpt₀_mem := (mem_costSublevelMINLP_iff G cBar pt₀).mp hpt₀
    refine le_csInf hne_minlp ?_
    rintro _ ⟨pt, hpt, rfl⟩
    by_cases hcost : genCost G pt ≤ cBar
    · exact csInf_le ((bddBelow_genCost_minlp hconn G.cap).mono (Set.image_mono hsub2))
        ⟨pt, hsub1 ((mem_costSublevelMINLP_iff G cBar pt).mpr ⟨hpt, hcost⟩), rfl⟩
    · push Not at hcost
      have hle0 : sInf (genCost G ''
          mipFeasibleSet G (algIter G cBar v K).1 (algIter G cBar v K).2) ≤ genCost G pt₀ :=
        csInf_le ((bddBelow_genCost_minlp hconn G.cap).mono (Set.image_mono hsub2))
          ⟨pt₀, hsub1 hpt₀, rfl⟩
      linarith [hpt₀_mem.2]
  · exact csInf_le_csInf (bddBelow_genCost_minlp hconn G.cap) hne_mip (Set.image_mono hsub2)

/-- Theorem (Section III-C): under `(costSublevelMINLP G cBar).Nonempty`, the set of global
optimal solutions of the tightened MILP at iteration `K` of Algorithm 1 coincides identically
with `otsOptimalSet G G.cap`. -/
theorem algIter_optimalSet_eq {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {cBar : ℝ}
    (hne : (costSublevelMINLP G cBar).Nonempty) (v : TighteningVariant) (K : ℕ) :
    {pt ∈ mipFeasibleSet G (algIter G cBar v K).1 (algIter G cBar v K).2 |
        genCost G pt = otsOptCost G G.cap} =
      otsOptimalSet G G.cap := by
  have hsub1 := (algIter_preserves_costSublevel hconn cBar v K).2
  have hsub2 := algIter_mip_subset_minlp hconn cBar v K
  rcases hne with ⟨pt₀, hpt₀⟩
  have hpt₀_mem := (mem_costSublevelMINLP_iff G cBar pt₀).mp hpt₀
  have hopt_le : otsOptCost G G.cap ≤ cBar :=
    (otsOptCost_le hconn hpt₀_mem.1).trans hpt₀_mem.2
  ext pt
  simp only [Set.mem_ofPred_eq, mem_otsOptimalSet_iff]
  refine ⟨fun ⟨hmip, hcost⟩ ↦ ⟨hsub2 hmip, hcost⟩, fun ⟨hminlp, hcost⟩ ↦ ⟨?_, hcost⟩⟩
  refine hsub1 ((mem_costSublevelMINLP_iff G cBar pt).mpr ⟨hminlp, ?_⟩)
  linarith

end OptimalityEquivalence

section SequentialGaussSeidel

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Single-edge big-M update replacing only edge `e` of `M` with `(ℬℳ(F, M, C̄))_e`
(Section IV sequential dynamic update). -/
noncomputable def bmUpdateEdge (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    (e₀ : E) : DirectionalCap E where
  fwd e := @ite _ (e = e₀) (Classical.propDecidable _) ((bmUpdate G F M cBar).fwd e) (M.fwd e)
  bwd e := @ite _ (e = e₀) (Classical.propDecidable _) ((bmUpdate G F M cBar).bwd e) (M.bwd e)

/-- Single-edge line-capacity update replacing only edge `e` of `F` with `(ℬℒ(F, M, C̄))_e`
(Section IV sequential dynamic update). -/
noncomputable def blUpdateEdge (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    (e₀ : E) : DirectionalCap E where
  fwd e := @ite _ (e = e₀) (Classical.propDecidable _) ((blUpdate G F M cBar).fwd e) (F.fwd e)
  bwd e := @ite _ (e = e₀) (Classical.propDecidable _) ((blUpdate G F M cBar).bwd e) (F.bwd e)

/-- Sequential Gauss–Seidel sweep updating `M` edge-by-edge along `lines`. -/
noncomputable def seqBMSweep (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    (lines : List E) : DirectionalCap E :=
  lines.foldl (fun M_acc e ↦ bmUpdateEdge G F M_acc cBar e) M

/-- Sequential Gauss–Seidel sweep updating `F` edge-by-edge along `lines` (Section IV,
updating the `k`-th line using the reduced capacities of lines `1, ..., k - 1`). -/
noncomputable def seqBLSweep (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    (lines : List E) : DirectionalCap E :=
  lines.foldl (fun F_acc e ↦ blUpdateEdge G F_acc M cBar e) F

/-- One sequential Gauss–Seidel iteration updating capacities along `allLines` and big-Ms
along `swLines` dynamically using the already-updated capacities. -/
noncomputable def seqBTRCStep (G : PowerGrid V E) (cBar : ℝ)
    (allLines swLines : List E) (st : DirectionalCap E × DirectionalCap E) :
    DirectionalCap E × DirectionalCap E :=
  let F' := seqBLSweep G st.1 st.2 cBar allLines
  let M' := seqBMSweep G F' st.2 cBar swLines
  (F', M')

/-- `K` iterations of the sequential Gauss–Seidel bound tightening procedure (Section IV). -/
noncomputable def seqBTRCIter (G : PowerGrid V E) (cBar : ℝ)
    (allLines swLines : List E) (K : ℕ) : DirectionalCap E × DirectionalCap E :=
  (seqBTRCStep G cBar allLines swLines)^[K] (algInit G)

@[simp]
lemma bmUpdateEdge_fwd_self (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) (e₀ : E) :
    (bmUpdateEdge G F M cBar e₀).fwd e₀ = (bmUpdate G F M cBar).fwd e₀ := by
  simp [bmUpdateEdge]

@[simp]
lemma bmUpdateEdge_fwd_of_ne (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    {e e₀ : E} (h : e ≠ e₀) :
    (bmUpdateEdge G F M cBar e₀).fwd e = M.fwd e := by
  simp [bmUpdateEdge, h]

@[simp]
lemma bmUpdateEdge_bwd_self (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) (e₀ : E) :
    (bmUpdateEdge G F M cBar e₀).bwd e₀ = (bmUpdate G F M cBar).bwd e₀ := by
  simp [bmUpdateEdge]

@[simp]
lemma bmUpdateEdge_bwd_of_ne (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    {e e₀ : E} (h : e ≠ e₀) :
    (bmUpdateEdge G F M cBar e₀).bwd e = M.bwd e := by
  simp [bmUpdateEdge, h]

@[simp]
lemma blUpdateEdge_fwd_self (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) (e₀ : E) :
    (blUpdateEdge G F M cBar e₀).fwd e₀ = (blUpdate G F M cBar).fwd e₀ := by
  simp [blUpdateEdge]

@[simp]
lemma blUpdateEdge_fwd_of_ne (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    {e e₀ : E} (h : e ≠ e₀) :
    (blUpdateEdge G F M cBar e₀).fwd e = F.fwd e := by
  simp [blUpdateEdge, h]

@[simp]
lemma blUpdateEdge_bwd_self (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) (e₀ : E) :
    (blUpdateEdge G F M cBar e₀).bwd e₀ = (blUpdate G F M cBar).bwd e₀ := by
  simp [blUpdateEdge]

@[simp]
lemma blUpdateEdge_bwd_of_ne (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    {e e₀ : E} (h : e ≠ e₀) :
    (blUpdateEdge G F M cBar e₀).bwd e = F.bwd e := by
  simp [blUpdateEdge, h]

@[simp]
lemma seqBMSweep_nil (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) :
    seqBMSweep G F M cBar [] = M := by
  simp only [seqBMSweep, List.foldl_nil]

lemma seqBMSweep_cons (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    (e : E) (lines : List E) :
    seqBMSweep G F M cBar (e :: lines) =
      seqBMSweep G F (bmUpdateEdge G F M cBar e) cBar lines := by
  simp only [seqBMSweep, List.foldl_cons]

@[simp]
lemma seqBLSweep_nil (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) :
    seqBLSweep G F M cBar [] = F := by
  simp only [seqBLSweep, List.foldl_nil]

lemma seqBLSweep_cons (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ)
    (e : E) (lines : List E) :
    seqBLSweep G F M cBar (e :: lines) =
      seqBLSweep G (blUpdateEdge G F M cBar e) M cBar lines := by
  simp only [seqBLSweep, List.foldl_cons]

lemma seqBTRCStep_def (G : PowerGrid V E) (cBar : ℝ) (allLines swLines : List E)
    (st : DirectionalCap E × DirectionalCap E) :
    seqBTRCStep G cBar allLines swLines st =
      (seqBLSweep G st.1 st.2 cBar allLines,
        seqBMSweep G (seqBLSweep G st.1 st.2 cBar allLines) st.2 cBar swLines) := by
  simp only [seqBTRCStep]

lemma blUpdateEdge_le_of_le {G : PowerGrid V E} {F F₀ : DirectionalCap E}
    (hF : F ≤ F₀) (hF₀ : 0 ≤ F₀) (M : DirectionalCap E) (cBar : ℝ) (e₀ : E) :
    blUpdateEdge G F M cBar e₀ ≤ F₀ := by
  have hbl := blUpdate_le_of_le (G := G) hF hF₀ M cBar
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · dsimp only [blUpdateEdge]
    by_cases he : e = e₀
    · simp only [he, ↓reduceIte]
      exact hbl.1 e₀
    · simp only [he, ↓reduceIte]
      exact hF.1 e
  · dsimp only [blUpdateEdge]
    by_cases he : e = e₀
    · simp only [he, ↓reduceIte]
      exact hbl.2 e₀
    · simp only [he, ↓reduceIte]
      exact hF.2 e

lemma seqBLSweep_le_of_le {G : PowerGrid V E} {F F₀ : DirectionalCap E}
    (hF : F ≤ F₀) (hF₀ : 0 ≤ F₀) (M : DirectionalCap E) (cBar : ℝ) (lines : List E) :
    seqBLSweep G F M cBar lines ≤ F₀ := by
  induction lines generalizing F with
  | nil => exact hF
  | cons e rest ih =>
      simp only [seqBLSweep, List.foldl_cons]
      exact ih (blUpdateEdge_le_of_le hF hF₀ M cBar e)

lemma blUpdateEdge_preserves_mip {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E} {cBar : ℝ} (e₀ : E)
    (hinv : costSublevelMINLP G cBar ⊆ mipFeasibleSet G F M) :
    costSublevelMINLP G cBar ⊆ mipFeasibleSet G (blUpdateEdge G F M cBar e₀) M := by
  intro pt hpt
  have hmip := hinv hpt
  have hcore_old := ((mem_relaxedSet_iff _ _ _ _).mp ((mem_mipFeasibleSet_iff _ _ _ _).mp hmip).1).1
  have hcore_new := satisfiesCoreConstraints_blUpdate_of_mem hconn hpt hmip
  have hc_old := (satisfiesCoreConstraints_def G F pt).mp hcore_old
  have hc_new := (satisfiesCoreConstraints_def G (blUpdate G F M cBar) pt).mp hcore_new
  refine (mem_mipFeasibleSet_iff _ _ _ _).mpr ⟨(mem_relaxedSet_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (satisfiesCoreConstraints_def _ _ _).mpr
      ⟨hc_old.1, hc_old.2.1, hc_old.2.2.1, fun e he ↦ ?_, fun e he ↦ ?_, hc_old.2.2.2.2.2⟩
    · dsimp only [blUpdateEdge]
      by_cases he₀ : e = e₀
      · subst he₀
        simp only [↓reduceIte]
        exact hc_new.2.2.2.1 e he
      · simp only [he₀, ↓reduceIte]
        exact hc_old.2.2.2.1 e he
    · dsimp only [blUpdateEdge]
      by_cases he₀ : e = e₀
      · subst he₀
        simp only [↓reduceIte]
        exact hc_new.2.2.2.2.1 e he
      · simp only [he₀, ↓reduceIte]
        exact hc_old.2.2.2.2.1 e he
  · exact ((mem_relaxedSet_iff _ _ _ _).mp ((mem_mipFeasibleSet_iff _ _ _ _).mp hmip).1).2.1
  · exact ((mem_relaxedSet_iff _ _ _ _).mp ((mem_mipFeasibleSet_iff _ _ _ _).mp hmip).1).2.2
  · exact ((mem_mipFeasibleSet_iff _ _ _ _).mp hmip).2

lemma seqBLSweep_preserves_mip {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E} {cBar : ℝ}
    (lines : List E) (hinv : costSublevelMINLP G cBar ⊆ mipFeasibleSet G F M) :
    costSublevelMINLP G cBar ⊆ mipFeasibleSet G (seqBLSweep G F M cBar lines) M := by
  induction lines generalizing F with
  | nil => exact hinv
  | cons e rest ih =>
      simp only [seqBLSweep, List.foldl_cons]
      exact ih (blUpdateEdge_preserves_mip hconn e hinv)

lemma bmUpdateEdge_preserves_mip {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E} {cBar : ℝ} (e₀ : E)
    (hinv : costSublevelMINLP G cBar ⊆ mipFeasibleSet G F M) :
    costSublevelMINLP G cBar ⊆ mipFeasibleSet G F (bmUpdateEdge G F M cBar e₀) := by
  have hrel : costSublevelMINLP G cBar ⊆ relaxedSet G F M := fun pt hpt ↦
    ((mem_mipFeasibleSet_iff _ _ _ _).mp (hinv hpt)).1
  have hv_old : IsValidBigMOn G (costSublevelMINLP G cBar) M := by
    rw [isValidBigMOn_def]
    intro pt hpt e he hx0
    have hminlp := ((mem_costSublevelMINLP_iff G cBar pt).mp hpt).1
    have hf0 : pt.f e = 0 := by
      have hflow := ((mem_minlpFeasibleSet_iff G G.cap pt).mp hminlp).2.1 e he
      simp [hflow, hx0]
    have hbm :=
      ((satisfiesBigM_def G M pt).mp ((mem_relaxedSet_iff G F M pt).mp (hrel hpt)).2.1) e he
    rw [hx0, hf0, sub_zero, mul_one] at hbm
    exact ⟨by linarith [hbm.1], by linarith [hbm.2]⟩
  have hv_new := isValidBigMOn_costSublevel_bmUpdate hconn hrel
  rw [isValidBigMOn_def] at hv_old hv_new
  refine costSublevelMINLP_subset_mip_of_core_valid
    (fun pt hpt ↦ ((mem_relaxedSet_iff G F M pt).mp (hrel hpt)).1) ?_
  rw [isValidBigMOn_def]
  intro pt hpt e he hx0
  dsimp only [bmUpdateEdge]
  by_cases he₀ : e = e₀
  · subst he₀
    simp only [↓reduceIte]
    exact hv_new pt hpt e he hx0
  · simp only [he₀, ↓reduceIte]
    exact hv_old pt hpt e he hx0

lemma seqBMSweep_preserves_mip {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E} {cBar : ℝ}
    (lines : List E) (hinv : costSublevelMINLP G cBar ⊆ mipFeasibleSet G F M) :
    costSublevelMINLP G cBar ⊆ mipFeasibleSet G F (seqBMSweep G F M cBar lines) := by
  induction lines generalizing M with
  | nil => exact hinv
  | cons e rest ih =>
      simp only [seqBMSweep, List.foldl_cons]
      exact ih (bmUpdateEdge_preserves_mip hconn e hinv)

/-- Sequential Gauss–Seidel bound tightening (Section IV) preserves `F^K ≤ G.cap` and all
cost-sublevel MINLP solutions at every iteration `K`. -/
theorem seqBTRCIter_preserves_costSublevel {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ)
    (allLines swLines : List E) (K : ℕ) :
    (seqBTRCIter G cBar allLines swLines K).1 ≤ G.cap ∧
      costSublevelMINLP G cBar ⊆
        mipFeasibleSet G (seqBTRCIter G cBar allLines swLines K).1
          (seqBTRCIter G cBar allLines swLines K).2 := by
  induction K with
  | zero =>
      simp only [seqBTRCIter, Function.iterate_zero, id_eq, algInit_fst, algInit_snd]
      refine ⟨le_rfl, fun pt hpt ↦ ?_⟩
      rw [mem_costSublevelMINLP_iff] at hpt
      exact (minlpFeasibleSet_eq_mipFeasibleSet (isValidBigM_spBounds hconn G.cap)) ▸ hpt.1
  | succ k ih =>
      simp only [seqBTRCIter, Function.iterate_succ_apply', seqBTRCStep] at ih ⊢
      exact ⟨seqBLSweep_le_of_le ih.1 G.cap_nonneg _ cBar allLines,
        seqBMSweep_preserves_mip hconn swLines (seqBLSweep_preserves_mip hconn allLines ih.2)⟩

/-- Every solution of the sequential Gauss–Seidel tightened MILP at iteration `K` is feasible
for the original nonconvex MINLP DC-OTS problem `minlpFeasibleSet G G.cap`. -/
theorem seqBTRCIter_mip_subset_minlp {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (cBar : ℝ)
    (allLines swLines : List E) (K : ℕ) :
    mipFeasibleSet G (seqBTRCIter G cBar allLines swLines K).1
        (seqBTRCIter G cBar allLines swLines K).2 ⊆
      minlpFeasibleSet G G.cap :=
  mipFeasibleSet_subset_minlpFeasibleSet_of_le
    (seqBTRCIter_preserves_costSublevel hconn cBar allLines swLines K).1 _

/-- Sequential Gauss–Seidel bound tightening (Section IV) preserves the exact optimal
generation cost of the original DC-OTS problem at every iteration `K`. -/
theorem seqBTRCIter_optCost_eq {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {cBar : ℝ}
    (hne : (costSublevelMINLP G cBar).Nonempty) (allLines swLines : List E) (K : ℕ) :
    sInf (genCost G ''
        mipFeasibleSet G (seqBTRCIter G cBar allLines swLines K).1
          (seqBTRCIter G cBar allLines swLines K).2) =
      otsOptCost G G.cap := by
  rw [otsOptCost_def]
  have hsub1 := (seqBTRCIter_preserves_costSublevel hconn cBar allLines swLines K).2
  have hsub2 := seqBTRCIter_mip_subset_minlp hconn cBar allLines swLines K
  have hne_mip : (genCost G ''
      mipFeasibleSet G (seqBTRCIter G cBar allLines swLines K).1
        (seqBTRCIter G cBar allLines swLines K).2).Nonempty :=
    (hne.mono hsub1).image _
  have hne_minlp : (genCost G '' minlpFeasibleSet G G.cap).Nonempty :=
    ((hne.mono hsub1).mono hsub2).image _
  apply le_antisymm
  · rcases hne with ⟨pt₀, hpt₀⟩
    have hpt₀_mem := (mem_costSublevelMINLP_iff G cBar pt₀).mp hpt₀
    refine le_csInf hne_minlp ?_
    rintro _ ⟨pt, hpt, rfl⟩
    by_cases hcost : genCost G pt ≤ cBar
    · exact csInf_le ((bddBelow_genCost_minlp hconn G.cap).mono (Set.image_mono hsub2))
        ⟨pt, hsub1 ((mem_costSublevelMINLP_iff G cBar pt).mpr ⟨hpt, hcost⟩), rfl⟩
    · push Not at hcost
      have hle0 : sInf (genCost G ''
          mipFeasibleSet G (seqBTRCIter G cBar allLines swLines K).1
            (seqBTRCIter G cBar allLines swLines K).2) ≤ genCost G pt₀ :=
        csInf_le ((bddBelow_genCost_minlp hconn G.cap).mono (Set.image_mono hsub2))
          ⟨pt₀, hsub1 hpt₀, rfl⟩
      linarith [hpt₀_mem.2]
  · exact csInf_le_csInf (bddBelow_genCost_minlp hconn G.cap) hne_mip (Set.image_mono hsub2)

/-- Sequential Gauss–Seidel bound tightening (Section IV) preserves the exact global optimal
solution set `otsOptimalSet G G.cap` at every iteration `K`. -/
theorem seqBTRCIter_optimalSet_eq {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {cBar : ℝ}
    (hne : (costSublevelMINLP G cBar).Nonempty) (allLines swLines : List E) (K : ℕ) :
    {pt ∈ mipFeasibleSet G (seqBTRCIter G cBar allLines swLines K).1
          (seqBTRCIter G cBar allLines swLines K).2 |
        genCost G pt = otsOptCost G G.cap} =
      otsOptimalSet G G.cap := by
  have hsub1 := (seqBTRCIter_preserves_costSublevel hconn cBar allLines swLines K).2
  have hsub2 := seqBTRCIter_mip_subset_minlp hconn cBar allLines swLines K
  rcases hne with ⟨pt₀, hpt₀⟩
  have hpt₀_mem := (mem_costSublevelMINLP_iff G cBar pt₀).mp hpt₀
  have hopt_le : otsOptCost G G.cap ≤ cBar :=
    (otsOptCost_le hconn hpt₀_mem.1).trans hpt₀_mem.2
  ext pt
  simp only [Set.mem_ofPred_eq, mem_otsOptimalSet_iff]
  refine ⟨fun ⟨hmip, hcost⟩ ↦ ⟨hsub2 hmip, hcost⟩, fun ⟨hminlp, hcost⟩ ↦ ⟨?_, hcost⟩⟩
  refine hsub1 ((mem_costSublevelMINLP_iff G cBar pt).mpr ⟨hminlp, ?_⟩)
  linarith

end SequentialGaussSeidel

end Papers.arxiv_2306_02784
