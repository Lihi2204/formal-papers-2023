module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.KaramataAppendix
public import Papers.arxiv_2307_03732.Model

/-!
# Vertex Counts, Arrival Stopping Times, Vertex Degrees, and Pair Edge Multiplicities

Formalizes `vertexCount`, `arrivalTimeNat`, `vertexDegree`, `pairEdgeCount`, their adaptedness to
`paFiltration`, monotonicity and degree-sum identities, and the decomposition of `simpleEdgeCount`
over unordered pairs of arrived vertices from `arXiv:2307.03732v1`.

## Main declarations

- `Papers.«arxiv-2307.03732».vertexCount`, `Papers.«arxiv-2307.03732».arrivalTimeNat`,
  `Papers.«arxiv-2307.03732».vertexDegree`, `Papers.«arxiv-2307.03732».pairEdgeCount`,
  `Papers.«arxiv-2307.03732».ncard_isLink_paGraph_succ`,
  `Papers.«arxiv-2307.03732».simpleEdgeCount_paGraph_eq_sum_pairEdgeCount`.

## Source correspondence

Corresponds to `{intro,triangles,edgesghat}.tex`
(`arXiv:2307.03732v1`): `vertexCount`, `arrivalTimeNat`, `vertexDegree`, `pairEdgeCount`, and
`\label{ineq:boundeg}` simple-edge indicator decomposition.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Sym2 Topology

/-- Any function of `paGraph f s ω` is `paFiltration s`-measurable. -/
theorem measurable_paFiltration_comp_paGraph {β : Type*} [MeasurableSpace β]
    (f : ℝ → ℝ) (s : ℕ) (h : Graph ℕ ℕ → β) :
    Measurable[paFiltration s] (fun ω ↦ h (paGraph f s ω)) :=
  @Measurable.comp PASample (Graph ℕ ℕ) β (paFiltration s) instMeasurableSpaceGraph _
    h (paGraph f s) (fun _ _ ↦ trivial) (measurable_paGraph_paFiltration f s)

/-- Number of vertices $|V(G_t(f)(\omega))|$ in the PA multigraph at step `t`. -/
@[expose] noncomputable def vertexCount (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : ℕ :=
  V(paGraph f t ω).ncard
lemma vertexCount_def (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    vertexCount f t ω = V(paGraph f t ω).ncard := by rfl
@[simp] lemma vertexCount_zero (f : ℝ → ℝ) (ω : PASample) : vertexCount f 0 ω = 1 := by
  simp [vertexCount]
@[simp] lemma vertexCount_one (f : ℝ → ℝ) (ω : PASample) : vertexCount f 1 ω = 1 := by
  simp [vertexCount]

/-- Explicit indicator-sum formula `vertexCount f t ω = 1 + ∑_{s=2}^t 1_{coinU s ω ≤ f s}`. -/
theorem vertexCount_eq_one_add_sum (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    vertexCount f t ω = 1 + ∑ s ∈ Finset.Icc 2 t, if coinU s ω ≤ f (s : ℝ) then 1 else 0 := by
  classical
  let F : Finset ℕ := (Finset.Icc 2 t).filter fun s ↦ coinU s ω ≤ f (s : ℝ)
  have hset : V(paGraph f t ω) = insert 1 (F : Set ℕ) := by
    rw [vertexSet_paGraph]; ext x
    simp only [F, mem_union, mem_singleton_iff, mem_ofPred_eq, mem_insert_iff, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc, and_assoc]
  rw [vertexCount_def, hset, ncard_insert_of_notMem (by simp [F]) F.finite_toSet, ncard_coe_finset,
    add_comm 1, Finset.card_filter]

/-- One-step recursion of `vertexCount f (s + 1) ω` for `1 ≤ s`. -/
theorem vertexCount_succ (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    vertexCount f (s + 1) ω =
      vertexCount f s ω + if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) then 1 else 0 := by
  rw [vertexCount_eq_one_add_sum, vertexCount_eq_one_add_sum,
    show Finset.Icc 2 (s + 1) = insert (s + 1) (Finset.Icc 2 s) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp)]
  omega

/-- Lower bound `1 ≤ vertexCount f t ω`. -/
theorem one_le_vertexCount (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : 1 ≤ vertexCount f t ω := by
  rw [vertexCount_eq_one_add_sum]; omega
/-- Upper bound `vertexCount f t ω ≤ max 1 t`. -/
theorem vertexCount_le_max (f : ℝ → ℝ) (t : ℕ) (ω : PASample) : vertexCount f t ω ≤ max 1 t :=
  (ncard_le_ncard (vertexSet_paGraph_subset_Icc f t ω) (Finset.finite_toSet _)).trans_eq <| by
    rw [ncard_coe_finset, Nat.card_Icc]; omega
/-- Step monotonicity of `vertexCount f`. -/
theorem vertexCount_mono (f : ℝ → ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (ω : PASample) :
    vertexCount f s₁ ω ≤ vertexCount f s₂ ω :=
  ncard_le_ncard (paGraph_mono f hs ω).vertexSet_mono (finite_vertexSet_paGraph f s₂ ω)
/-- `vertexCount f t` is `paFiltration t`-measurable. -/
theorem measurable_vertexCount_paFiltration (f : ℝ → ℝ) (t : ℕ) :
    Measurable[paFiltration t] (vertexCount f t) :=
  measurable_paFiltration_comp_paGraph f t fun G ↦ V(G).ncard

/-- Expected vertex count identity `∫ ω, vertexCount f t ω ∂paMeasure = expectedVertexSum f t` for
`IsEdgeStepFun f` and `1 ≤ t`. -/
theorem integral_vertexCount_eq_expectedVertexSum {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {t : ℕ}
    (ht : 1 ≤ t) : ∫ ω, (vertexCount f t ω : ℝ) ∂paMeasure = expectedVertexSum f (t : ℝ) := by
  let ind (s : ℕ) : PASample → ℝ := {ω | coinU s ω ≤ f (s : ℝ)}.indicator 1
  have hm (s : ℕ) : MeasurableSet {ω : PASample | coinU s ω ≤ f (s : ℝ)} :=
    measurable_coinU s measurableSet_Iic
  have hint (s : ℕ) : Integrable (ind s) paMeasure := (integrable_const (1 : ℝ)).indicator (hm s)
  have heq : (fun ω : PASample ↦ (vertexCount f t ω : ℝ)) =
      fun ω ↦ 1 + ∑ s ∈ Finset.Icc 2 t, ind s ω := funext fun ω ↦ by
    rw [vertexCount_eq_one_add_sum, Nat.cast_add, Nat.cast_one, Nat.cast_sum]; congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : coinU s ω ≤ f (s : ℝ) <;> simp [ind, h]
  rw [heq, integral_add (integrable_const 1) (integrable_finsetSum _ fun s _ ↦ hint s),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun s _ ↦ hint s,
    expectedVertexSum_natCast f ht]
  congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_pos : (0 : ℝ) < s :=
    by exact_mod_cast (Nat.zero_lt_two.trans_le (Finset.mem_Icc.mp hs).1)
  rw [integral_indicator_one (hm s), paMeasure_real_coinU_le (hf (s : ℝ) hs_pos)]

/-- Discrete arrival time $\tau_i = \inf\{t \ge 1 : |V(G_t(f)(\omega))| = i\}$ (`0` if
unreached). -/
@[expose] noncomputable def arrivalTimeNat (f : ℝ → ℝ) (i : ℕ) (ω : PASample) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ vertexCount f t ω = i}
lemma arrivalTimeNat_def (f : ℝ → ℝ) (i : ℕ) (ω : PASample) :
    arrivalTimeNat f i ω = sInf {t : ℕ | 1 ≤ t ∧ vertexCount f t ω = i} := by rfl

private lemma exists_vertexCount_eq (f : ℝ → ℝ) {i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r)
    {ω : PASample} (hle : i ≤ vertexCount f r ω) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ r ∧ vertexCount f t ω = i := by
  revert hle; refine Nat.le_induction (fun hle ↦ ?_) (fun k hk ih hle ↦ ?_) r hr
  · rw [vertexCount_one] at hle; exact ⟨1, le_rfl, le_rfl, by rw [vertexCount_one]; omega⟩
  · by_cases hik : i ≤ vertexCount f k ω
    · obtain ⟨t, ht1, htk, hti⟩ := ih hik; exact ⟨t, ht1, by omega, hti⟩
    · have hsucc := vertexCount_succ f hk ω; split_ifs at hsucc <;>
        exact ⟨k + 1, by omega, le_rfl, by omega⟩

/-- Vertex `1` always arrives at step `1`. -/
@[simp] theorem arrivalTimeNat_one (f : ℝ → ℝ) (ω : PASample) : arrivalTimeNat f 1 ω = 1 :=
  le_antisymm (Nat.sInf_le ⟨le_rfl, vertexCount_one f ω⟩)
    (Nat.sInf_mem (s := {t | 1 ≤ t ∧ vertexCount f t ω = 1}) ⟨1, le_rfl, vertexCount_one f ω⟩).1

/-- Arrival-time threshold equivalence `(1 ≤ arrivalTimeNat f i ω ≤ r) ↔ i ≤ vertexCount f r ω` for
`1 ≤ i` and `1 ≤ r`. -/
theorem arrivalTimeNat_le_iff (f : ℝ → ℝ) {i r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (ω : PASample) :
    (1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ r) ↔ i ≤ vertexCount f r ω := by
  let S := {t : ℕ | 1 ≤ t ∧ vertexCount f t ω = i}
  refine ⟨fun ⟨h1, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [arrivalTimeNat_def, show {t | 1 ≤ t ∧ vertexCount f t ω = i} = ∅ from hempty,
        Nat.sInf_empty] at h1; omega
    exact (Nat.sInf_mem hne).2 ▸ vertexCount_mono f hle ω
  · obtain ⟨t, ht1, htr, hti⟩ := exists_vertexCount_eq f hi hr hle
    exact ⟨(Nat.sInf_mem (s := S) ⟨t, ht1, hti⟩).1, (Nat.sInf_le (s := S) ⟨ht1, hti⟩).trans htr⟩

/-- Exact characterization of `arrivalTimeNat f i ω = n` at step `n ≥ 2`. -/
theorem arrivalTimeNat_eq_iff_of_two_le (f : ℝ → ℝ) {i n : ℕ} (hn : 2 ≤ n) (ω : PASample) :
    arrivalTimeNat f i ω = n ↔
      2 ≤ i ∧ vertexCount f (n - 1) ω = i - 1 ∧ coinU n ω ≤ f (n : ℝ) := by
  let S := {t : ℕ | 1 ≤ t ∧ vertexCount f t ω = i}
  have hn1 : 1 ≤ n - 1 := by omega
  have hsucc : vertexCount f n ω =
      vertexCount f (n - 1) ω + if coinU n ω ≤ f (n : ℝ) then 1 else 0 := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using vertexCount_succ f hn1 ω
  refine ⟨fun heq ↦ ?_, fun ⟨hi2, hprev, hcoin⟩ ↦ ?_⟩
  · have hne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [arrivalTimeNat_def, show {t | 1 ≤ t ∧ vertexCount f t ω = i} = ∅ from hempty,
        Nat.sInf_empty] at heq; omega
    have hmem : n ∈ S := heq ▸ Nat.sInf_mem hne
    have hmem2 : vertexCount f n ω = i := hmem.2
    have hne_prev : vertexCount f (n - 1) ω ≠ i := fun hc ↦ by
      have := Nat.sInf_le (s := S) ⟨hn1, hc⟩; rw [← arrivalTimeNat_def, heq] at this; omega
    have hi2 : 2 ≤ i := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : i ≤ 1) with rfl | rfl
      · linarith [one_le_vertexCount f n ω]
      · rw [arrivalTimeNat_one] at heq; omega
    split_ifs at hsucc with hc
    · exact ⟨hi2, by omega, hc⟩
    · exact (hne_prev (by omega)).elim
  · have hn_mem : n ∈ S :=
      ⟨by omega, by rw [hsucc, ite_eq_left_iff.mpr fun hc ↦ absurd hcoin hc, hprev]; omega⟩
    refine le_antisymm (Nat.sInf_le hn_mem) ?_
    have hmem2 : vertexCount f (arrivalTimeNat f i ω) ω = i := (Nat.sInf_mem (s := S) ⟨n, hn_mem⟩).2
    by_contra hlt
    have hmono := vertexCount_mono f (by omega : arrivalTimeNat f i ω ≤ n - 1) ω
    omega

/-- Stopping-time measurability: `{ω | arrivalTimeNat f i ω = n}` is `paFiltration n`-measurable
for every `1 ≤ n`. -/
theorem measurableSet_arrivalTimeNat_eq (f : ℝ → ℝ) (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    MeasurableSet[paFiltration n] {ω : PASample | arrivalTimeNat f i ω = n} := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · by_cases hi1 : i = 1
    · subst hi1; simp [arrivalTimeNat_one]
    · rw [show {ω : PASample | arrivalTimeNat f i ω = 1} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro h
        have hne : {t : ℕ | 1 ≤ t ∧ vertexCount f t ω = i}.Nonempty := by
          by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
          rw [arrivalTimeNat_def, hem, Nat.sInf_empty] at h; omega
        have hm2 : vertexCount f (arrivalTimeNat f i ω) ω = i := (Nat.sInf_mem hne).2
        rw [h, vertexCount_one] at hm2; exact hi1 hm2.symm]
      exact @MeasurableSet.empty _ (paFiltration 1)
  · have hn2' : 2 ≤ n := hn2
    by_cases hi2 : 2 ≤ i
    · rw [show {ω : PASample | arrivalTimeNat f i ω = n} =
          (vertexCount f (n - 1) ⁻¹' {i - 1}) ∩ (coinU n ⁻¹' Iic (f (n : ℝ))) by
        ext ω; simp [arrivalTimeNat_eq_iff_of_two_le f hn2' ω, hi2]]
      exact (paFiltration.mono (by omega : n - 1 ≤ n) _
        (measurable_vertexCount_paFiltration f (n - 1) (measurableSet_singleton _))).inter
        ((measurable_paFiltration_of_prefix_eq (measurable_coinU n) fun _ _ h ↦
          congrFun (h n le_rfl) 0) measurableSet_Iic)
    · rw [show {ω : PASample | arrivalTimeNat f i ω = n} = ∅ by
        ext ω; simp [arrivalTimeNat_eq_iff_of_two_le f hn2' ω, hi2]]
      exact @MeasurableSet.empty _ (paFiltration n)

/-- `{ω | 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ n}` is `paFiltration n`-measurable. -/
theorem measurableSet_arrivalTimeNat_le (f : ℝ → ℝ) (i n : ℕ) :
    MeasurableSet[paFiltration n] {ω : PASample | 1 ≤ arrivalTimeNat f i ω ∧
      arrivalTimeNat f i ω ≤ n} := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [show {ω : PASample | 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ 0} = ∅ by
      ext ω; simp; omega]
    exact @MeasurableSet.empty _ (paFiltration 0)
  · rw [show {ω : PASample | 1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ n} =
        ⋃ k ∈ Finset.Icc 1 n, {ω | arrivalTimeNat f i ω = k} by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨k, hk, h⟩ ↦ h ▸ hk⟩]
    exact Finset.measurableSet_biUnion _ fun k hk ↦ paFiltration.mono (Finset.mem_Icc.mp hk).2 _
      (measurableSet_arrivalTimeNat_eq f i (Finset.mem_Icc.mp hk).1)

/-- Every arrived index `1 ≤ i ≤ vertexCount f s ω` (`1 ≤ s`) lands in `V(paGraph f s ω)`. -/
theorem arrivalTimeNat_mem_vertexSet (f : ℝ → ℝ) {s i : ℕ} (hs : 1 ≤ s) (hi : 1 ≤ i)
    {ω : PASample} (hle : i ≤ vertexCount f s ω) : arrivalTimeNat f i ω ∈ V(paGraph f s ω) := by
  obtain ⟨h1, hles⟩ := (arrivalTimeNat_le_iff f hi hs ω).mpr hle
  rcases eq_or_lt_of_le h1 with heq1 | hgt1
  · rw [← heq1, vertexSet_paGraph]; exact Or.inl rfl
  · obtain ⟨_, _, hc⟩ := (arrivalTimeNat_eq_iff_of_two_le f (n := arrivalTimeNat f i ω)
      hgt1 ω).mp rfl
    rw [vertexSet_paGraph]; exact Or.inr ⟨hgt1, hles, hc⟩

/-- Strict monotonicity of `i ↦ arrivalTimeNat f i ω` on `{1, ..., vertexCount f s ω}` (`1 ≤ s`). -/
theorem strictMonoOn_arrivalTimeNat (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    StrictMonoOn (fun i ↦ arrivalTimeNat f i ω) ↑(Finset.Icc 1 (vertexCount f s ω)) := by
  intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  obtain ⟨ti, hti1, _, hti_eq⟩ := exists_vertexCount_eq f hi.1 hs hi.2
  obtain ⟨tj, htj1, _, htj_eq⟩ := exists_vertexCount_eq f hj.1 hs hj.2
  have hvi : vertexCount f (arrivalTimeNat f i ω) ω = i :=
    (Nat.sInf_mem (s := {t | 1 ≤ t ∧ vertexCount f t ω = i}) ⟨ti, hti1, hti_eq⟩).2
  have hvj : vertexCount f (arrivalTimeNat f j ω) ω = j :=
    (Nat.sInf_mem (s := {t | 1 ≤ t ∧ vertexCount f t ω = j}) ⟨tj, htj1, htj_eq⟩).2
  by_contra hnotlt
  have hmono := vertexCount_mono f (not_lt.mp hnotlt) ω
  rw [hvi, hvj] at hmono; omega

/-- `i ↦ arrivalTimeNat f i ω` is a bijection from `{1, ..., vertexCount f s ω}` onto
`V(paGraph f s ω)` for `1 ≤ s`. -/
theorem bijOn_arrivalTimeNat (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (ω : PASample) :
    BijOn (fun i ↦ arrivalTimeNat f i ω) ↑(Finset.Icc 1 (vertexCount f s ω))
      V(paGraph f s ω) := by
  let hV := finite_vertexSet_paGraph f s ω
  have hmaps : MapsTo (fun i ↦ arrivalTimeNat f i ω) ↑(Finset.Icc 1 (vertexCount f s ω))
      ↑hV.toFinset := fun i hi ↦ by
    rw [Finite.coe_toFinset]; rw [Finset.mem_coe, Finset.mem_Icc] at hi
    exact arrivalTimeNat_mem_vertexSet f hs hi.1 hi.2
  have hinj := (strictMonoOn_arrivalTimeNat f hs ω).injOn
  have hcard : hV.toFinset.card ≤ (Finset.Icc 1 (vertexCount f s ω)).card := by
    rw [Nat.card_Icc, ← ncard_eq_toFinset_card _ hV, ← vertexCount_def]; omega
  have hsurj := Finset.surjOn_of_injOn_of_card_le _ hmaps hinj hcard
  rw [Finite.coe_toFinset] at hmaps hsurj
  exact ⟨hmaps, hinj, hsurj⟩

private lemma measurable_paFiltration_at_arrival (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (i : ℕ)
    {F : ℕ → PASample → ℕ} (hF : ∀ r ∈ Finset.Icc 1 s, Measurable[paFiltration s] (F r)) :
    Measurable[paFiltration s] fun ω ↦
      if 1 ≤ i ∧ i ≤ vertexCount f s ω then F (arrivalTimeNat f i ω) ω else 0 := by
  have heq : (fun ω ↦ if 1 ≤ i ∧ i ≤ vertexCount f s ω then F (arrivalTimeNat f i ω) ω else 0) =
      fun ω ↦ if 1 ≤ i ∧ i ≤ vertexCount f s ω then
        ∑ r ∈ Finset.Icc 1 s, if arrivalTimeNat f i ω = r then F r ω else 0 else 0 :=
    funext fun ω ↦ by
      split_ifs with h
      · have hr := Finset.mem_Icc.mpr ((arrivalTimeNat_le_iff f h.1 hs ω).mpr h.2)
        rw [Finset.sum_ite_eq _ (arrivalTimeNat f i ω), ite_eq_left_iff.mpr fun c ↦ absurd hr c]
      · rfl
  have hm_cond : MeasurableSet[paFiltration s] {ω | 1 ≤ i ∧ i ≤ vertexCount f s ω} := by
    by_cases hi : 1 ≤ i
    · convert measurable_vertexCount_paFiltration f s (measurableSet_Ici (a := i)) using 1
      ext ω; simp [hi]
    · convert @MeasurableSet.empty _ (paFiltration s) using 1; ext ω; simp [hi]
  have hm_sum : ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 s →
      Measurable[paFiltration s] fun ω ↦ ∑ r ∈ I,
        if arrivalTimeNat f i ω = r then F r ω else 0 := by
    classical
    intro I; induction I using Finset.induction_on with
    | empty => intro _; simp [measurable_const]
    | insert a J ha ih =>
      intro hIJ; simp_rw [Finset.sum_insert ha]
      have haI := hIJ (Finset.mem_insert_self a J)
      exact (Measurable.ite (paFiltration.mono (Finset.mem_Icc.mp haI).2 _
        (measurableSet_arrivalTimeNat_eq f i (Finset.mem_Icc.mp haI).1))
        (hF a haI) measurable_const).add (ih fun r hr ↦ hIJ (Finset.mem_insert_of_mem hr))
  rw [heq]; exact Measurable.ite hm_cond (hm_sum _ Finset.Subset.rfl) measurable_const

/-- Multigraph degree of the $i$-th arrived vertex at step `s` (`0` if not yet arrived). -/
noncomputable def vertexDegree (f : ℝ → ℝ) (s i : ℕ) (ω : PASample) : ℕ :=
  if 1 ≤ i ∧ i ≤ vertexCount f s ω then (paGraph f s ω).degree (arrivalTimeNat f i ω) else 0
lemma vertexDegree_def (f : ℝ → ℝ) (s i : ℕ) (ω : PASample) : vertexDegree f s i ω =
    if 1 ≤ i ∧ i ≤ vertexCount f s ω then (paGraph f s ω).degree (arrivalTimeNat f i ω) else 0 := by
  rfl

/-- `vertexDegree f s i` is `paFiltration s`-measurable for every `s` and `i`. -/
theorem measurable_vertexDegree_paFiltration (f : ℝ → ℝ) (s i : ℕ) :
    Measurable[paFiltration s] (vertexDegree f s i) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · have hc : vertexDegree f 0 i = fun _ ↦ if i = 1 then 2 else 0 := funext fun ω ↦ by
      rw [vertexDegree_def, vertexCount_zero, paGraph_zero]
      by_cases hi : i = 1
      · subst hi; simp
      · have hnot : ¬ (1 ≤ i ∧ i ≤ 1) := by omega
        simp [hnot, hi]
    rw [hc]; exact measurable_const
  · exact measurable_paFiltration_at_arrival f hs i fun r _ ↦
      measurable_paFiltration_comp_paGraph f s fun G ↦ G.degree r

/-- Upper bound `vertexDegree f s i ω ≤ 2 * max 1 s`. -/
theorem vertexDegree_le_two_mul_max (f : ℝ → ℝ) (s i : ℕ) (ω : PASample) :
    vertexDegree f s i ω ≤ 2 * max 1 s := by
  rw [vertexDegree_def]; split_ifs with h; swap; · omega
  rcases s.eq_zero_or_pos with rfl | hs
  · rw [vertexCount_zero] at h; obtain rfl : i = 1 := (by omega); simp
  · have hmem := Finset.mem_coe.mp (vertexSet_paGraph_subset_Icc f s ω
      (arrivalTimeNat_mem_vertexSet f hs h.1 h.2))
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem).trans_eq
      (sum_degree_Icc_paGraph f s ω)

private lemma degree_paGraph_mono (f : ℝ → ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (v : ℕ) (ω : PASample) :
    (paGraph f s₁ ω).degree v ≤ (paGraph f s₂ ω).degree v := by
  refine Nat.le_induction le_rfl (fun k _ ih ↦ ih.trans ?_) s₂ hs
  rcases k.eq_zero_or_pos with rfl | hk; · simp
  have he : k + 1 ∉ E(paGraph f k ω) := by rw [edgeSet_paGraph, max_eq_right hk]; simp
  rw [paGraph_succ f hk ω]; dsimp only
  split_ifs <;> · rw [degree_addLink (finite_edgeSet_paGraph f k ω) he]; omega

/-- Step monotonicity of `vertexDegree f`. -/
theorem vertexDegree_mono (f : ℝ → ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (i : ℕ) (ω : PASample) :
    vertexDegree f s₁ i ω ≤ vertexDegree f s₂ i ω := by
  rw [vertexDegree_def, vertexDegree_def]
  split_ifs with h₁ h₂
  · exact degree_paGraph_mono f hs _ ω
  · exact (h₂ ⟨h₁.1, h₁.2.trans (vertexCount_mono f hs ω)⟩).elim
  · exact Nat.zero_le _
  · rfl

/-- Initial degree of vertex `1` at step `1` is `2` (its self-loop). -/
@[simp] theorem vertexDegree_one_one (f : ℝ → ℝ) (ω : PASample) : vertexDegree f 1 1 ω = 2 := by
  simp [vertexDegree]

/-- Every vertex arriving at step `n ≥ 2` enters with initial degree `1`. -/
theorem vertexDegree_at_arrival_of_two_le (f : ℝ → ℝ) {i n : ℕ} (hn : 2 ≤ n) {ω : PASample}
    (harr : arrivalTimeNat f i ω = n) : vertexDegree f n i ω = 1 := by
  obtain ⟨hi2, hprev, hcoin⟩ := (arrivalTimeNat_eq_iff_of_two_le f hn ω).mp harr
  set s := n - 1
  have hs : 1 ≤ s := by omega
  have hs_add : s + 1 = n := Nat.sub_add_cancel (by omega)
  have hvn : vertexCount f n ω = i := by
    rw [← hs_add, vertexCount_succ f hs ω, hs_add, hprev,
      ite_eq_left_iff.mpr fun c ↦ absurd hcoin c]; omega
  rw [vertexDegree_def, ite_eq_left_iff.mpr fun c ↦ absurd ⟨by omega, hvn.symm.le⟩ c, harr]
  have hn_notE : n ∉ E(paGraph f s ω) := by
    rw [edgeSet_paGraph, max_eq_right hs, Finset.mem_coe, Finset.mem_Icc]; omega
  have hn_notV : n ∉ V(paGraph f s ω) := fun hm ↦ by
    have := Finset.mem_Icc.mp (Finset.mem_coe.mp (vertexSet_paGraph_subset_Icc f s ω hm))
    rw [max_eq_right hs] at this; omega
  have hDpos : 0 < cumDegree (paGraph f s ω) (s + 1) := by
    have := cumDegree_paGraph f s ω; rw [max_eq_right hs] at this; omega
  let u := sampleByDegree (paGraph f s ω) s (attachW n ω)
  have hu_le : u ≤ s := (sampleByDegree_mem_Icc hDpos _).2
  have hstep : paGraph f n ω = addLink (paGraph f s ω) n u n := by
    conv_lhs => rw [← hs_add]
    rw [paGraph_succ f hs ω, hs_add]; dsimp only
    exact ite_eq_left_iff.mpr fun c ↦ absurd hcoin c
  rw [hstep, degree_addLink (finite_edgeSet_paGraph f s ω) hn_notE u n n,
    (paGraph f s ω).degree_eq_zero_of_notMem hn_notV]
  split_ifs with hnu <;> omega

/-- Initial degree bounds `1 ≤ vertexDegree f n i ω ≤ 2` when `arrivalTimeNat f i ω = n`
(`1 ≤ n`). -/
theorem vertexDegree_at_arrival (f : ℝ → ℝ) {i n : ℕ} (hn : 1 ≤ n) {ω : PASample}
    (harr : arrivalTimeNat f i ω = n) :
    1 ≤ vertexDegree f n i ω ∧ vertexDegree f n i ω ≤ 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hne : {t : ℕ | 1 ≤ t ∧ vertexCount f t ω = i}.Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [arrivalTimeNat_def, hem, Nat.sInf_empty] at harr; omega
    have hm2 : vertexCount f (arrivalTimeNat f i ω) ω = i := (Nat.sInf_mem hne).2
    rw [harr, vertexCount_one] at hm2; subst hm2; simp
  · rw [vertexDegree_at_arrival_of_two_le f hn2 harr]; omega

/-- Degree-sum identity `∑ i ∈ Finset.Icc 1 N, vertexDegree f s i ω = 2 * s` whenever `1 ≤ s` and
`vertexCount f s ω ≤ N`. -/
theorem sum_vertexDegree_eq_two_mul (f : ℝ → ℝ) {s N : ℕ} (hs : 1 ≤ s) {ω : PASample}
    (hN : vertexCount f s ω ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, vertexDegree f s i ω = 2 * s := by
  let Vfin := finite_vertexSet_paGraph f s ω
  have hb := bijOn_arrivalTimeNat f hs ω
  have htrunc : ∑ i ∈ Finset.Icc 1 N, vertexDegree f s i ω =
      ∑ i ∈ Finset.Icc 1 (vertexCount f s ω),
        (paGraph f s ω).degree (arrivalTimeNat f i ω) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun i hi hni ↦ by
      rw [Finset.mem_Icc] at hi hni; rw [vertexDegree_def]
      split_ifs with h; exacts [(hni ⟨hi.1, h.2⟩).elim, rfl]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [vertexDegree_def, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hi) h]
  have hbij : ∑ i ∈ Finset.Icc 1 (vertexCount f s ω),
      (paGraph f s ω).degree (arrivalTimeNat f i ω) =
      ∑ v ∈ Vfin.toFinset, (paGraph f s ω).degree v :=
    Finset.sum_nbij (fun i ↦ arrivalTimeNat f i ω)
      (fun i hi ↦ Vfin.mem_toFinset.mpr (hb.mapsTo hi)) hb.injOn
      (by simpa only [Vfin.coe_toFinset] using hb.surjOn) fun _ _ ↦ rfl
  have hVsub : Vfin.toFinset ⊆ Finset.Icc 1 (max 1 s) := fun v hv ↦
    Finset.mem_coe.mp (vertexSet_paGraph_subset_Icc f s ω (Vfin.mem_toFinset.mp hv))
  rw [htrunc, hbij, Finset.sum_subset hVsub fun v _ hnv ↦
    (paGraph f s ω).degree_eq_zero_of_notMem fun hv ↦ hnv (Vfin.mem_toFinset.mpr hv),
    sum_degree_Icc_paGraph, max_eq_right hs]

/-- Multiplicity of edges linking `u` and `v` after `addLink G e a b` for `e ∉ E(G)`. -/
theorem ncard_isLink_addLink {α β : Type*} [DecidableEq α] {G : Graph α β} (hE : E(G).Finite)
    {e : β} (he : e ∉ E(G)) (a b u v : α) :
    {e' ∈ E(addLink G e a b) | (addLink G e a b).IsLink e' u v}.ncard =
      {e' ∈ E(G) | G.IsLink e' u v}.ncard + if s(u, v) = s(a, b) then 1 else 0 := by
  have hfin : {e' ∈ E(G) | G.IsLink e' u v}.Finite := hE.subset fun _ ⟨h, _⟩ ↦ h
  have he_not : e ∉ {e' ∈ E(G) | G.IsLink e' u v} := fun h ↦ he h.1
  by_cases hs : s(u, v) = s(a, b)
  · rw [show {e' ∈ E(addLink G e a b) | (addLink G e a b).IsLink e' u v} =
        insert e {e' ∈ E(G) | G.IsLink e' u v} by
      ext e'; simp only [edgeSet_addLink he, isLink_addLink he a b, hs, and_true, mem_ofPred_eq,
        mem_insert_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.imp_right fun hl ↦ ⟨hl.edge_mem, hl⟩,
        fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨Or.inl rfl, Or.inl rfl⟩)
          fun ⟨hm, hl⟩ ↦ ⟨Or.inr hm, Or.inr hl⟩⟩,
      ncard_insert_of_notMem he_not hfin]
    simp [hs]
  · rw [show {e' ∈ E(addLink G e a b) | (addLink G e a b).IsLink e' u v} =
        {e' ∈ E(G) | G.IsLink e' u v} by
      ext e'; simp only [edgeSet_addLink he, isLink_addLink he a b, hs, and_false, false_or,
        mem_ofPred_eq, mem_insert_iff]
      exact ⟨fun ⟨_, hl⟩ ↦ ⟨hl.edge_mem, hl⟩, fun ⟨hm, hl⟩ ↦ ⟨Or.inr hm, hl⟩⟩]
    simp [hs]

/-- One-step link-multiplicity update on `paGraph f (s + 1) ω` for `1 ≤ s`. -/
theorem ncard_isLink_paGraph_succ (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (u v : ℕ)
    (ω : PASample) :
    {e ∈ E(paGraph f (s + 1) ω) | (paGraph f (s + 1) ω).IsLink e u v}.ncard =
      {e ∈ E(paGraph f s ω) | (paGraph f s ω).IsLink e u v}.ncard +
        if coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) then
          if s(u, v) = s(sampleByDegree (paGraph f s ω) s (attachW (s + 1) ω), s + 1) then 1
          else 0
        else
          if s(u, v) = s(sampleByDegree (paGraph f s ω) s (attachW (s + 1) ω),
            sampleByDegree (paGraph f s ω) s (labelV (s + 1) ω)) then 1 else 0 := by
  have he : s + 1 ∉ E(paGraph f s ω) := by rw [edgeSet_paGraph, max_eq_right hs]; simp
  rw [paGraph_succ f hs ω]; dsimp only
  by_cases hc : coinU (s + 1) ω ≤ f (((s + 1 : ℕ) : ℝ)) <;> simp only [hc, ↓reduceIte] <;>
    exact ncard_isLink_addLink (finite_edgeSet_paGraph f s ω) he _ _ u v

/-- Multiplicity of edges between the $i$-th and $j$-th arrived vertices at step `s` (`0` if either
has not yet arrived). -/
noncomputable def pairEdgeCount (f : ℝ → ℝ) (s i j : ℕ) (ω : PASample) : ℕ :=
  if 1 ≤ i ∧ i ≤ vertexCount f s ω ∧ 1 ≤ j ∧ j ≤ vertexCount f s ω then
    {e ∈ E(paGraph f s ω) |
      (paGraph f s ω).IsLink e (arrivalTimeNat f i ω) (arrivalTimeNat f j ω)}.ncard
  else 0
lemma pairEdgeCount_def (f : ℝ → ℝ) (s i j : ℕ) (ω : PASample) : pairEdgeCount f s i j ω =
  if 1 ≤ i ∧ i ≤ vertexCount f s ω ∧ 1 ≤ j ∧ j ≤ vertexCount f s ω then
    {e ∈ E(paGraph f s ω) |
      (paGraph f s ω).IsLink e (arrivalTimeNat f i ω) (arrivalTimeNat f j ω)}.ncard
  else 0 := by rfl

/-- `pairEdgeCount f s i j` is `paFiltration s`-measurable. -/
theorem measurable_pairEdgeCount_paFiltration (f : ℝ → ℝ) (s i j : ℕ) :
    Measurable[paFiltration s] (pairEdgeCount f s i j) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · have hc : pairEdgeCount f 0 i j = fun _ ↦
        if i = 1 ∧ j = 1 then {e ∈ E(initialPAGraph) | initialPAGraph.IsLink e 1 1}.ncard else 0 :=
      funext fun ω ↦ by
        rw [pairEdgeCount_def, vertexCount_zero, paGraph_zero]
        by_cases hij : i = 1 ∧ j = 1
        · rcases hij with ⟨rfl, rfl⟩; simp
        · have hnot : ¬ (1 ≤ i ∧ i ≤ 1 ∧ 1 ≤ j ∧ j ≤ 1) := by omega
          simp [hnot, hij]
    rw [hc]; exact measurable_const
  · have heq : pairEdgeCount f s i j = fun ω ↦
        if 1 ≤ i ∧ i ≤ vertexCount f s ω then
          if 1 ≤ j ∧ j ≤ vertexCount f s ω then
            {e ∈ E(paGraph f s ω) |
              (paGraph f s ω).IsLink e (arrivalTimeNat f i ω) (arrivalTimeNat f j ω)}.ncard
          else 0
        else 0 := funext fun ω ↦ by
      rw [pairEdgeCount_def]; by_cases hi : 1 ≤ i ∧ i ≤ vertexCount f s ω <;>
        by_cases hj : 1 ≤ j ∧ j ≤ vertexCount f s ω <;> simp [hi, hj]
    rw [heq]
    exact measurable_paFiltration_at_arrival f hs i fun r₁ _ ↦
      measurable_paFiltration_at_arrival f hs j fun r₂ _ ↦
        measurable_paFiltration_comp_paGraph f s fun G ↦ {e ∈ E(G) | G.IsLink e r₁ r₂}.ncard

/-- Upper bound `pairEdgeCount f s i j ω ≤ max 1 s`. -/
theorem pairEdgeCount_le_max (f : ℝ → ℝ) (s i j : ℕ) (ω : PASample) :
    pairEdgeCount f s i j ω ≤ max 1 s := by
  rw [pairEdgeCount_def]; split_ifs; swap; · omega
  exact (ncard_le_ncard (sep_subset _ _) (finite_edgeSet_paGraph f s ω)).trans_eq <| by
    rw [edgeSet_paGraph, ncard_coe_finset, Nat.card_Icc]; omega

/-- Step monotonicity of `pairEdgeCount f`. -/
theorem pairEdgeCount_mono (f : ℝ → ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (i j : ℕ) (ω : PASample) :
    pairEdgeCount f s₁ i j ω ≤ pairEdgeCount f s₂ i j ω := by
  rw [pairEdgeCount_def, pairEdgeCount_def]
  split_ifs with h₁ h₂
  · exact ncard_le_ncard
      (fun _ ⟨h₁', h₂'⟩ ↦ ⟨(paGraph_mono f hs ω).edgeSet_mono h₁', (paGraph_mono f hs ω).2 h₂'⟩)
      ((finite_edgeSet_paGraph f s₂ ω).subset fun _ ⟨h, _⟩ ↦ h)
  · have hmono := vertexCount_mono f hs ω
    exact (h₂ ⟨h₁.1, h₁.2.1.trans hmono, h₁.2.2.1, h₁.2.2.2.trans hmono⟩).elim
  · exact Nat.zero_le _
  · rfl

/-- One-step increment bound `pairEdgeCount f (s + 1) i j ω - pairEdgeCount f s i j ω ≤ 1` for
`1 ≤ s`. -/
theorem pairEdgeCount_succ_sub_le_one (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (i j : ℕ) (ω : PASample) :
    pairEdgeCount f (s + 1) i j ω - pairEdgeCount f s i j ω ≤ 1 := by
  rw [pairEdgeCount_def, pairEdgeCount_def]
  split_ifs with h₁ h₂
  · rw [ncard_isLink_paGraph_succ f hs]; split_ifs <;> omega
  · rcases h₁ with ⟨hi1, hile, hj1, hjle⟩
    have hs_notV : s + 1 ∉ V(paGraph f s ω) := fun hm ↦ by
      have := Finset.mem_Icc.mp (Finset.mem_coe.mp (vertexSet_paGraph_subset_Icc f s ω hm))
      rw [max_eq_right hs] at this; omega
    have hprev_zero : {e ∈ E(paGraph f s ω) |
        (paGraph f s ω).IsLink e (arrivalTimeNat f i ω) (arrivalTimeNat f j ω)}.ncard = 0 := by
      have hv_succ := vertexCount_succ f hs ω
      have hor : ¬ i ≤ vertexCount f s ω ∨ ¬ j ≤ vertexCount f s ω := by tauto
      have hnew : arrivalTimeNat f i ω = s + 1 ∨ arrivalTimeNat f j ω = s + 1 := by
        rcases hor with hni | hnj
        · left; rw [arrivalTimeNat_eq_iff_of_two_le f (by omega) ω, Nat.add_sub_cancel]
          have := one_le_vertexCount f s ω
          split_ifs at hv_succ with hc <;> [exact ⟨by omega, by omega, hc⟩; omega]
        · right; rw [arrivalTimeNat_eq_iff_of_two_le f (by omega) ω, Nat.add_sub_cancel]
          have := one_le_vertexCount f s ω
          split_ifs at hv_succ with hc <;> [exact ⟨by omega, by omega, hc⟩; omega]
      rw [show {e ∈ E(paGraph f s ω) |
          (paGraph f s ω).IsLink e (arrivalTimeNat f i ω) (arrivalTimeNat f j ω)} = ∅ by
        ext e; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, hl⟩; rcases hnew with hi_eq | hj_eq
        · exact hs_notV (hi_eq ▸ hl.left_mem)
        · exact hs_notV (hj_eq ▸ hl.right_mem), ncard_empty]
    rw [ncard_isLink_paGraph_succ f hs, hprev_zero]; split_ifs <;> omega
  · omega
  · omega

/-- Simple-edge count decomposition over unordered pairs of arrived vertices (`1 ≤ t`). -/
theorem simpleEdgeCount_paGraph_eq_sum_pairEdgeCount (f : ℝ → ℝ) {t : ℕ} (ht : 1 ≤ t)
    (ω : PASample) :
    simpleEdgeCount (paGraph f t ω) =
      ∑ i ∈ Finset.Icc 1 (vertexCount f t ω),
        ∑ j ∈ Finset.Ioc i (vertexCount f t ω),
          if 1 ≤ pairEdgeCount f t i j ω then 1 else 0 := by
  classical
  set G := paGraph f t ω
  set N := vertexCount f t ω
  let τ : ℕ → ℕ := fun i ↦ arrivalTimeNat f i ω
  have hmono := strictMonoOn_arrivalTimeNat f ht ω
  have hbij := bijOn_arrivalTimeNat f ht ω
  have hEfin := finite_edgeSet_paGraph f t ω
  let Q := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
    p.1 < p.2 ∧ 1 ≤ pairEdgeCount f t p.1 p.2 ω
  have hsum : Q.card = ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Ioc i N,
      if 1 ≤ pairEdgeCount f t i j ω then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsub : Finset.Ioc i N ⊆ Finset.Icc 1 N := fun j hj ↦ by
      rw [Finset.mem_Icc] at hi ⊢; rw [Finset.mem_Ioc] at hj; omega
    rw [← Finset.sum_subset hsub fun j hjIcc hnj ↦ by
      rw [Finset.mem_Ioc] at hnj; split_ifs with h
      exacts [(hnj ⟨h.1, (Finset.mem_Icc.mp hjIcc).2⟩).elim, rfl]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_Ioc.mp hj).1]
  rw [simpleEdgeCount_eq_ncard_sym2, ← hsum, ← ncard_coe_finset]
  refine (Set.ncard_congr (fun (p : ℕ × ℕ) _ ↦ s(τ p.1, τ p.2)) ?_ ?_ ?_).symm
  · intro p hp
    obtain ⟨hp_mem, hlt, hpos⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_mem
    have hτlt : τ p.1 < τ p.2 := hmono hi hj hlt
    rw [pairEdgeCount_def, ite_eq_left_iff.mpr fun c ↦ absurd
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
        (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩ c] at hpos
    obtain ⟨e, he⟩ := (ncard_pos (hEfin.subset (sep_subset _ _))).mp hpos
    exact ⟨Sym2.mk_isDiag_iff.not.mpr hτlt.ne, τ p.1, τ p.2, rfl, he.2.adj⟩
  · intro p₁ p₂ hp₁ hp₂ heq
    obtain ⟨hp₁_mem, hlt₁, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨hp₂_mem, hlt₂, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
    obtain ⟨hi₁, hj₁⟩ := Finset.mem_product.mp hp₁_mem
    obtain ⟨hi₂, hj₂⟩ := Finset.mem_product.mp hp₂_mem
    have hτ₁ : τ p₁.1 < τ p₁.2 := hmono hi₁ hj₁ hlt₁
    have hτ₂ : τ p₂.1 < τ p₂.2 := hmono hi₂ hj₂ hlt₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (hmono.injOn hi₁ hi₂ h1) (hmono.injOn hj₁ hj₂ h2)
    · omega
  · rintro e ⟨hnd, u, v, rfl, huv⟩
    have hne : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    obtain ⟨i₀, hi₀, rfl⟩ := hbij.surjOn huv.left_mem
    obtain ⟨j₀, hj₀, rfl⟩ := hbij.surjOn huv.right_mem
    have hij_ne : i₀ ≠ j₀ := fun h ↦ hne (congrArg τ h)
    have hpos_of : ∀ a b : ℕ, a ∈ (Finset.Icc 1 N : Set ℕ) → b ∈ (Finset.Icc 1 N : Set ℕ) →
        G.Adj (τ a) (τ b) → 1 ≤ pairEdgeCount f t a b ω := fun a b ha hb hadj ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      rw [pairEdgeCount_def, ite_eq_left_iff.mpr fun c ↦ absurd ⟨ha.1, ha.2, hb.1, hb.2⟩ c]
      obtain ⟨e', hl⟩ := hadj
      exact (ncard_pos (hEfin.subset (sep_subset _ _))).mpr ⟨e', hl.edge_mem, hl⟩
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact ⟨(i₀, j₀), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hi₀, hj₀⟩, hij, hpos_of i₀ j₀ hi₀ hj₀ huv⟩), rfl⟩
    · exact ⟨(j₀, i₀), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hj₀, hi₀⟩, hji, hpos_of j₀ i₀ hj₀ hi₀ huv.symm⟩), Sym2.eq_swap⟩

end Papers.arxiv_2307_03732
