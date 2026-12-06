module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohan Wang, Zhiyong Sun, "Modelling and
   Kron reduction of power flow networks in directed graphs", arXiv:2302.08896 (v1),
   https://arxiv.org/abs/2302.08896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08896.Defs
public import Papers.arxiv_2302_08896.GraphRealization

import Papers.arxiv_2302_08896.LaplacianProperties

/-!
# Concrete Examples, Boundary Witnesses, and Counterexamples

Concrete `FiniteWeightedDigraph` constructions for `arXiv:2302.08896v1` under standard Lean
axioms:

1. `counterexample_lemma44_lemma51_lemma52_thm53`: 4-vertex QSC digraph (`0 → 1`, `0 → 2`,
   `2 ↔ 3`) with boundary `Vb = {0, 1}` and retained set `α = {0, 1}` whose eliminated block on
   `{2, 3}` is singular and whose retained power extractions are not determined by `(θ_α, P_{v,αᶜ})`
   (counterexample to unguarded Lemma 4.4(2), Lemma 5.1, Lemma 5.2, and Theorem 5.3(2)).
2. `counterexample_theorem47`: 4-vertex QSC digraph (`0 → 1, 2`, `1, 2 → 3`) with `α = {1, 2, 3}`,
   where `eliminatedBlock` is invertible yet eliminating the root `0` destroys QSC (counterexample
   to unguarded Theorem 4.7).
3. `symmetric_weightedLaplacian_witness`: unit bidirected `Fin 2` network (`0 ↔ 1`) with a
   symmetric nonzero weighted Laplacian (clarifying Theorem 4.1(1) and Theorem 4.5).
4. Paper worked networks (`weightedLaplacian`, `convLaplacian`, and `schurComplementOf`):
   `fourBusNetwork` (Section 4.1–4.2), `fourCycleNetwork` (Section 4.3), `ieee5Network`
   (Section 5.2, Fig. 12 (IEEE-5)), and `ieee9Network` (Section 5.2, Fig. 13 (IEEE-9)).

## Source correspondence

`templateArxiv.tex` (`arXiv:2302.08896v1`): Sections 4.1–4.3 and 5.2; see
`README.md#formalization-notes` for formalization notes.
-/

public section

namespace Papers.arxiv_2302_08896

open scoped Matrix
open Finset Relation

section Helpers

private def mkWeightedDigraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ i, adj i i = false) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, adj i j = true → 0 < w i j) :
    FiniteWeightedDigraph (Fin n) where
  digraph := ⟨fun u v ↦ adj u v = true⟩
  decAdj := fun u v ↦ inferInstanceAs (Decidable (adj u v = true))
  loopless := fun i hi ↦ by simp [hloop i] at hi
  weight := fun e ↦ w e.1.1 e.1.2
  weight_pos := fun e ↦ hw e.1.1 e.1.2 e.2

private lemma mkWeightedDigraph_weightedLaplacian_apply {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ i, adj i i = false) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, adj i j = true → 0 < w i j)
    (hzero : ∀ i j, adj i j = false → w i j = 0) (i j : Fin n) :
    (mkWeightedDigraph adj hloop w hw).weightedLaplacian i j =
      if i = j then ∑ k : Fin n, w i k else -w i j := by
  have hadj : ∀ a b : Fin n, (mkWeightedDigraph adj hloop w hw).adjMatrix a b = w a b := by
    intro a b
    rw [FiniteWeightedDigraph.adjMatrix_apply]
    change (if h : adj a b = true then w a b else 0) = w a b
    cases h : adj a b <;> simp [hzero, h]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), weightedLaplacian_apply_diag,
      Matrix.outWeight_def]
    exact Finset.sum_congr rfl fun k _ ↦ hadj i k
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), weightedLaplacian_apply_of_ne _ hij, hadj i j]

private def mkUnitDigraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ i, adj i i = false) : FiniteWeightedDigraph (Fin n) :=
  mkWeightedDigraph adj hloop (fun i j ↦ if adj i j then 1 else 0) fun i j h ↦ by simp [h]

private lemma mkUnitDigraph_weightedLaplacian_apply {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ i, adj i i = false) (i j : Fin n) :
    (mkUnitDigraph adj hloop).weightedLaplacian i j =
      if i = j then ∑ k : Fin n, (if adj i k then (1 : ℝ) else 0)
      else -(if adj i j then (1 : ℝ) else 0) :=
  mkWeightedDigraph_weightedLaplacian_apply adj hloop
    (fun a b ↦ if adj a b then 1 else 0) (fun a b h ↦ by simp [h])
    (fun a b h ↦ by simp [h]) i j

private lemma sum_subtype_eq_sum_dite {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (f : {v : Fin n // p v} → ℝ) :
    (∑ x : {v : Fin n // p v}, f x) = ∑ i : Fin n, if hi : p i then f ⟨i, hi⟩ else 0 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h0 :
      (∑ i ∈ Finset.univ.filter (fun x ↦ ¬ p x), if hi : p i then f ⟨i, hi⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [h0, add_zero]
  refine Finset.sum_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
  · exact fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
  · exact fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · exact fun x _ ↦ by simp [x.2]

private lemma isUnit_of_right_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (h : M * N = 1) : IsUnit M :=
  M.isUnit_iff_isUnit_det.mpr <| isUnit_iff_exists_inv.mpr ⟨N.det, by
    rw [← Matrix.det_mul, h, Matrix.det_one]⟩

private lemma eliminatedBlock_mul_eq_one_of_entry {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α : Finset (Fin n)) (M_inv : Matrix {v : Fin n // v ∉ α} {v : Fin n // v ∉ α} ℝ)
    (h : ∀ (p q : Fin n) (_hp : p ∉ α) (hq : q ∉ α),
      (∑ k : Fin n, if hk : k ∉ α then L p k * M_inv ⟨k, hk⟩ ⟨q, hq⟩ else 0) =
        if p = q then 1 else 0) :
    eliminatedBlock L α * M_inv = 1 := by
  ext p q; rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
  rw [Matrix.mul_apply, sum_subtype_eq_sum_dite (· ∉ α)]
  simpa [eliminatedBlock_def, Matrix.submatrix_apply, Matrix.one_apply] using h p q hp hq

private lemma schurComplementOf_apply_of_right_inv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (α : Finset (Fin n)) (M_inv : Matrix {v : Fin n // v ∉ α} {v : Fin n // v ∉ α} ℝ)
    (hinv : eliminatedBlock L α * M_inv = 1) (i j : α) :
    schurComplementOf L α i j =
      L i.1 j.1 - ∑ q : {v : Fin n // v ∉ α},
        (∑ p : {v : Fin n // v ∉ α}, L i.1 p.1 * M_inv p q) * L q.1 j.1 := by
  rw [schurComplementOf_def, Matrix.sub_apply, Matrix.inv_eq_right_inv hinv,
    retainedBlock_def, Matrix.submatrix_apply, Matrix.mul_apply]
  simp only [retainedElimBlock_def, elimRetainedBlock_def, Matrix.submatrix_apply, Matrix.mul_apply]

end Helpers

section Counterexamples

private def qscSinkCycleAdj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 0 && v == 2) || (u == 2 && v == 3) || (u == 3 && v == 2)

/-- Quasi-strongly connected 4-vertex digraph with source `0`, sink `1`, and closed eliminated
cycle `{2, 3}`, all with unit edge weights. -/
@[nolint defsWithUnderscore]
def qscSinkCycleCounterexample : FiniteWeightedDigraph (Fin 4) :=
  mkUnitDigraph qscSinkCycleAdj (by decide)

/-- Adjacency characterization for `qscSinkCycleCounterexample`. -/
@[simp]
theorem qscSinkCycleCounterexample_adj (u v : Fin 4) :
    qscSinkCycleCounterexample.digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  change qscSinkCycleAdj u v = true ↔ _
  simp [qscSinkCycleAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- Joint counterexample to unguarded `Lemma 4.4(2)`, `Lemma 5.1`, `Lemma 5.2`, and
`Theorem 5.3(2)` (`templateArxiv.tex:490-497,879-881,910-912,954-969`):
quasi-strong connectivity together with retaining all sink and source boundary vertices does not
guarantee invertibility of `eliminatedBlock` when the eliminated subgraph contains a closed
directed cycle, nor does `(θ_α, P_{v,αᶜ})` determine `P_{v,α}`. -/
theorem counterexample_lemma44_lemma51_lemma52_thm53 :
    qscSinkCycleCounterexample.digraph.IsQuasiStronglyConnected ∧
    sinkSet qscSinkCycleCounterexample.digraph = ({1} : Set (Fin 4)) ∧
    sourceSet qscSinkCycleCounterexample.digraph = ({0} : Set (Fin 4)) ∧
    IsValidRetainedSet ({0, 1} : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) ∧
    (∀ v : Fin 4,
      v ∈ sinkSet qscSinkCycleCounterexample.digraph ∨
        v ∈ sourceSet qscSinkCycleCounterexample.digraph ↔
      v ∈ ({0, 1} : Finset (Fin 4))) ∧
    (eliminatedBlock qscSinkCycleCounterexample.weightedLaplacian
      ({0, 1} : Finset (Fin 4))).det = 0 ∧
    ¬ IsUnit (eliminatedBlock qscSinkCycleCounterexample.weightedLaplacian
      ({0, 1} : Finset (Fin 4))) ∧
    (∃ θ₁ θ₂ : Fin 4 → ℝ,
      (∀ i ∈ ({0, 1} : Finset (Fin 4)), θ₁ i = θ₂ i) ∧
      (∀ j ∉ ({0, 1} : Finset (Fin 4)),
        (qscSinkCycleCounterexample.weightedLaplacian *ᵥ θ₁) j =
          (qscSinkCycleCounterexample.weightedLaplacian *ᵥ θ₂) j) ∧
      ∃ i ∈ ({0, 1} : Finset (Fin 4)),
        (qscSinkCycleCounterexample.weightedLaplacian *ᵥ θ₁) i ≠
          (qscSinkCycleCounterexample.weightedLaplacian *ᵥ θ₂) i) := by
  have hqsc : qscSinkCycleCounterexample.digraph.IsQuasiStronglyConnected := by
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (by simp)
    · exact ReflTransGen.single (by simp)
    · exact (ReflTransGen.single (by simp : qscSinkCycleCounterexample.digraph.Adj 0 2)).tail
        (by simp)
  have hsink : sinkSet qscSinkCycleCounterexample.digraph = ({1} : Set (Fin 4)) := by
    ext v
    simp only [mem_sinkSet_iff, isSink_iff, Set.mem_singleton_iff, Fin.forall_fin_succ,
      Fin.forall_fin_zero, qscSinkCycleCounterexample_adj]
    fin_cases v <;> simp
  have hsrc : sourceSet qscSinkCycleCounterexample.digraph = ({0} : Set (Fin 4)) := by
    ext v
    simp only [mem_sourceSet_iff, isSource_iff, Set.mem_singleton_iff, Fin.forall_fin_succ,
      Fin.forall_fin_zero, qscSinkCycleCounterexample_adj]
    fin_cases v <;> simp
  have hvalid : IsValidRetainedSet ({0, 1} : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) := by
    rw [isValidRetainedSet_def]; decide
  have hpart : ∀ v : Fin 4, v ∈ sinkSet qscSinkCycleCounterexample.digraph ∨
      v ∈ sourceSet qscSinkCycleCounterexample.digraph ↔ v ∈ ({0, 1} : Finset (Fin 4)) := by
    intro v; rw [hsink, hsrc]; fin_cases v <;> simp
  let M := eliminatedBlock qscSinkCycleCounterexample.weightedLaplacian ({0, 1} : Finset (Fin 4))
  have hM1 : M *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext i; rcases i with ⟨i, hi⟩
    simp only [M, Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, eliminatedBlock_def,
      Matrix.submatrix_apply]
    rw [sum_subtype_eq_sum_dite (· ∉ ({0, 1} : Finset (Fin 4)))]
    simp only [Fin.sum_univ_four]
    fin_cases i <;> dsimp only at hi
    all_goals try (simp at hi; done)
    all_goals
      simp only [qscSinkCycleCounterexample, mkUnitDigraph_weightedLaplacian_apply,
        qscSinkCycleAdj]
      norm_num
  have hnotunit : ¬ IsUnit M := fun hunit ↦ by
    have h10 : (fun _ : {v : Fin 4 // v ∉ ({0, 1} : Finset (Fin 4))} ↦ (1 : ℝ)) = 0 :=
      (Matrix.mulVec_injective_iff_isUnit.mpr hunit) (hM1.trans (Matrix.mulVec_zero M).symm)
    have h2 := congrFun h10 ⟨2, by decide⟩; norm_num at h2
  have hdet0 : M.det = 0 := by
    by_contra hne
    exact hnotunit (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hne))
  have hnonid : ∃ θ₁ θ₂ : Fin 4 → ℝ,
      (∀ i ∈ ({0, 1} : Finset (Fin 4)), θ₁ i = θ₂ i) ∧
      (∀ j ∉ ({0, 1} : Finset (Fin 4)),
        (qscSinkCycleCounterexample.weightedLaplacian *ᵥ θ₁) j =
          (qscSinkCycleCounterexample.weightedLaplacian *ᵥ θ₂) j) ∧
      ∃ i ∈ ({0, 1} : Finset (Fin 4)),
        (qscSinkCycleCounterexample.weightedLaplacian *ᵥ θ₁) i ≠
          (qscSinkCycleCounterexample.weightedLaplacian *ᵥ θ₂) i := by
    let θ₁ : Fin 4 → ℝ := fun _ ↦ 0
    let θ₂ : Fin 4 → ℝ := fun i ↦ if i = 2 ∨ i = 3 then 1 else 0
    refine ⟨θ₁, θ₂, fun i hi ↦ ?_, fun j hj ↦ ?_, ⟨0, by decide, ?_⟩⟩
    · fin_cases i <;> simp at hi <;> simp [θ₁, θ₂]
    · fin_cases j <;> simp at hj <;>
        simp [θ₁, θ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four, qscSinkCycleCounterexample,
          mkUnitDigraph_weightedLaplacian_apply, qscSinkCycleAdj]
    · simp [θ₁, θ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four, qscSinkCycleCounterexample,
        mkUnitDigraph_weightedLaplacian_apply, qscSinkCycleAdj]
  exact ⟨hqsc, hsink, hsrc, hvalid, hpart, hdet0, hnotunit, hnonid⟩

/-- Legacy-named alias of the first seven conjuncts of
`counterexample_lemma44_lemma51_lemma52_thm53` (for `Lemma 4.4(2)`, `Lemma 5.1`, `Lemma 5.2`,
and `Theorem 5.3(2)`). -/
theorem counterexample_lemma45_lemma52_lemma53_thm54 :
    qscSinkCycleCounterexample.digraph.IsQuasiStronglyConnected ∧
    sinkSet qscSinkCycleCounterexample.digraph = ({1} : Set (Fin 4)) ∧
    sourceSet qscSinkCycleCounterexample.digraph = ({0} : Set (Fin 4)) ∧
    IsValidRetainedSet ({0, 1} : Finset (Fin 4)) ({0, 1} : Finset (Fin 4)) ∧
    (∀ v : Fin 4,
      v ∈ sinkSet qscSinkCycleCounterexample.digraph ∨
        v ∈ sourceSet qscSinkCycleCounterexample.digraph ↔
      v ∈ ({0, 1} : Finset (Fin 4))) ∧
    (eliminatedBlock qscSinkCycleCounterexample.weightedLaplacian
      ({0, 1} : Finset (Fin 4))).det = 0 ∧
    ¬ IsUnit (eliminatedBlock qscSinkCycleCounterexample.weightedLaplacian
      ({0, 1} : Finset (Fin 4))) := by
  rcases counterexample_lemma44_lemma51_lemma52_thm53 with
    ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private def qscElimRootAdj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 0 && v == 2) || (u == 1 && v == 3) || (u == 2 && v == 3)

/-- Quasi-strongly connected 4-vertex digraph rooted at `0` with edges `0 → 1`, `0 → 2`, `1 → 3`,
and `2 → 3` (all unit weights). -/
@[nolint defsWithUnderscore]
def qscElimRootCounterexample : FiniteWeightedDigraph (Fin 4) :=
  mkUnitDigraph qscElimRootAdj (by decide)

/-- Adjacency characterization for `qscElimRootCounterexample`. -/
@[simp]
theorem qscElimRootCounterexample_adj (u v : Fin 4) :
    qscElimRootCounterexample.digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) := by
  change qscElimRootAdj u v = true ↔ _
  simp [qscElimRootAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- Counterexample to unguarded `Theorem 4.7` (`templateArxiv.tex:725-727`): eliminating the
unique root `0` of a quasi-strongly connected digraph can preserve invertibility of
`eliminatedBlock` while destroying quasi-strong connectivity in the Kron-reduced graph. -/
theorem counterexample_theorem47 :
    qscElimRootCounterexample.digraph.IsQuasiStronglyConnected ∧
    IsUnit (eliminatedBlock qscElimRootCounterexample.weightedLaplacian
      ({1, 2, 3} : Finset (Fin 4))) ∧
    ¬ (realizedWeightedDigraph (schurComplementOf
        qscElimRootCounterexample.weightedLaplacian
        ({1, 2, 3} : Finset (Fin 4)))).digraph.IsQuasiStronglyConnected := by
  have hqsc : qscElimRootCounterexample.digraph.IsQuasiStronglyConnected := by
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (by simp)
    · exact ReflTransGen.single (by simp)
    · exact (ReflTransGen.single (by simp : qscElimRootCounterexample.digraph.Adj 0 1)).tail
        (by simp)
  let α : Finset (Fin 4) := {1, 2, 3}
  let L := qscElimRootCounterexample.weightedLaplacian
  let M_inv : Matrix {v : Fin 4 // v ∉ α} {v : Fin 4 // v ∉ α} ℝ := Matrix.of fun _ _ ↦ 2⁻¹
  have hmul : eliminatedBlock L α * M_inv = 1 := by
    refine eliminatedBlock_mul_eq_one_of_entry L α M_inv fun p q hp hq ↦ ?_
    fin_cases p <;> fin_cases q <;> dsimp only at hp hq
    all_goals try (simp [α] at hp hq; done)
    simp only [Fin.sum_univ_four, M_inv, Matrix.of_apply, L, qscElimRootCounterexample,
      mkUnitDigraph_weightedLaplacian_apply, qscElimRootAdj, α]
    norm_num
  have hsc_eq : ∀ x y : α, schurComplementOf L α x y = L x.1 y.1 := fun x y ↦ by
    rw [schurComplementOf_apply_of_right_inv L α M_inv hmul]
    have hzero : ∀ p : {v : Fin 4 // v ∉ α}, L x.1 p.1 = 0 := fun p ↦ by
      rcases x with ⟨x, hx⟩; rcases p with ⟨p, hp⟩
      fin_cases x <;> fin_cases p <;> dsimp only at hx hp
      all_goals try (simp [α] at hx hp; done)
      all_goals
        simp [L, qscElimRootCounterexample, mkUnitDigraph_weightedLaplacian_apply,
          qscElimRootAdj]
    simp [hzero]
  have hnot_qsc : ¬ (realizedWeightedDigraph
      (schurComplementOf L α)).digraph.IsQuasiStronglyConnected := by
    rintro ⟨r, hr⟩
    have hno : ∀ k : Fin 4, (hk : k ∈ α) → (k = 1 ∨ k = 2) →
        ∀ x : α, ¬ (realizedWeightedDigraph (schurComplementOf L α)).digraph.Adj x ⟨k, hk⟩ := by
      intro k _ hk0 x hadj
      rw [realizedWeightedDigraph_adj, hsc_eq] at hadj
      rcases x with ⟨x, hx⟩
      rcases hk0 with rfl | rfl <;> fin_cases x <;> dsimp only at hx
      all_goals try (simp [α] at hx; done)
      all_goals first
        | exact hadj.1 rfl
        | simp [L, qscElimRootCounterexample, mkUnitDigraph_weightedLaplacian_apply,
            qscElimRootAdj] at hadj
    have hr1 : r = ⟨1, by decide⟩ := by
      cases hr ⟨1, by decide⟩ with
      | refl => rfl
      | tail _ hadj => exact False.elim (hno 1 (by decide) (Or.inl rfl) _ hadj)
    have hr2 : r = ⟨2, by decide⟩ := by
      cases hr ⟨2, by decide⟩ with
      | refl => rfl
      | tail _ hadj => exact False.elim (hno 2 (by decide) (Or.inr rfl) _ hadj)
    exact (by decide : (1 : Fin 4) ≠ 2) (congrArg Subtype.val (hr1.symm.trans hr2))
  exact ⟨hqsc, isUnit_of_right_inv hmul, hnot_qsc⟩

/-- Legacy-named alias of `counterexample_theorem47`. -/
theorem counterexample_theorem48 :
    qscElimRootCounterexample.digraph.IsQuasiStronglyConnected ∧
    IsUnit (eliminatedBlock qscElimRootCounterexample.weightedLaplacian
      ({1, 2, 3} : Finset (Fin 4))) ∧
    ¬ (realizedWeightedDigraph (schurComplementOf
        qscElimRootCounterexample.weightedLaplacian
        ({1, 2, 3} : Finset (Fin 4)))).digraph.IsQuasiStronglyConnected :=
  counterexample_theorem47

end Counterexamples

section SymmetricWitness

/-- Bidirected 2-vertex digraph (`0 ↔ 1`) with unit edge weights. -/
@[nolint defsWithUnderscore]
def symmetricTwoCycle : FiniteWeightedDigraph (Fin 2) :=
  mkUnitDigraph (fun u v : Fin 2 ↦ u != v) (by decide)

/-- Adjacency characterization for `symmetricTwoCycle`. -/
@[simp]
theorem symmetricTwoCycle_adj (u v : Fin 2) :
    symmetricTwoCycle.digraph.Adj u v ↔ u ≠ v := by
  change (u != v) = true ↔ u ≠ v; simp

/-- Nontrivial directed network witness on `Fin 2` (`0 ↔ 1`, weight `1`) whose weighted Laplacian is
nonzero and symmetric, clarifying that directed weighted Laplacians need not be asymmetric. -/
theorem symmetric_weightedLaplacian_witness :
    ∃ G : FiniteWeightedDigraph (Fin 2),
      G.digraph.Adj 0 1 ∧ G.digraph.Adj 1 0 ∧ G.weightedLaplacian 0 1 = -1 ∧
      G.weightedLaplacian ≠ 0 ∧ (G.weightedLaplacian)ᵀ = G.weightedLaplacian := by
  refine ⟨symmetricTwoCycle, by simp, by simp, ?_, ?_, ?_⟩
  · simp [symmetricTwoCycle, mkUnitDigraph_weightedLaplacian_apply]
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [symmetricTwoCycle, mkUnitDigraph_weightedLaplacian_apply] at h01
  · ext i j; rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [symmetricTwoCycle, mkUnitDigraph_weightedLaplacian_apply]

end SymmetricWitness

section WorkedExamples

private def fourBusAdj (u v : Fin 4) : Bool :=
  (u == 0 && v == 2) || (u == 0 && v == 3) || (u == 3 && v == 2) ||
  (u == 2 && v == 1) || (u == 3 && v == 1)

private def fourBusWeight (u v : Fin 4) : ℝ :=
  match u.1, v.1 with
  | 0, 2 => 1 | 0, 3 => 2 | 3, 2 => 3 | 2, 1 => 4 | 3, 1 => 5 | _, _ => 0

/-- The 4-bus lossless DC power flow network with edges
`(0, 2) : 1`, `(0, 3) : 2`, `(3, 2) : 3`, `(2, 1) : 4`, and `(3, 1) : 5`. -/
@[nolint defsWithUnderscore]
def fourBusNetwork : FiniteWeightedDigraph (Fin 4) :=
  mkWeightedDigraph fourBusAdj (by decide) fourBusWeight fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [fourBusAdj, fourBusWeight] at h ⊢

/-- Adjacency characterization for `fourBusNetwork`. -/
@[simp]
theorem fourBusNetwork_adj (u v : Fin 4) :
    fourBusNetwork.digraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 1) := by
  change fourBusAdj u v = true ↔ _
  simp [fourBusAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- Exact entries of `fourBusNetwork.weightedLaplacian` and identity with `convLaplacian`. -/
theorem fourBusNetwork_weightedLaplacian_eq :
    fourBusNetwork.weightedLaplacian =
      Matrix.of (fun i j : Fin 4 ↦ match i.1, j.1 with
        | 0, 0 => 3  | 0, 2 => -1 | 0, 3 => -2
        | 2, 1 => -4 | 2, 2 => 4
        | 3, 1 => -5 | 3, 2 => -3 | 3, 3 => 8 | _, _ => 0) ∧
    fourBusNetwork.weightedLaplacian = fourBusNetwork.convLaplacian := by
  refine ⟨?_, weightedLaplacian_eq_convLaplacian fourBusNetwork⟩
  ext i j
  rw [fourBusNetwork, mkWeightedDigraph_weightedLaplacian_apply _ _ _ _ fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp [fourBusAdj, fourBusWeight] at h ⊢]
  fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_four, fourBusWeight] <;> simp <;> norm_num

private def fourCycleAdj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) || (u == 3 && v == 0)

/-- Directed 4-cycle `0 → 1 → 2 → 3 → 0` with unit edge weights. -/
@[nolint defsWithUnderscore]
def fourCycleNetwork : FiniteWeightedDigraph (Fin 4) :=
  mkUnitDigraph fourCycleAdj (by decide)

/-- Adjacency characterization for `fourCycleNetwork`. -/
@[simp]
theorem fourCycleNetwork_adj (u v : Fin 4) :
    fourCycleNetwork.digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) := by
  change fourCycleAdj u v = true ↔ _
  simp [fourCycleAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- Exact entries of `fourCycleNetwork.weightedLaplacian`. -/
theorem fourCycleNetwork_weightedLaplacian_eq :
    fourCycleNetwork.weightedLaplacian =
      Matrix.of (fun i j : Fin 4 ↦ match i.1, j.1 with
        | 0, 0 => 1 | 0, 1 => -1 | 1, 1 => 1 | 1, 2 => -1
        | 2, 2 => 1 | 2, 3 => -1 | 3, 0 => -1 | 3, 3 => 1 | _, _ => 0) := by
  ext i j; rw [fourCycleNetwork, mkUnitDigraph_weightedLaplacian_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_four, fourCycleAdj] <;> simp

/-- Eliminating vertex `3` from `fourCycleNetwork` yields an invertible eliminated block and the
directed 3-cycle Laplacian on `{0, 1, 2}`. -/
theorem fourCycleNetwork_kron_reduction :
    let α : Finset (Fin 4) := {0, 1, 2}
    IsUnit (eliminatedBlock fourCycleNetwork.weightedLaplacian α) ∧
    schurComplementOf fourCycleNetwork.weightedLaplacian α =
      Matrix.of (fun i j : α ↦ match i.1.1, j.1.1 with
        | 0, 0 => 1 | 0, 1 => -1 | 1, 1 => 1 | 1, 2 => -1
        | 2, 0 => -1 | 2, 2 => 1 | _, _ => 0) := by
  let α : Finset (Fin 4) := {0, 1, 2}; let L := fourCycleNetwork.weightedLaplacian
  let M_inv : Matrix {v : Fin 4 // v ∉ α} {v : Fin 4 // v ∉ α} ℝ := Matrix.of fun _ _ ↦ 1
  have hmul : eliminatedBlock L α * M_inv = 1 := by
    refine eliminatedBlock_mul_eq_one_of_entry L α M_inv fun p q hp hq ↦ ?_
    fin_cases p <;> fin_cases q <;> dsimp only at hp hq
    all_goals try (simp [α] at hp hq; done)
    simp [Fin.sum_univ_four, M_inv, L, fourCycleNetwork_weightedLaplacian_eq, α]
  refine ⟨isUnit_of_right_inv hmul, ?_⟩
  ext i j; rw [schurComplementOf_apply_of_right_inv L α M_inv hmul]
  simp only [sum_subtype_eq_sum_dite (· ∉ α), Fin.sum_univ_four]
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  fin_cases i <;> fin_cases j <;> dsimp only at hi hj
  all_goals try (simp at hi hj; done)
  all_goals simp [L, fourCycleNetwork_weightedLaplacian_eq, M_inv, α]

private def ieee5Adj (u v : Fin 5) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || (u == 1 && (v == 2 || v == 3 || v == 4)) ||
  (u == 2 && v == 3) || (u == 3 && v == 4)

/-- IEEE-5 test feeder directed graph with unit edge weights (`Fig. 12 (IEEE-5)`). -/
@[nolint defsWithUnderscore]
def ieee5Network : FiniteWeightedDigraph (Fin 5) :=
  mkUnitDigraph ieee5Adj (by decide)

/-- Adjacency characterization for `ieee5Network`. -/
@[simp]
theorem ieee5Network_adj (u v : Fin 5) :
    ieee5Network.digraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by
  change ieee5Adj u v = true ↔ _
  simp [ieee5Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- Exact entries of `ieee5Network.weightedLaplacian`. -/
theorem ieee5Network_weightedLaplacian_eq :
    ieee5Network.weightedLaplacian =
      Matrix.of (fun i j : Fin 5 ↦ match i.1, j.1 with
        | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => -1
        | 1, 1 => 3 | 1, 2 => -1 | 1, 3 => -1 | 1, 4 => -1
        | 2, 2 => 1 | 2, 3 => -1 | 3, 3 => 1 | 3, 4 => -1 | _, _ => 0) := by
  ext i j; rw [ieee5Network, mkUnitDigraph_weightedLaplacian_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_five, ieee5Adj] <;> simp <;> norm_num

/-- Eliminating `{2, 3}` (buses 3 and 4) from `ieee5Network` while retaining `{0, 1, 4}`
(buses 1, 2, 5) yields an invertible eliminated block and the reduced 3-vertex Laplacian. -/
theorem ieee5Network_kron_reduction :
    let α : Finset (Fin 5) := {0, 1, 4}
    IsUnit (eliminatedBlock ieee5Network.weightedLaplacian α) ∧
    schurComplementOf ieee5Network.weightedLaplacian α =
      Matrix.of (fun i j : α ↦ match i.1.1, j.1.1 with
        | 0, 0 => 2 | 0, 1 => -1 | 0, 4 => -1
        | 1, 1 => 3 | 1, 4 => -3 | _, _ => 0) := by
  let α : Finset (Fin 5) := {0, 1, 4}; let L := ieee5Network.weightedLaplacian
  let M_inv : Matrix {v : Fin 5 // v ∉ α} {v : Fin 5 // v ∉ α} ℝ :=
    Matrix.of fun p q ↦ if p.1 = 2 ∧ q.1 = 3 then 1 else if p = q then 1 else 0
  have hmul : eliminatedBlock L α * M_inv = 1 := by
    refine eliminatedBlock_mul_eq_one_of_entry L α M_inv fun p q hp hq ↦ ?_
    fin_cases p <;> fin_cases q <;> dsimp only at hp hq
    all_goals try (simp [α] at hp hq; done)
    all_goals simp [Fin.sum_univ_five, M_inv, L, ieee5Network_weightedLaplacian_eq, α]
  refine ⟨isUnit_of_right_inv hmul, ?_⟩
  ext i j; rw [schurComplementOf_apply_of_right_inv L α M_inv hmul]
  simp only [sum_subtype_eq_sum_dite (· ∉ α), Fin.sum_univ_five]
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  fin_cases i <;> fin_cases j <;> dsimp only at hi hj
  all_goals try (simp at hi hj; done)
  all_goals first
    | (simp [L, ieee5Network_weightedLaplacian_eq, M_inv, α]; norm_num)
    | simp [L, ieee5Network_weightedLaplacian_eq, M_inv, α]

private def ieee9Adj (u v : Fin 9) : Bool :=
  (u == 0 && v == 3) || (u == 1 && v == 6) || (u == 2 && v == 8) ||
  (u == 3 && (v == 4 || v == 5)) || (u == 6 && (v == 4 || v == 7)) ||
  (u == 8 && (v == 5 || v == 7))

/-- IEEE-9 test feeder directed graph with unit edge weights (`Fig. 13 (IEEE-9)`). -/
@[nolint defsWithUnderscore]
def ieee9Network : FiniteWeightedDigraph (Fin 9) :=
  mkUnitDigraph ieee9Adj (by decide)

/-- Adjacency characterization for `ieee9Network`. -/
@[simp]
theorem ieee9Network_adj (u v : Fin 9) :
    ieee9Network.digraph.Adj u v ↔
      (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 6) ∨ (u = 2 ∧ v = 8) ∨
      (u = 3 ∧ (v = 4 ∨ v = 5)) ∨ (u = 6 ∧ (v = 4 ∨ v = 7)) ∨
      (u = 8 ∧ (v = 5 ∨ v = 7)) := by
  change ieee9Adj u v = true ↔ _
  simp [ieee9Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

/-- Exact entries of `ieee9Network.weightedLaplacian`. -/
theorem ieee9Network_weightedLaplacian_eq :
    ieee9Network.weightedLaplacian =
      Matrix.of (fun i j : Fin 9 ↦ match i.1, j.1 with
        | 0, 0 => 1  | 0, 3 => -1 | 1, 1 => 1  | 1, 6 => -1 | 2, 2 => 1  | 2, 8 => -1
        | 3, 3 => 2  | 3, 4 => -1 | 3, 5 => -1 | 6, 4 => -1 | 6, 6 => 2  | 6, 7 => -1
        | 8, 5 => -1 | 8, 7 => -1 | 8, 8 => 2  | _, _ => 0) := by
  ext i j; rw [ieee9Network, mkUnitDigraph_weightedLaplacian_apply]
  have hsum : ∀ a : Fin 9, (∑ k : Fin 9, (if ieee9Adj a k then (1 : ℝ) else 0)) =
      match a.1 with | 0 | 1 | 2 => 1 | 3 | 6 | 8 => 2 | _ => 0 := fun a ↦ by
    fin_cases a <;> (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ieee9Adj]; norm_num)
  rw [hsum i]
  fin_cases i <;> fin_cases j <;> simp [ieee9Adj]

private def ieee9Mat (i j : Fin 9) : ℝ :=
  match i.1, j.1 with
  | 0, 0 => 1  | 0, 3 => -1 | 1, 1 => 1  | 1, 6 => -1 | 2, 2 => 1  | 2, 8 => -1
  | 3, 3 => 2  | 3, 4 => -1 | 3, 5 => -1 | 6, 4 => -1 | 6, 6 => 2  | 6, 7 => -1
  | 8, 5 => -1 | 8, 7 => -1 | 8, 8 => 2  | _, _ => 0

private lemma ieee9_schur_entry (i j : Fin 9) (hi : i ≠ 3 ∧ i ≠ 6) (hj : j ≠ 3 ∧ j ≠ 6) :
    ieee9Mat i j - (ieee9Mat i 3 * (1 / 2 : ℝ) * ieee9Mat 3 j +
      ieee9Mat i 6 * (1 / 2 : ℝ) * ieee9Mat 6 j) =
      match i.1, j.1 with
      | 0, 0 => 1  | 0, 4 => -(1 / 2 : ℝ) | 0, 5 => -(1 / 2 : ℝ)
      | 1, 1 => 1  | 1, 4 => -(1 / 2 : ℝ) | 1, 7 => -(1 / 2 : ℝ)
      | 2, 2 => 1  | 2, 8 => -1 | 8, 5 => -1 | 8, 7 => -1 | 8, 8 => 2 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp at hi hj <;> norm_num [ieee9Mat]

/-- Eliminating `{3, 6}` (buses 4 and 7) from `ieee9Network` while retaining `{0, 1, 2, 4, 5, 7, 8}`
(buses 1, 2, 3, 5, 6, 8, 9) yields an invertible eliminated block and the reduced 7-vertex
Laplacian. -/
theorem ieee9Network_kron_reduction :
    let α : Finset (Fin 9) := {0, 1, 2, 4, 5, 7, 8}
    IsUnit (eliminatedBlock ieee9Network.weightedLaplacian α) ∧
    schurComplementOf ieee9Network.weightedLaplacian α =
      Matrix.of (fun i j : α ↦ match i.1.1, j.1.1 with
        | 0, 0 => 1  | 0, 4 => -(1 / 2 : ℝ) | 0, 5 => -(1 / 2 : ℝ)
        | 1, 1 => 1  | 1, 4 => -(1 / 2 : ℝ) | 1, 7 => -(1 / 2 : ℝ)
        | 2, 2 => 1  | 2, 8 => -1 | 8, 5 => -1 | 8, 7 => -1 | 8, 8 => 2 | _, _ => 0) := by
  let α : Finset (Fin 9) := {0, 1, 2, 4, 5, 7, 8}; let L := ieee9Network.weightedLaplacian
  let M_inv : Matrix {v : Fin 9 // v ∉ α} {v : Fin 9 // v ∉ α} ℝ :=
    Matrix.of fun p q ↦ if p = q then (1 / 2 : ℝ) else 0
  have hnot : ∀ k : Fin 9, k ∉ α ↔ k = 3 ∨ k = 6 := fun k ↦ by
    fin_cases k <;> simp [α]
  have hmul : eliminatedBlock L α * M_inv = 1 := by
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single q
      (fun r _ hr ↦ by simp [M_inv, hr]) (fun hm ↦ False.elim (hm (Finset.mem_univ q)))]
    rcases p with ⟨p, hp⟩; rcases q with ⟨q, hq⟩
    simp only [eliminatedBlock_def, Matrix.submatrix_apply, M_inv, Matrix.of_apply, ↓reduceIte,
      L, ieee9Network_weightedLaplacian_eq]
    fin_cases p <;> fin_cases q <;> dsimp only at hp hq
    all_goals try (simp only [hnot] at hp hq; simp at hp hq; done)
    all_goals norm_num
  refine ⟨isUnit_of_right_inv hmul, ?_⟩
  ext i j; rw [schurComplementOf_apply_of_right_inv L α M_inv hmul]
  have hM_mul : ∀ p : {v : Fin 9 // v ∉ α},
      (∑ x : {v : Fin 9 // v ∉ α}, L i.1 x.1 * M_inv x p) = L i.1 p.1 * (1 / 2 : ℝ) := fun p ↦ by
    rw [Finset.sum_eq_single p (fun x _ hx ↦ by simp [M_inv, hx])
      (fun hm ↦ False.elim (hm (Finset.mem_univ p)))]
    simp [M_inv]
  simp_rw [hM_mul, sum_subtype_eq_sum_dite (· ∉ α)]
  have hsum2 : (∑ k : Fin 9, if hk : k ∉ α then L i.1 k * (1 / 2 : ℝ) * L k j.1 else 0) =
      L i.1 3 * (1 / 2 : ℝ) * L 3 j.1 + L i.1 6 * (1 / 2 : ℝ) * L 6 j.1 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hnot]
    simp
  rw [hsum2]; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  have hL_eq : ∀ a b : Fin 9, L a b = ieee9Mat a b := fun a b ↦ by
    simp only [L, ieee9Network_weightedLaplacian_eq, Matrix.of_apply, ieee9Mat]
  simp only [hL_eq, Matrix.of_apply]
  have hi' : i ≠ 3 ∧ i ≠ 6 := by
    have h := (hnot i).not.mp (not_not.mpr hi)
    tauto
  have hj' : j ≠ 3 ∧ j ≠ 6 := by
    have h := (hnot j).not.mp (not_not.mpr hj)
    tauto
  exact ieee9_schur_entry i j hi' hj'

end WorkedExamples

end Papers.arxiv_2302_08896
