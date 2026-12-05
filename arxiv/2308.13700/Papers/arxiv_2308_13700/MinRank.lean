module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Sen, Kenneth Goodenough, Don
   Towsley, "Multipartite Entanglement Distribution in Quantum Networks using Subgraph
   Complementations", arXiv:2308.13700, https://arxiv.org/abs/2308.13700, DOI:
   https://doi.org/10.22331/q-2025-11-17-1911. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MinimumRank
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Papers.arxiv_2308_13700.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distribution Time, Alekseev–Lozin Bound, and Minimum Rank over $\mathbb{F}_2$

Formalizes Section 4.1 and the theoretical core of Section 4.2 of `arXiv:2308.13700`
(`main.tex:143-184`):

- **Theorem 1 (`GSDtime`, `main.tex:157-169`)**: `totalSCTime_eq_scNumber_mul_singleSCTime_avg`.
- **Theorem 2 (`main.tex:176-178`, Alekseev–Lozin)**: `scNumber_le_card_sub_one`.
- **Minimum rank over $\mathbb{F}_2$ (`main.tex:181`, Buchanan–Purcell–Rombach)**:
  `minRank_zmod2_eq_sInf_add_diagonal`, `minRank_le_scNumber`, `scNumber_le_minRank_add_one`,
  and `scNumber_eq_minRank_or_minRank_add_one`, connecting directly to
  `SimpleGraph.minRank G (ZMod 2)` from `PaperLib.Combinatorics.SimpleGraph.MinimumRank`.
- **Wheel graph $W_5$ (`main.tex:144-152`)**: `scNumber_wheelGraph_four` and
  `minRank_wheelGraph_four_zmod2` on `SimpleGraph.wheelGraph 4`.
-/

public section

namespace Papers.arxiv_2308_13700

open scoped Matrix

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma matrix_eq_zero_of_rank_eq_zero {m n : Type*} [Fintype n]
    {M : Matrix m n (ZMod 2)} (h : M.rank = 0) : M = 0 := by
  classical
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp h
  ext i j
  have hmem : M *ᵥ Pi.single j (1 : ZMod 2) ∈ LinearMap.range M.mulVecLin :=
    ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hi := congrFun hmem i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi

private lemma finrank_sup_le_add {K : Type*} [DivisionRing K] {M : Type*} [AddCommGroup M]
    [Module K M] [Module.Finite K M] (S T : Submodule K M) :
    Module.finrank K ↥(S ⊔ T) ≤ Module.finrank K S + Module.finrank K T := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  omega

private lemma vecMulVec_mulVec {V : Type*} [Fintype V] (u v w : V → ZMod 2) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc]
  rw [← Finset.mul_sum, mul_comm]

/-! ### Theorem 1 (`\label{GSDtime}`, `main.tex:157-169`) -/

section Theorem1

variable {V : Type*}

/-- **Theorem 1 (`GSDtime`, `main.tex:157-169`)**: For a finite graph `G` and a minimum-size
subgraph complementation system `S` of cardinality `scNumber G`, the linear distribution time
equals `scNumber G * singleSCTime γ (avgSubsetSize S)`. -/
theorem totalSCTime_eq_scNumber_mul_singleSCTime_avg (G : SimpleGraph V)
    (S : Finset (Finset V)) (hmin : S.card = scNumber G) (γ : ℝ) :
    totalSCTime γ S = (scNumber G : ℝ) * singleSCTime γ (avgSubsetSize S) := by
  rw [totalSCTime_eq_mul_sum, singleSCTime_eq, avgSubsetSize_eq, ← hmin]
  by_cases h0 : S.card = 0
  · have hS : S = ∅ := Finset.card_eq_zero.mp h0
    subst hS
    simp
  · have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    field_simp [hne]

/-- **Theorem 1 (`GSDtime`, `main.tex:157-169`)**, non-empty system form with explicit `γ > 0`
matching `main.tex:155`. -/
theorem totalSCTime_eq_scNumber_mul_singleSCTime_avg_of_nonempty (G : SimpleGraph V)
    (S : Finset (Finset V)) (_hS : IsSCSystem G S) (hmin : S.card = scNumber G)
    (_hne : S.Nonempty) {γ : ℝ} (_hγ : 0 < γ) :
    totalSCTime γ S = (scNumber G : ℝ) * singleSCTime γ (avgSubsetSize S) :=
  totalSCTime_eq_scNumber_mul_singleSCTime_avg G S hmin γ

end Theorem1

/-! ### Theorem 2 (Alekseev–Lozin Bound, `main.tex:176-178`) -/

section Theorem2

/-- Lifting a subgraph complementation system from `{u : V // u ≠ v}` to `V` leaves `v` isolated
and reproduces the induced graph on `{u : V // u ≠ v}`. -/
theorem isSCSystem_of_isolated {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (hiso : ∀ u, ¬ G.Adj v u) {S' : Finset (Finset { u : V // u ≠ v })}
    (hS' : IsSCSystem (G.induce { u : V | u ≠ v }) S') :
    IsSCSystem G (S'.image fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  rw [isSCSystem_iff] at hS' ⊢
  ext a b
  rw [scSystemGraph_adj]
  by_cases ha : a = v
  · subst ha
    have hfalse : ¬ G.Adj a b := hiso b
    simp only [hfalse, iff_false, not_and]
    intro _
    have hempty : ((S'.image fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩).filter
        fun A ↦ a ∈ A ∧ b ∈ A) = ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨B, _, rfl⟩ haB _
      rcases Finset.mem_map.mp haB with ⟨⟨x, hx⟩, _, hxa⟩
      exact hx hxa
    rw [hempty, Finset.card_empty]
    exact Nat.not_odd_zero
  · by_cases hb : b = v
    · subst hb
      have hfalse : ¬ G.Adj a b := fun h ↦ hiso a h.symm
      simp only [hfalse, iff_false, not_and]
      intro _
      have hempty : ((S'.image fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩).filter
          fun A ↦ a ∈ A ∧ b ∈ A) = ∅ := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨B, _, rfl⟩ _ hbB
        rcases Finset.mem_map.mp hbB with ⟨⟨x, hx⟩, _, hxb⟩
        exact hx hxb
      rw [hempty, Finset.card_empty]
      exact Nat.not_odd_zero
    · let a' : { u : V // u ≠ v } := ⟨a, ha⟩
      let b' : { u : V // u ≠ v } := ⟨b, hb⟩
      have hpre : ∀ B : Finset { u : V // u ≠ v },
          (B.map ⟨Subtype.val, Subtype.val_injective⟩).preimage Subtype.val
            Subtype.val_injective.injOn = B := by
        intro B
        ext x
        rw [Finset.mem_preimage, Finset.mem_map]
        simp only [Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right]
      have hcard :
          ((S'.image fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩).filter
              fun A ↦ a ∈ A ∧ b ∈ A).card =
            (S'.filter fun B ↦ a' ∈ B ∧ b' ∈ B).card := by
        refine Finset.card_bij (fun A _ ↦ A.preimage Subtype.val Subtype.val_injective.injOn)
          ?_ ?_ ?_
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_image] at hA ⊢
          obtain ⟨⟨B, hBS, rfl⟩, haA, hbA⟩ := hA
          rw [hpre B]
          refine ⟨hBS, ?_, ?_⟩
          · rcases Finset.mem_map.mp haA with ⟨x, hx, hxa⟩
            exact (Subtype.ext hxa : x = a') ▸ hx
          · rcases Finset.mem_map.mp hbA with ⟨x, hx, hxb⟩
            exact (Subtype.ext hxb : x = b') ▸ hx
        · intro A₁ hA₁ A₂ hA₂ h
          simp only [Finset.mem_filter, Finset.mem_image] at hA₁ hA₂
          obtain ⟨⟨B₁, _, rfl⟩, _⟩ := hA₁
          obtain ⟨⟨B₂, _, rfl⟩, _⟩ := hA₂
          rw [hpre B₁, hpre B₂] at h
          rw [h]
        · intro B hB
          simp only [Finset.mem_filter] at hB
          refine ⟨B.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, hpre B⟩
          simp only [Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨B, hB.1, rfl⟩, Finset.mem_map.mpr ⟨a', hB.2.1, rfl⟩,
            Finset.mem_map.mpr ⟨b', hB.2.2, rfl⟩⟩
      rw [hcard]
      have hne_iff : (a ≠ b) ↔ (a' ≠ b') := by
        constructor
        · intro h h'; exact h (congrArg Subtype.val h')
        · intro h h'; exact h (Subtype.ext h')
      rw [hne_iff, ← scSystemGraph_adj S' a' b', hS']
      rfl

/-- **Theorem 2 (`main.tex:176-178`, Alekseev–Lozin 2001)**: Every finite simple graph `G` on
`n ≥ 1` vertices satisfies $\mathbb{c}_2(G) \le n - 1$. -/
theorem scNumber_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    scNumber G ≤ Fintype.card V - 1 := by
  classical
  suffices ∀ n : ℕ, ∀ (W : Type _) [Fintype W] [Nonempty W] (H : SimpleGraph W),
      Fintype.card W = n → scNumber H ≤ n - 1 from
    this (Fintype.card V) V G rfl
  intro n
  induction n with
  | zero =>
    intro W _ _ _ hcard
    have := Fintype.card_pos (α := W)
    omega
  | succ m ih =>
    intro W _ _ H hcard
    cases m with
    | zero =>
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hbot : H = ⊥ := by
        ext u v
        simp [Subsingleton.elim u v]
      rw [hbot, scNumber_bot]
    | succ k =>
      let v : W := Classical.arbitrary W
      let A : Finset W := insert v (H.neighborFinset v)
      let H₁ : SimpleGraph W := subgraphCompl H (A : Set W)
      have hiso : ∀ u : W, ¬ H₁.Adj v u := by
        intro u hu
        rw [subgraphCompl_adj] at hu
        by_cases hadj : H.Adj v u
        · have huA : u ∈ (A : Set W) := by
            simp [A, hadj]
          have hvA : v ∈ (A : Set W) := by simp [A]
          exact (hu.2.mp hadj) ⟨hvA, huA⟩
        · have huA : u ∉ (A : Set W) := by
            simp only [A, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
              SimpleGraph.mem_neighborFinset, not_or]
            exact ⟨hu.1.symm, hadj⟩
          exact hadj (hu.2.mpr fun h ↦ huA h.2)
      let W' := { u : W // u ≠ v }
      have hcard' : Fintype.card W' = k + 1 := by
        have h1 : Fintype.card { u : W // u = v } = 1 := Fintype.card_ofSubsingleton ⟨v, rfl⟩
        have h2 := Fintype.card_subtype_compl (fun u : W ↦ u = v)
        change Fintype.card W' = Fintype.card W - Fintype.card { u : W // u = v } at h2
        omega
      have hne' : Nonempty W' := Fintype.card_pos_iff.mp (by omega)
      have hIH := ih W' (H₁.induce { u : W | u ≠ v }) hcard'
      obtain ⟨S', hS', hS'card⟩ := exists_isSCSystem_card_eq (H₁.induce { u : W | u ≠ v })
      have hS₁ : IsSCSystem H₁
          (S'.image fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩) :=
        isSCSystem_of_isolated hiso hS'
      have hsc1 : scNumber H₁ ≤ k := by
        calc scNumber H₁ ≤ (S'.image fun B ↦ B.map ⟨Subtype.val, Subtype.val_injective⟩).card :=
              scNumber_le_card hS₁
          _ ≤ S'.card := Finset.card_image_le
          _ = scNumber (H₁.induce { u : W | u ≠ v }) := hS'card
          _ ≤ k := by omega
      have hH : H = subgraphCompl H₁ (A : Set W) := (subgraphCompl_subgraphCompl H (A : Set W)).symm
      rw [hH]
      calc scNumber (subgraphCompl H₁ (A : Set W)) ≤ scNumber H₁ + 1 :=
            scNumber_subgraphCompl_le H₁ A
        _ ≤ k + 1 := by omega

/-- Signed integer form of Theorem 2 (`main.tex:176-178`), avoiding truncated `ℕ` subtraction. -/
theorem scNumber_int_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (scNumber G : ℤ) ≤ (Fintype.card V : ℤ) - 1 := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have h2 := scNumber_le_card_sub_one G
  omega

end Theorem2

/-! ### Minimum Rank over $\mathbb{F}_2$ and Albert's Decomposition (`main.tex:181`) -/

section MinRankF2

variable {V : Type*}

/-- Over `ZMod 2`, a matrix belongs to `G.symmPattern (ZMod 2)` iff it equals
`G.adjMatrix (ZMod 2) + Matrix.diagonal d` for some binary diagonal vector `d : V → ZMod 2`. -/
theorem mem_symmPattern_zmod2_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Matrix V V (ZMod 2)} :
    A ∈ G.symmPattern (ZMod 2) ↔
      ∃ d : V → ZMod 2, A = G.adjMatrix (ZMod 2) + Matrix.diagonal d := by
  rw [SimpleGraph.mem_symmPattern_iff]
  constructor
  · rintro ⟨_, hoff⟩
    refine ⟨fun i ↦ A i i, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply_ne _ hij,
        add_zero]
      have h := hoff i j hij
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte]
        rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
        · exact ((h.mpr hadj) h0).elim
        · exact h1
      · simp only [hadj, ↓reduceIte]
        by_contra hne
        exact hadj (h.mp hne)
  · rintro ⟨d, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_add, SimpleGraph.isSymm_adjMatrix,
        Matrix.diagonal_transpose]
    · intro i j hij
      simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply_ne _ hij,
        add_zero]
      by_cases hadj : G.Adj i j <;> simp [hadj]

/-- `SimpleGraph.minRank G (ZMod 2)` equals $\min_D \mathrm{rank}(A_G + D)$ over binary diagonal
matrices $D$ (`main.tex:181`). -/
theorem minRank_zmod2_eq_sInf_add_diagonal [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minRank (ZMod 2) =
      sInf { r : ℕ | ∃ d : V → ZMod 2, (G.adjMatrix (ZMod 2) + Matrix.diagonal d).rank = r } := by
  rw [SimpleGraph.minRank_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨d, rfl⟩ := (mem_symmPattern_zmod2_iff G).mp hA
    exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩
    exact ⟨G.adjMatrix (ZMod 2) + Matrix.diagonal d,
      (mem_symmPattern_zmod2_iff G).mpr ⟨d, rfl⟩, rfl⟩

/-- Indicator vector of `A : Finset V` over `ZMod 2`. -/
private noncomputable def indVec (A : Finset V) : V → ZMod 2 :=
  fun u ↦ by classical exact if u ∈ A then 1 else 0

private lemma indVec_apply [DecidableEq V] (A : Finset V) (u : V) :
    indVec A u = if u ∈ A then 1 else 0 := by
  classical
  simp [indVec]

private lemma rank_vecMulVec_le_one [Fintype V] (v w : V → ZMod 2) :
    (Matrix.vecMulVec v w).rank ≤ 1 := by
  classical
  have hle : LinearMap.range (Matrix.vecMulVec v w).mulVecLin ≤ Submodule.span (ZMod 2) {v} := by
    rintro _ ⟨x, rfl⟩
    change Matrix.vecMulVec v w *ᵥ x ∈ _
    rw [vecMulVec_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  calc (Matrix.vecMulVec v w).rank
      = Module.finrank (ZMod 2) (LinearMap.range (Matrix.vecMulVec v w).mulVecLin) := rfl
    _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (V → ZMod 2))) :=
        Submodule.finrank_mono hle
    _ ≤ 1 := by
        simpa using finrank_span_le_card ({v} : Set (V → ZMod 2))

private lemma rank_add_le_rank_add_rank [Fintype V] (A B : Matrix V V (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change (A + B) *ᵥ x ∈ _
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  calc (A + B).rank
      ≤ Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono hle
    _ ≤ A.rank + B.rank := finrank_sup_le_add _ _

private lemma rank_sum_vecMulVec_le [Fintype V] {ι : Type*} (s : Finset ι) (f : ι → V → ZMod 2) :
    (∑ i ∈ s, Matrix.vecMulVec (f i) (f i)).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty]
    have h0 : (0 : Matrix V V (ZMod 2)).rank = 0 := by
      rw [Matrix.rank, Submodule.finrank_eq_zero]
      ext x
      simp
    exact h0.le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc (Matrix.vecMulVec (f a) (f a) + ∑ i ∈ s, Matrix.vecMulVec (f i) (f i)).rank
        ≤ (Matrix.vecMulVec (f a) (f a)).rank + (∑ i ∈ s, Matrix.vecMulVec (f i) (f i)).rank :=
          rank_add_le_rank_add_rank _ _
      _ ≤ 1 + s.card := Nat.add_le_add (rank_vecMulVec_le_one _ _) ih
      _ = s.card + 1 := Nat.add_comm 1 s.card

/-- Lower bound $mr(G, \mathbb{F}_2) \le \mathbb{c}_2(G)$ (`main.tex:181`). -/
theorem minRank_le_scNumber [Fintype V] (G : SimpleGraph V) :
    G.minRank (ZMod 2) ≤ scNumber G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
  rw [isSCSystem_iff] at hS
  let M : Matrix V V (ZMod 2) := ∑ A ∈ S, Matrix.vecMulVec (indVec A) (indVec A)
  have hMmem : M ∈ G.symmPattern (ZMod 2) := by
    rw [SimpleGraph.mem_symmPattern_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      ext i j
      simp [Matrix.vecMulVec_apply, mul_comm]
    · intro i j hij
      have hMij : M i j = G.adjMatrix (ZMod 2) i j := by
        rw [← hS, scSystemGraph_adjMatrix_zmod2 S hij]
        simp only [M, Matrix.sum_apply, Matrix.vecMulVec_apply, indVec_apply]
      rw [hMij, SimpleGraph.adjMatrix_apply]
      by_cases hadj : G.Adj i j <;> simp [hadj]
  calc G.minRank (ZMod 2) ≤ M.rank := SimpleGraph.minRank_le hMmem
    _ ≤ S.card := rank_sum_vecMulVec_le S indVec
    _ = scNumber G := hcard

/-- In `ZMod 2`, `x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x)` when `M` is symmetric. -/
private lemma dotProduct_mulVec_comm [Fintype V] {M : Matrix V V (ZMod 2)} (hM : M.IsSymm)
    (x y : V → ZMod 2) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  have h1 : x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [h1, hM, dotProduct_comm]

/-- For a symmetric matrix `M` over `ZMod 2`, the quadratic form `x ⬝ᵥ (M *ᵥ x)` is linear and
equals `∑ i, x i * M i i`. -/
private lemma dotProduct_mulVec_self_eq_sum_diag [Fintype V] {M : Matrix V V (ZMod 2)}
    (hM : M.IsSymm) (x : V → ZMod 2) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i : V, x i * M i i := by
  classical
  have hstep : ∀ y z : V → ZMod 2,
      (y + z) ⬝ᵥ (M *ᵥ (y + z)) = y ⬝ᵥ (M *ᵥ y) + z ⬝ᵥ (M *ᵥ z) := by
    intro y z
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have hcomm := dotProduct_mulVec_comm hM z y
    rw [hcomm]
    have hzero : y ⬝ᵥ (M *ᵥ z) + y ⬝ᵥ (M *ᵥ z) = 0 := zmod2_add_self _
    calc (y ⬝ᵥ (M *ᵥ y) + y ⬝ᵥ (M *ᵥ z)) + (y ⬝ᵥ (M *ᵥ z) + z ⬝ᵥ (M *ᵥ z))
        = y ⬝ᵥ (M *ᵥ y) + (y ⬝ᵥ (M *ᵥ z) + y ⬝ᵥ (M *ᵥ z)) + z ⬝ᵥ (M *ᵥ z) := by ring
      _ = y ⬝ᵥ (M *ᵥ y) + 0 + z ⬝ᵥ (M *ᵥ z) := by rw [hzero]
      _ = y ⬝ᵥ (M *ᵥ y) + z ⬝ᵥ (M *ᵥ z) := by ring
  have hdecomp : x = ∑ i : V, Pi.single i (x i) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  suffices ∀ s : Finset V,
      (∑ i ∈ s, Pi.single i (x i)) ⬝ᵥ (M *ᵥ (∑ i ∈ s, Pi.single i (x i))) =
        ∑ i ∈ s, x i * M i i by
    simpa only [← hdecomp] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hstep, ih, Finset.sum_insert ha]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        calc x a * (M a a * x a) = (x a * x a) * M a a := by ring
          _ = x a * M a a := by rw [zmod2_mul_self]
      · intro j _ hja; simp [hja]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · intro i _ hia; simp [hia]
    · intro h; exact (h (Finset.mem_univ a)).elim

/-- A symmetric matrix over `ZMod 2` has a `1` on the diagonal iff `∃ x, x ⬝ᵥ (M *ᵥ x) = 1`. -/
private lemma exists_diag_eq_one_iff_exists_quad_eq_one [Fintype V] {M : Matrix V V (ZMod 2)}
    (hM : M.IsSymm) :
    (∃ i : V, M i i = 1) ↔ ∃ x : V → ZMod 2, x ⬝ᵥ (M *ᵥ x) = 1 := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨Pi.single i 1, ?_⟩
    rw [dotProduct_mulVec_self_eq_sum_diag hM]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · rintro ⟨x, hx⟩
    rw [dotProduct_mulVec_self_eq_sum_diag hM] at hx
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i : V, M i i = 0 := by
      intro i
      rcases zmod2_eq_zero_or_one (M i i) with h0 | h1
      · exact h0
      · exact (hnone i h1).elim
    simp [hzero] at hx

/-- Rank drop step: for symmetric `M` over `ZMod 2` and `x` with `x ⬝ᵥ (M *ᵥ x) = 1`, setting
`v = M *ᵥ x` and `M' = M + vecMulVec v v` strictly decreases the rank. -/
private lemma rank_add_vecMulVec_lt [Fintype V] {M : Matrix V V (ZMod 2)} (hM : M.IsSymm)
    {x : V → ZMod 2} (hx : x ⬝ᵥ (M *ᵥ x) = 1) :
    (M + Matrix.vecMulVec (M *ᵥ x) (M *ᵥ x)).rank < M.rank := by
  let v : V → ZMod 2 := M *ᵥ x
  let M' : Matrix V V (ZMod 2) := M + Matrix.vecMulVec v v
  have hvx : v ⬝ᵥ x = 1 := by rw [dotProduct_comm]; exact hx
  have hker_le : LinearMap.ker M.mulVecLin ≤ LinearMap.ker M'.mulVecLin := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    change M *ᵥ w = 0 at hw
    change (M + Matrix.vecMulVec v v) *ᵥ w = 0
    rw [Matrix.add_mulVec, hw, zero_add, vecMulVec_mulVec]
    have hvw : v ⬝ᵥ w = 0 := by
      have : v ⬝ᵥ w = x ⬝ᵥ (M *ᵥ w) := by
        rw [dotProduct_comm, dotProduct_mulVec_comm hM, dotProduct_comm]
      rw [this, hw, dotProduct_zero]
    rw [hvw, zero_smul]
  have hx_mem : x ∈ LinearMap.ker M'.mulVecLin := by
    rw [LinearMap.mem_ker]
    change (M + Matrix.vecMulVec v v) *ᵥ x = 0
    rw [Matrix.add_mulVec, vecMulVec_mulVec, hvx, one_smul]
    ext i
    exact zmod2_add_self (v i)
  have hx_notMem : x ∉ LinearMap.ker M.mulVecLin := by
    intro h
    rw [LinearMap.mem_ker] at h
    change M *ᵥ x = 0 at h
    rw [h, dotProduct_zero] at hx
    exact zero_ne_one hx
  have hker_lt : LinearMap.ker M.mulVecLin < LinearMap.ker M'.mulVecLin :=
    lt_of_le_of_ne hker_le fun heq ↦ hx_notMem (heq ▸ hx_mem)
  have hfin_lt : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) <
      Module.finrank (ZMod 2) (LinearMap.ker M'.mulVecLin) :=
    Submodule.finrank_lt_finrank_of_lt hker_lt
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
  change M.rank + Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = _ at h1
  change M'.rank + Module.finrank (ZMod 2) (LinearMap.ker M'.mulVecLin) = _ at h2
  change M'.rank < M.rank
  omega

/-- Albert's theorem over $\mathbb{F}_2$: every symmetric matrix `M` over `ZMod 2` that is either
zero or non-alternating (`∃ i, M i i = 1`) is a sum of at most `M.rank` symmetric rank-1 outer
products `vecMulVec v v`. -/
private lemma exists_list_vecMulVec_of_isSymm_nonAlt [Fintype V] :
    ∀ r : ℕ, ∀ M : Matrix V V (ZMod 2), M.rank ≤ r → M.IsSymm →
      (M = 0 ∨ ∃ i : V, M i i = 1) →
      ∃ L : List (V → ZMod 2), L.length ≤ M.rank ∧
        M = (L.map fun v ↦ Matrix.vecMulVec v v).sum := by
  classical
  intro r
  induction r with
  | zero =>
    intro M hrank _ _
    have h0 : M = 0 := matrix_eq_zero_of_rank_eq_zero (Nat.eq_zero_of_le_zero hrank)
    exact ⟨[], by simp, by simp [h0]⟩
  | succ r ih =>
    intro M hrank hM hnonAlt
    rcases hnonAlt with rfl | hdiag
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨x, hx⟩ := (exists_diag_eq_one_iff_exists_quad_eq_one hM).mp hdiag
      have hpivot : ∃ p : V → ZMod 2, p ⬝ᵥ (M *ᵥ p) = 1 ∧
          ((M + Matrix.vecMulVec (M *ᵥ p) (M *ᵥ p) = 0) ∨
            ∃ i : V, (M + Matrix.vecMulVec (M *ᵥ p) (M *ᵥ p)) i i = 1) := by
        let M' := M + Matrix.vecMulVec (M *ᵥ x) (M *ᵥ x)
        have hM'symm : M'.IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_add, hM]
          congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
        by_cases hcase : M' = 0 ∨ ∃ i : V, M' i i = 1
        · exact ⟨x, hx, hcase⟩
        · push Not at hcase
          obtain ⟨hM'ne, hM'alt⟩ := hcase
          have hM'quad : ∀ y : V → ZMod 2, y ⬝ᵥ (M' *ᵥ y) = 0 := by
            intro y
            rcases zmod2_eq_zero_or_one (y ⬝ᵥ (M' *ᵥ y)) with h0 | h1
            · exact h0
            · obtain ⟨i, hi⟩ := (exists_diag_eq_one_iff_exists_quad_eq_one hM'symm).mpr ⟨y, h1⟩
              exact (hM'alt i hi).elim
          have hab : ∃ a b : V → ZMod 2, a ⬝ᵥ (M' *ᵥ b) = 1 := by
            have hent : ∃ i j : V, M' i j ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hM'ne
              ext i j; exact hall i j
            obtain ⟨i, j, hij⟩ := hent
            refine ⟨Pi.single i 1, Pi.single j 1, ?_⟩
            have hval : (Pi.single i (1 : ZMod 2)) ⬝ᵥ (M' *ᵥ Pi.single j 1) = M' i j := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            rw [hval]
            rcases zmod2_eq_zero_or_one (M' i j) with h0 | h1
            · exact (hij h0).elim
            · exact h1
          obtain ⟨a₀, b₀, hab₀⟩ := hab
          have hM'x : M' *ᵥ x = 0 := by
            have hvx : (M *ᵥ x) ⬝ᵥ x = 1 := by rw [dotProduct_comm]; exact hx
            change (M + Matrix.vecMulVec (M *ᵥ x) (M *ᵥ x)) *ᵥ x = 0
            rw [Matrix.add_mulVec, vecMulVec_mulVec, hvx, one_smul]
            ext i; exact zmod2_add_self _
          have hM'eval : ∀ u w : V → ZMod 2,
              u ⬝ᵥ (M' *ᵥ w) = u ⬝ᵥ (M *ᵥ w) + (u ⬝ᵥ (M *ᵥ x)) * (w ⬝ᵥ (M *ᵥ x)) := by
            intro u w
            change u ⬝ᵥ ((M + Matrix.vecMulVec (M *ᵥ x) (M *ᵥ x)) *ᵥ w) = _
            rw [Matrix.add_mulVec, dotProduct_add, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
              dotProduct_comm (M *ᵥ x) w, mul_comm]
          let a : V → ZMod 2 := a₀ + (a₀ ⬝ᵥ (M *ᵥ x)) • x
          let b : V → ZMod 2 := b₀ + (b₀ ⬝ᵥ (M *ᵥ x)) • x
          have hax : a ⬝ᵥ (M *ᵥ x) = 0 := by
            simp only [a, add_dotProduct, smul_dotProduct, smul_eq_mul, hx, mul_one]
            exact zmod2_add_self _
          have hbx : b ⬝ᵥ (M *ᵥ x) = 0 := by
            simp only [b, add_dotProduct, smul_dotProduct, smul_eq_mul, hx, mul_one]
            exact zmod2_add_self _
          have haa : a ⬝ᵥ (M *ᵥ a) = 0 := by
            have := hM'quad a
            rw [hM'eval, hax, zero_mul, add_zero] at this
            exact this
          have hbb : b ⬝ᵥ (M *ᵥ b) = 0 := by
            have := hM'quad b
            rw [hM'eval, hbx, zero_mul, add_zero] at this
            exact this
          have hab1 : a ⬝ᵥ (M *ᵥ b) = 1 := by
            have h1 : a ⬝ᵥ (M' *ᵥ b) = a₀ ⬝ᵥ (M' *ᵥ b₀) := by
              have hMb : M' *ᵥ b = M' *ᵥ b₀ := by
                simp only [b, Matrix.mulVec_add, Matrix.mulVec_smul, hM'x, smul_zero, add_zero]
              rw [hMb]
              simp only [a, add_dotProduct, smul_dotProduct, smul_eq_mul]
              have hxMb : x ⬝ᵥ (M' *ᵥ b₀) = 0 := by
                rw [dotProduct_mulVec_comm hM'symm, hM'x, dotProduct_zero]
              rw [hxMb, mul_zero, add_zero]
            rw [hM'eval, hax, zero_mul, add_zero] at h1
            rw [h1, hab₀]
          let p : V → ZMod 2 := x + a
          have hp : p ⬝ᵥ (M *ᵥ p) = 1 := by
            rw [dotProduct_mulVec_self_eq_sum_diag hM]
            simp only [p, Pi.add_apply, add_mul, Finset.sum_add_distrib,
              ← dotProduct_mulVec_self_eq_sum_diag hM, hx, haa, add_zero]
          refine ⟨p, hp, Or.inr ?_⟩
          let N := M + Matrix.vecMulVec (M *ᵥ p) (M *ᵥ p)
          have hNsymm : N.IsSymm := by
            rw [Matrix.IsSymm, Matrix.transpose_add, hM]
            congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
          refine (exists_diag_eq_one_iff_exists_quad_eq_one hNsymm).mpr ⟨x + a + b, ?_⟩
          have hNeval : (x + a + b) ⬝ᵥ (N *ᵥ (x + a + b)) =
              (x + a + b) ⬝ᵥ (M *ᵥ (x + a + b)) +
                ((x + a + b) ⬝ᵥ (M *ᵥ p)) * ((x + a + b) ⬝ᵥ (M *ᵥ p)) := by
            change (x + a + b) ⬝ᵥ ((M + Matrix.vecMulVec (M *ᵥ p) (M *ᵥ p)) *ᵥ (x + a + b)) = _
            rw [Matrix.add_mulVec, dotProduct_add, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
              dotProduct_comm (M *ᵥ p), mul_comm]
          have hq : (x + a + b) ⬝ᵥ (M *ᵥ (x + a + b)) = 1 := by
            rw [dotProduct_mulVec_self_eq_sum_diag hM]
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib,
              ← dotProduct_mulVec_self_eq_sum_diag hM, hx, haa, hbb, add_zero]
          have horth : (x + a + b) ⬝ᵥ (M *ᵥ p) = 0 := by
            have hxa : x ⬝ᵥ (M *ᵥ a) = 0 := by
              rw [dotProduct_mulVec_comm hM]; exact hax
            have hba : b ⬝ᵥ (M *ᵥ a) = 1 := by
              rw [dotProduct_mulVec_comm hM]; exact hab1
            simp only [p, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hx, hax, hbx,
              hxa, haa, hba, add_zero, zero_add]
            exact zmod2_add_self 1
          rw [hNeval, hq, horth, zero_mul, add_zero]
      obtain ⟨p, hp, hM'nonAlt⟩ := hpivot
      let v := M *ᵥ p
      let M' := M + Matrix.vecMulVec v v
      have hM'lt : M'.rank < M.rank := rank_add_vecMulVec_lt hM hp
      have hM'symm : M'.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, hM]
        congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
      obtain ⟨L, hLlen, hLsum⟩ := ih M' (by omega) hM'symm hM'nonAlt
      refine ⟨v :: L, by simp; omega, ?_⟩
      simp only [List.map_cons, List.sum_cons, ← hLsum]
      ext i j
      simp only [M', Matrix.add_apply]
      have hz := zmod2_add_self (Matrix.vecMulVec v v i j)
      calc M i j = (Matrix.vecMulVec v v i j + Matrix.vecMulVec v v i j) + M i j := by
            rw [hz, zero_add]
        _ = Matrix.vecMulVec v v i j + (M i j + Matrix.vecMulVec v v i j) := by ring

/-- Convert a list of vectors over `ZMod 2` into a `Finset (Finset V)` whose outer-product sum
has the exact same entries, with cardinality at most `L.length`. -/
private lemma exists_finset_of_list_vecMulVec [Finite V] [DecidableEq V]
    (L : List (V → ZMod 2)) :
    ∃ S : Finset (Finset V), S.card ≤ L.length ∧
      ∀ u v : V,
        (∑ A ∈ S, (if u ∈ A then (1 : ZMod 2) else 0) * (if v ∈ A then 1 else 0)) =
          (L.map fun w ↦ Matrix.vecMulVec w w).sum u v := by
  classical
  have := Fintype.ofFinite V
  induction L with
  | nil =>
    refine ⟨∅, by simp, fun u v ↦ by simp⟩
  | cons w L ih =>
    obtain ⟨S, hScard, hS⟩ := ih
    let A : Finset V := Finset.univ.filter fun u ↦ w u = 1
    have hAw : ∀ u : V, (if u ∈ A then (1 : ZMod 2) else 0) = w u := by
      intro u
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (w u) with h | h <;> simp [h]
    by_cases hmem : A ∈ S
    · refine ⟨S.erase A, ?_, fun u v ↦ ?_⟩
      · have := Finset.card_erase_le (s := S) (a := A)
        simp; omega
      · rw [List.map_cons, List.sum_cons, Matrix.add_apply, ← hS u v, Matrix.vecMulVec_apply]
        have hsplit := Finset.add_sum_erase S
          (fun B ↦ (if u ∈ B then (1 : ZMod 2) else 0) * (if v ∈ B then 1 else 0)) hmem
        rw [← hsplit, hAw u, hAw v]
        have hz := zmod2_add_self (w u * w v)
        calc ∑ x ∈ S.erase A, (if u ∈ x then (1 : ZMod 2) else 0) * (if v ∈ x then 1 else 0)
            = (w u * w v + w u * w v) +
                ∑ x ∈ S.erase A,
                  (if u ∈ x then (1 : ZMod 2) else 0) * (if v ∈ x then 1 else 0) := by
              rw [hz, zero_add]
          _ = w u * w v + (w u * w v +
                ∑ x ∈ S.erase A,
                  (if u ∈ x then (1 : ZMod 2) else 0) * (if v ∈ x then 1 else 0)) := by ring
    · refine ⟨insert A S, ?_, fun u v ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hmem]; simp; omega
      · rw [Finset.sum_insert hmem, List.map_cons, List.sum_cons, Matrix.add_apply, ← hS u v,
          Matrix.vecMulVec_apply, hAw u, hAw v]

/-- If `M ∈ G.symmPattern (ZMod 2)` is either `0` or non-alternating, then `scNumber G ≤ M.rank`.
-/
theorem scNumber_le_rank_of_nonAlt [Fintype V] {G : SimpleGraph V} {M : Matrix V V (ZMod 2)}
    (hM : M ∈ G.symmPattern (ZMod 2)) (hnonAlt : M = 0 ∨ ∃ i : V, M i i = 1) :
    scNumber G ≤ M.rank := by
  classical
  have hsymm : M.IsSymm := ((SimpleGraph.mem_symmPattern_iff G (ZMod 2)).mp hM).1
  obtain ⟨L, hLlen, hLsum⟩ := exists_list_vecMulVec_of_isSymm_nonAlt M.rank M le_rfl hsymm hnonAlt
  obtain ⟨S, hScard, hS⟩ := exists_finset_of_list_vecMulVec L
  have hsys : IsSCSystem G S := by
    rw [isSCSystem_iff]
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have h1 : (scSystemGraph S).adjMatrix (ZMod 2) u v = M u v := by
        rw [scSystemGraph_adjMatrix_zmod2 S huv, hS u v, ← hLsum]
      have h2 : M u v = G.adjMatrix (ZMod 2) u v := by
        obtain ⟨d, hd⟩ := (mem_symmPattern_zmod2_iff G).mp hM
        rw [hd, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, add_zero]
      rw [h2] at h1
      simp only [SimpleGraph.adjMatrix_apply] at h1
      by_cases hL : (scSystemGraph S).Adj u v <;> by_cases hR : G.Adj u v
      · simp [hL, hR]
      · simp [hL, hR] at h1
      · simp [hL, hR] at h1
      · simp [hL, hR]
  exact (scNumber_le_card hsys).trans (hScard.trans hLlen)

/-- Upper bound $\mathbb{c}_2(G) \le mr(G, \mathbb{F}_2) + 1$ (`main.tex:181`). -/
theorem scNumber_le_minRank_add_one [Fintype V] (G : SimpleGraph V) :
    scNumber G ≤ G.minRank (ZMod 2) + 1 := by
  classical
  obtain ⟨M, hM, hMrank⟩ := SimpleGraph.exists_mem_symmPattern_rank_eq G (ZMod 2)
  by_cases hnonAlt : M = 0 ∨ ∃ i : V, M i i = 1
  · exact (scNumber_le_rank_of_nonAlt hM hnonAlt).trans (by omega)
  · push Not at hnonAlt
    obtain ⟨hMne, hMdiag⟩ := hnonAlt
    have hVne : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hMne (Subsingleton.elim M 0)
    let i₀ : V := Classical.arbitrary V
    let M₁ : Matrix V V (ZMod 2) := M + Matrix.diagonal (Pi.single i₀ 1)
    have hM₁mem : M₁ ∈ G.symmPattern (ZMod 2) := by
      obtain ⟨d, rfl⟩ := (mem_symmPattern_zmod2_iff G).mp hM
      refine (mem_symmPattern_zmod2_iff G).mpr ⟨d + Pi.single i₀ 1, ?_⟩
      simp [M₁, Matrix.diagonal_add, add_assoc]
    have hM₁diag : M₁ i₀ i₀ = 1 := by
      have h0 : M i₀ i₀ = 0 := by
        rcases zmod2_eq_zero_or_one (M i₀ i₀) with h0 | h1
        · exact h0
        · exact (hMdiag i₀ h1).elim
      simp [M₁, h0]
    have hdiag_eq : Matrix.diagonal (Pi.single i₀ (1 : ZMod 2)) =
        Matrix.vecMulVec (Pi.single i₀ 1) (Pi.single i₀ 1) := by
      ext i j
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · subst hi; subst hj; simp [Matrix.vecMulVec_apply]
      · subst hi; simp [Matrix.vecMulVec_apply, Ne.symm hj, hj]
      · subst hj; simp [Matrix.vecMulVec_apply, hi]
      · simp [Matrix.diagonal_apply, Matrix.vecMulVec_apply, hi, hj]
    have hrank_one : (Matrix.vecMulVec (Pi.single i₀ (1 : ZMod 2)) (Pi.single i₀ 1)).rank ≤ 1 :=
      rank_vecMulVec_le_one _ _
    have hrank₁ : M₁.rank ≤ M.rank + 1 := by
      have hM1eq : M₁ = M + Matrix.vecMulVec (Pi.single i₀ 1) (Pi.single i₀ 1) := by
        simp only [M₁, hdiag_eq]
      rw [hM1eq]
      exact (rank_add_le_rank_add_rank _ _).trans (by omega)
    calc scNumber G ≤ M₁.rank := scNumber_le_rank_of_nonAlt hM₁mem (Or.inr ⟨i₀, hM₁diag⟩)
      _ ≤ M.rank + 1 := hrank₁
      _ = G.minRank (ZMod 2) + 1 := by rw [hMrank]

/-- **Buchanan–Purcell–Rombach relation (`main.tex:181`)**: For every finite simple graph `G`,
$\mathbb{c}_2(G) = mr(G, \mathbb{F}_2)$ or $\mathbb{c}_2(G) = mr(G, \mathbb{F}_2) + 1$. -/
theorem scNumber_eq_minRank_or_minRank_add_one [Fintype V] (G : SimpleGraph V) :
    scNumber G = G.minRank (ZMod 2) ∨ scNumber G = G.minRank (ZMod 2) + 1 := by
  have h1 := minRank_le_scNumber G
  have h2 := scNumber_le_minRank_add_one G
  omega

end MinRankF2

/-! ### Wheel Graph $W_5$ (`main.tex:144-152`) -/

section WheelGraphW5

private lemma not_exists_two_pair_wheel4 :
    ∀ p0 p1 p2 p3 pn : Bool × Bool,
      ¬ (xor (p0.1 && p1.1) (p0.2 && p1.2) = true ∧
         xor (p1.1 && p2.1) (p1.2 && p2.2) = true ∧
         xor (p2.1 && p3.1) (p2.2 && p3.2) = true ∧
         xor (p3.1 && p0.1) (p3.2 && p0.2) = true ∧
         xor (p0.1 && p2.1) (p0.2 && p2.2) = false ∧
         xor (p1.1 && p3.1) (p1.2 && p3.2) = false ∧
         xor (pn.1 && p0.1) (pn.2 && p0.2) = true ∧
         xor (pn.1 && p1.1) (pn.2 && p1.2) = true ∧
         xor (pn.1 && p2.1) (pn.2 && p2.2) = true ∧
         xor (pn.1 && p3.1) (pn.2 && p3.2) = true) := by
  decide

private lemma not_isSCSystem_wheelGraph_four_of_card_le_two
    {S : Finset (Finset (Option (Fin 4)))} (hcard : S.card ≤ 2) :
    ¬ IsSCSystem (SimpleGraph.wheelGraph 4) S := by
  intro hS
  rw [isSCSystem_iff] at hS
  have hex : ∃ A B : Finset (Option (Fin 4)),
      SimpleGraph.wheelGraph 4 = subgraphCompl (subgraphCompl ⊥ (A : Set _)) (B : Set _) := by
    have h012 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · rw [Finset.card_eq_zero] at h0; subst h0
      exact ⟨∅, ∅, by rw [← hS]; simp⟩
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨A, ∅, by rw [← hS]; simp⟩
    · obtain ⟨A, B, hab, rfl⟩ := Finset.card_eq_two.mp h2
      refine ⟨A, B, ?_⟩
      rw [← hS, scSystemGraph_insert (by simp [hab]), scSystemGraph_singleton]
      exact subgraphCompl_comm ⊥ (SetLike.coe B) (SetLike.coe A)
  obtain ⟨A, B, hW⟩ := hex
  let c : Option (Fin 4) → Bool × Bool := fun u ↦ (decide (u ∈ A), decide (u ∈ B))
  have hadj_iff : ∀ u v : Option (Fin 4),
      (SimpleGraph.wheelGraph 4).Adj u v ↔
        u ≠ v ∧ xor ((c u).1 && (c v).1) ((c u).2 && (c v).2) = true := by
    intro u v
    rw [hW, subgraphCompl_adj, subgraphCompl_adj]
    by_cases huv : u = v
    · simp [huv]
    · simp only [c, huv, ne_eq, not_false_eq_true, true_and, SimpleGraph.bot_adj, Finset.mem_coe]
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
        by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
        simp [huA, hvA, huB, hvB]
  have hfalse_of_not : ∀ u v : Option (Fin 4), u ≠ v → ¬ (SimpleGraph.wheelGraph 4).Adj u v →
      xor ((c u).1 && (c v).1) ((c u).2 && (c v).2) = false := by
    intro u v huv hna
    cases hx : xor ((c u).1 && (c v).1) ((c u).2 && (c v).2)
    · rfl
    · exact (hna ((hadj_iff u v).mpr ⟨huv, hx⟩)).elim
  exact not_exists_two_pair_wheel4 (c (some 0)) (c (some 1)) (c (some 2)) (c (some 3)) (c none)
    ⟨((hadj_iff (some 0) (some 1)).mp (by decide)).2,
     ((hadj_iff (some 1) (some 2)).mp (by decide)).2,
     ((hadj_iff (some 2) (some 3)).mp (by decide)).2,
     ((hadj_iff (some 3) (some 0)).mp (by decide)).2,
     hfalse_of_not (some 0) (some 2) (by decide) (by decide),
     hfalse_of_not (some 1) (some 3) (by decide) (by decide),
     ((hadj_iff none (some 0)).mp (by decide)).2,
     ((hadj_iff none (some 1)).mp (by decide)).2,
     ((hadj_iff none (some 2)).mp (by decide)).2,
     ((hadj_iff none (some 3)).mp (by decide)).2⟩

/-- **Wheel graph $W_5$ (`main.tex:144-152`)**: The explicit 3-subset system
`{{some 0, some 1, some 2, some 3}, {some 1, none, some 3}, {some 0, none, some 2}}`
(matching `{{1,2,4,5}, {2,3,4}, {1,3,5}}` in `main.tex:152` with hub `3 = none` and rim
`1-2-5-4 = 0-1-2-3`) builds `SimpleGraph.wheelGraph 4`, and $\mathbb{c}_2(W_5) = 3$. -/
theorem scNumber_wheelGraph_four : scNumber (SimpleGraph.wheelGraph 4) = 3 := by
  let S : Finset (Finset (Option (Fin 4))) :=
    { {some 0, some 1, some 2, some 3},
      {some 1, none, some 3},
      {some 0, none, some 2} }
  have hsys : IsSCSystem (SimpleGraph.wheelGraph 4) S := by
    rw [isSCSystem_iff]
    ext u v
    rw [scSystemGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hle : scNumber (SimpleGraph.wheelGraph 4) ≤ 3 :=
    (scNumber_le_card hsys).trans (by decide)
  have hge : 3 ≤ scNumber (SimpleGraph.wheelGraph 4) := by
    rw [le_scNumber_iff]
    intro T hT
    by_contra hlt
    exact not_isSCSystem_wheelGraph_four_of_card_le_two (by omega) hT
  omega

/-- $W_5$ also illustrates the gap $\mathbb{c}_2(W_5) = 3 = mr(W_5, \mathbb{F}_2) + 1$
(`main.tex:181`), since $mr(W_5, \mathbb{F}_2) = 2$. -/
theorem minRank_wheelGraph_four_zmod2 : (SimpleGraph.wheelGraph 4).minRank (ZMod 2) = 2 := by
  have hge : 2 ≤ (SimpleGraph.wheelGraph 4).minRank (ZMod 2) := by
    have := scNumber_le_minRank_add_one (SimpleGraph.wheelGraph 4)
    rw [scNumber_wheelGraph_four] at this
    omega
  have hle : (SimpleGraph.wheelGraph 4).minRank (ZMod 2) ≤ 2 := by
    let A := (SimpleGraph.wheelGraph 4).adjMatrix (ZMod 2)
    have hAmem : A ∈ (SimpleGraph.wheelGraph 4).symmPattern (ZMod 2) :=
      SimpleGraph.adjMatrix_mem_symmPattern (SimpleGraph.wheelGraph 4) (ZMod 2)
    have hsub : LinearMap.range A.mulVecLin ≤
        Submodule.span (ZMod 2) ({A.col (some 0), A.col (some 1)} :
          Set (Option (Fin 4) → ZMod 2)) := by
      rintro _ ⟨x, rfl⟩
      have hmul : A *ᵥ x = ∑ j : Option (Fin 4), x j • A.col j := by
        ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm, Matrix.col_apply]
      change A *ᵥ x ∈ _
      rw [hmul]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      have hc0 : A.col (some 0) ∈ Submodule.span (ZMod 2)
          ({A.col (some 0), A.col (some 1)} : Set (Option (Fin 4) → ZMod 2)) :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hc1 : A.col (some 1) ∈ Submodule.span (ZMod 2)
          ({A.col (some 0), A.col (some 1)} : Set (Option (Fin 4) → ZMod 2)) :=
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      fin_cases j
      · have hnone : A.col none = A.col (some 0) + A.col (some 1) := by
          ext i; fin_cases i <;> decide
        rw [hnone]; exact Submodule.add_mem _ hc0 hc1
      · exact hc0
      · exact hc1
      · change A.col (some 2) ∈ _
        have hc2 : A.col (some 2) = A.col (some 0) := by ext i; fin_cases i <;> decide
        rw [hc2]; exact hc0
      · change A.col (some 3) ∈ _
        have hc3 : A.col (some 3) = A.col (some 1) := by ext i; fin_cases i <;> decide
        rw [hc3]; exact hc1
    have hrank : A.rank ≤ 2 := by
      calc A.rank = Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := rfl
        _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({A.col (some 0), A.col (some 1)} :
              Set (Option (Fin 4) → ZMod 2))) := Submodule.finrank_mono hsub
        _ ≤ 2 := by
          simpa using (finrank_span_le_card ({A.col (some 0), A.col (some 1)} :
            Set (Option (Fin 4) → ZMod 2))).trans (by
              rw [Set.toFinset_insert, Set.toFinset_singleton]
              exact Finset.card_insert_le _ _)
    exact (SimpleGraph.minRank_le hAmem).trans hrank
  omega

end WheelGraphW5

end Papers.arxiv_2308_13700
