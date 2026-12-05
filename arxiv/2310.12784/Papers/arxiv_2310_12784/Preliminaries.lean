module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhuang Xiong, "The nullity of the net Laplacian matrix of a signed graph", arXiv:2310.12784 (v1),
https://arxiv.org/abs/2310.12784v1. Original paper copyright (c) 2023 Zhuang Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.NetLaplacian.Basic
public import PaperLib.Combinatorics.SpectralGraph.NetLaplacian.Nullity
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Preliminaries for the Nullity of the Net Laplacian Matrix

Formalization of the Section 1 observations and Section 2 preliminaries of Zhuang Xiong,
*The nullity of the net Laplacian matrix of a signed graph*
(`Nullity_N_Signed_graph.tex`, `arXiv:2310.12784v1`), placed
inside `Papers.arxiv_2310_12784`.

## Main declarations

- **Characteristic polynomial coefficients & Section 1 observations**:
  - `netLapMatrix_charpoly_coeff`, `one_le_netLapNullity_of_nonempty`, `netLapNullity_neg_eq`
    (building on `SignedSimpleGraph.netLapNullity_eq_one_iff_coeff_one_ne_zero` and
    `SignedSimpleGraph.netLapNullity_eq_one_iff_sum_spanningTree_ne_zero` from
    `PaperLib.Combinatorics.SpectralGraph.NetLaplacian.Nullity`).
- **Component additivity & edgeless characterization**:
  - `netLapNullity_eq_sum_connectedComponent'` (and
    `SignedSimpleGraph.netLapNullity_eq_sum_of_partition`,
    `SignedSimpleGraph.netLapNullity_eq_sum_connectedComponent`),
    `netLapNullity_eq_card_iff_no_edges`.
- **Courant–Weyl inequalities**:
  - `courantWeyl_add_le`, `courantWeyl_le_add`.
- **Edge-deletion interlacing & nullity bounds**:
  - `netLapEigenvalues_interlacing_of_edgeSign_eq_one`,
    `netLapEigenvalues_interlacing_of_edgeSign_eq_neg_one`,
    `netLapNullity_deleteEdges_singleton_bounds`,
    `netLapNullity_deleteEdges_singleton_le`.

## Source correspondence

Corresponds to Sections 1–2 of `Nullity_N_Signed_graph.tex` (`arXiv:2310.12784v1`):
- `\label{tho:cof}` & Section 1 observations: `netLapMatrix_charpoly_coeff`,
  `one_le_netLapNullity_of_nonempty`,
  `SignedSimpleGraph.netLapNullity_eq_one_iff_coeff_one_ne_zero`,
  `SignedSimpleGraph.netLapNullity_eq_one_iff_sum_spanningTree_ne_zero`,
  `netLapNullity_neg_eq`.
- `\label{lem:empty}`: `netLapNullity_eq_sum_connectedComponent'`,
  `SignedSimpleGraph.netLapNullity_eq_sum_of_partition`,
  `SignedSimpleGraph.netLapNullity_eq_sum_connectedComponent`,
  `netLapNullity_eq_card_iff_no_edges`.
- `\label{lem:Coutant_Wel}`: `courantWeyl_add_le`, `courantWeyl_le_add`.
- `\label{lem:interlacing}`: `netLapEigenvalues_interlacing_of_edgeSign_eq_one`,
  `netLapEigenvalues_interlacing_of_edgeSign_eq_neg_one`.
- `\label{col:nulltiy}`: `netLapNullity_deleteEdges_singleton_bounds`,
  `netLapNullity_deleteEdges_singleton_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2310_12784

/-! ### 1. Characteristic Polynomial Coefficients, Section 1 Observations, and Lemma 2.1 -/

section CharpolyAndBasic

/-- Spanning-forest expansion for the `k`-th coefficient of `(Γ.netLapMatrix R).charpoly` over
any commutative ring `R`. -/
theorem netLapMatrix_charpoly_coeff {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (Γ : SignedSimpleGraph V) (k : ℕ) :
    (Γ.netLapMatrix R).charpoly.coeff k =
      (-1 : R) ^ (Fintype.card V - k) *
        ∑ F : Γ.toSimpleGraph.SpanningForest k,
          (F.componentSizeProd : R) *
            (Γ.edgeSetSign F.toSimpleGraph.edgeFinsetClassical : R) :=
  Γ.coeff_charpoly_netLapMatrix k

/-- Every finite signed graph on a nonempty vertex set has net Laplacian nullity at least `1`. -/
theorem one_le_netLapNullity_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (Γ : SignedSimpleGraph V) : 1 ≤ Γ.netLapNullity :=
  Γ.one_le_netLapNullity

/-- Reversing the sign of every edge preserves the net Laplacian nullity: `η(-Γ) = η(Γ)`. -/
theorem netLapNullity_neg_eq {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V) :
    (-Γ).netLapNullity = Γ.netLapNullity :=
  Γ.netLapNullity_neg

/-- Connected-component additivity of net Laplacian nullity: `η(Γ)` equals the sum of the
nullities of the signed subgraphs induced on the connected components of `Γ.toSimpleGraph`. -/
theorem netLapNullity_eq_sum_connectedComponent' {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) [Fintype Γ.toSimpleGraph.ConnectedComponent]
    [∀ c : Γ.toSimpleGraph.ConnectedComponent, Fintype c.supp] :
    Γ.netLapNullity =
      ∑ c : Γ.toSimpleGraph.ConnectedComponent, (Γ.induce c.supp).netLapNullity :=
  Γ.netLapNullity_eq_sum_connectedComponent

/-- A finite signed graph has net Laplacian nullity `|V|` if and only if it has no edges. -/
theorem netLapNullity_eq_card_iff_no_edges {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V) :
    Γ.netLapNullity = Fintype.card V ↔ Γ.toSimpleGraph.edgeSet = ∅ := by
  rw [Γ.netLapNullity_eq_card_iff_toSimpleGraph_eq_bot, SimpleGraph.edgeSet_eq_empty]

end CharpolyAndBasic

/-! ### 2. Courant–Weyl Inequalities -/

section CourantWeyl

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}

/-- **Courant–Weyl inequality (upper bound)**: for `n × n` Hermitian matrices `A, B` and
`0 ≤ j ≤ i < n`, `λᵢ(A + B) ≤ λⱼ(A) + λ_{i - j}(B)` in zero-based decreasing order. -/
theorem courantWeyl_add_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card ι)} (hji : j ≤ i) :
    (hA.add hB).eigenvalues₀ i ≤
      hA.eigenvalues₀ j + hB.eigenvalues₀ ⟨(i : ℕ) - j, by omega⟩ :=
  hA.eigenvalues₀_add_le hB (by
    dsimp only
    have hji' : (j : ℕ) ≤ (i : ℕ) := hji
    omega)

/-- **Courant–Weyl inequality (lower bound)**: for `n × n` Hermitian matrices `A, B` and
`0 ≤ i ≤ j < n`, `λⱼ(A) + λ_{i + n - 1 - j}(B) ≤ λᵢ(A + B)` in zero-based decreasing order. -/
theorem courantWeyl_le_add (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card ι)} (hij : i ≤ j) :
    hA.eigenvalues₀ j + hB.eigenvalues₀ ⟨(i : ℕ) + Fintype.card ι - 1 - j, by omega⟩ ≤
      (hA.add hB).eigenvalues₀ i :=
  hA.le_eigenvalues₀_add hB (by
    dsimp only
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    have hjlt : (j : ℕ) < Fintype.card ι := j.isLt
    omega)

end CourantWeyl

/-! ### 3. Edge-Deletion Interlacing and Nullity Bounds -/

section Interlacing

private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) (h : M = N) :
    hM.eigenvalues₀ = hN.eigenvalues₀ := by
  subst h; rfl

private lemma netLapMatrix_eq_add_allPos_fromEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) {u v : V} (huv : u ≠ v) (hpos : Γ.edgeSign s(u, v) = 1) :
    Γ.netLapMatrix ℝ =
      (Γ.deleteEdges {s(u, v)}).netLapMatrix ℝ +
        (SignedSimpleGraph.allPos
          (SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V)))).netLapMatrix ℝ := by
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  have hedge : ∀ a : Sym2 V,
      (Γ.deleteEdges {s(u, v)}).edgeSign a + (SignedSimpleGraph.allPos G).edgeSign a =
        Γ.edgeSign a := by
    intro a
    rw [SignedSimpleGraph.edgeSign_allPos]
    have hG_edge : a ∈ G.edgeSet ↔ a = s(u, v) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨And.left, fun ha ↦ ⟨ha, ?_⟩⟩
      rw [ha]
      simpa using huv
    by_cases ha : a = s(u, v)
    · have hnot : a ∉ (Γ.deleteEdges {s(u, v)}).toSimpleGraph.edgeSet := by
        rw [SignedSimpleGraph.toSimpleGraph_deleteEdges, SimpleGraph.edgeSet_deleteEdges]
        simp [ha]
      rw [SignedSimpleGraph.edgeSign_eq_zero_iff.mpr hnot, zero_add]
      split_ifs with hm
      · rw [ha, hpos]
      · exact False.elim (hm (hG_edge.mpr ha))
    · rw [SignedSimpleGraph.edgeSign_deleteEdges_of_notMem (by simpa using ha)]
      split_ifs with hm
      · exact False.elim (ha (hG_edge.mp hm))
      · rw [add_zero]
  have hadj : ∀ x y : V,
      (Γ.deleteEdges {s(u, v)}).adjSign x y + (SignedSimpleGraph.allPos G).adjSign x y =
        Γ.adjSign x y :=
    fun x y ↦ hedge s(x, y)
  have hdeg : ∀ x : V,
      (Γ.deleteEdges {s(u, v)}).netDegree x + (SignedSimpleGraph.allPos G).netDegree x =
        Γ.netDegree x := by
    intro x
    simp_rw [SignedSimpleGraph.netDegree_eq_sum_adjSign, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hadj k x
  ext a b
  rw [Matrix.add_apply]
  by_cases hab : a = b
  · subst hab
    rw [SignedSimpleGraph.netLapMatrix_apply_self, SignedSimpleGraph.netLapMatrix_apply_self,
      SignedSimpleGraph.netLapMatrix_apply_self, ← Int.cast_add,
      show (Γ.deleteEdges {s(u, v)}).netDegree a + (SignedSimpleGraph.allPos G).netDegree a =
        Γ.netDegree a from hdeg a]
  · simp only [SignedSimpleGraph.netLapMatrix_apply_of_ne _ ℝ hab]
    have hcast := congrArg (Int.cast (R := ℝ)) (hadj a b)
    push_cast at hcast
    linarith

private lemma allPos_fromEdgeSet_netLapMatrix_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) [DecidableRel (SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))).Adj] :
    (SignedSimpleGraph.allPos
        (SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V)))).netLapMatrix ℝ =
      (SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))).lapMatrix ℝ := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  rw [(SignedSimpleGraph.allPos G).netLapMatrix_eq_sub_lapMatrix ℝ]
  have h1 : (SignedSimpleGraph.allPos G).pos.lapMatrix ℝ = G.lapMatrix ℝ := by congr 1
  have h2 : (SignedSimpleGraph.allPos G).neg.lapMatrix ℝ = 0 := by
    have hbot : (SignedSimpleGraph.allPos G).neg.lapMatrix ℝ =
        (⊥ : SimpleGraph V).lapMatrix ℝ := by congr 1
    rw [hbot, SimpleGraph.lapMatrix_bot]
  rw [h1, h2, sub_zero]

private lemma allPos_fromEdgeSet_netLapMatrix_eq_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    (SignedSimpleGraph.allPos
        (SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V)))).netLapMatrix ℝ =
      Matrix.vecMulVec (Pi.single u (1 : ℝ) - Pi.single v 1)
        (Pi.single u (1 : ℝ) - Pi.single v 1) := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  let w : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
  have hadj : ∀ x y : V,
      (SignedSimpleGraph.allPos G).adjSign x y =
        if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0 := by
    intro x y
    rw [SignedSimpleGraph.adjSign_def, SignedSimpleGraph.edgeSign_allPos]
    have hmem : s(x, y) ∈ G.edgeSet ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    by_cases hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  have hw_val : ∀ x : V, w x =
      (if x = u then (1 : ℝ) else 0) - (if x = v then (1 : ℝ) else 0) := by
    intro x
    simp [w, Pi.single_apply, eq_comm]
  ext a b
  change (SignedSimpleGraph.allPos G).netLapMatrix ℝ a b = w a * w b
  rw [hw_val a, hw_val b]
  by_cases hab : a = b
  · subst hab
    rw [SignedSimpleGraph.netLapMatrix_apply_self, SignedSimpleGraph.netDegree_eq_sum_adjSign,
      Int.cast_sum]
    simp_rw [hadj]
    by_cases hau : a = u
    · subst hau
      simp [huv]
    · by_cases hav : a = v
      · subst hav
        simp [huv.symm]
      · simp [hau, hav]
  · rw [SignedSimpleGraph.netLapMatrix_apply_of_ne _ ℝ hab]
    have hsign := congrArg (Int.cast (R := ℝ)) (hadj a b)
    push_cast at hsign
    rw [hsign]
    by_cases hau : a = u <;> by_cases hav : a = v <;>
      by_cases hbu : b = u <;> by_cases hbv : b = v <;>
      simp_all [huv.symm]

/-- **Eigenvalue interlacing for deletion of a positive edge**: if `e` is a positive edge of `Γ`,
then the sorted net Laplacian eigenvalues `λ` of `Γ` and `μ` of `Γ - e` interlace as
`λ₁ ≥ μ₁ ≥ λ₂ ≥ μ₂ ≥ ⋯ ≥ λₙ ≥ μₙ`. -/
theorem netLapEigenvalues_interlacing_of_edgeSign_eq_one {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) {e : Sym2 V} (he : e ∈ Γ.toSimpleGraph.edgeSet)
    (hpos : Γ.edgeSign e = 1) :
    (∀ i : Fin (Fintype.card V), (Γ.deleteEdges {e}).netLapEigenvalues i ≤ Γ.netLapEigenvalues i) ∧
      (∀ {i j : Fin (Fintype.card V)}, (i : ℕ) + 1 = j →
        Γ.netLapEigenvalues j ≤ (Γ.deleteEdges {e}).netLapEigenvalues i) := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have hadj_uv : Γ.toSimpleGraph.Adj u v := by simpa using he
  have huv : u ≠ v := hadj_uv.ne
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  let Kuv : SignedSimpleGraph V := SignedSimpleGraph.allPos G
  let A : Matrix V V ℝ := (Γ.deleteEdges {s(u, v)}).netLapMatrix ℝ
  let B : Matrix V V ℝ := Kuv.netLapMatrix ℝ
  have hA : A.IsHermitian := (Γ.deleteEdges {s(u, v)}).isHermitian_netLapMatrix ℝ
  have hB_lap : B = G.lapMatrix ℝ := allPos_fromEdgeSet_netLapMatrix_eq_lapMatrix u v
  have hB_psd : B.PosSemidef := by
    rw [hB_lap]
    exact SimpleGraph.posSemidef_lapMatrix ℝ G
  have hB : B.IsHermitian := hB_psd.isHermitian
  have hB_rank : B.rank ≤ 1 := by
    rw [show B = Matrix.vecMulVec (Pi.single u (1 : ℝ) - Pi.single v 1)
        (Pi.single u (1 : ℝ) - Pi.single v 1) from
      allPos_fromEdgeSet_netLapMatrix_eq_vecMulVec huv]
    exact Matrix.rank_vecMulVec_le _ _
  have hB_eig_zero : ∀ k : Fin (Fintype.card V), 1 ≤ (k : ℕ) → hB.eigenvalues₀ k = 0 :=
    fun k hk ↦ hB_psd.eigenvalues₀_eq_zero_of_rank_le hB_rank k hk
  have hsum : Γ.netLapMatrix ℝ = A + B :=
    netLapMatrix_eq_add_allPos_fromEdgeSet Γ huv hpos
  have hΓ_eig : ∀ k : Fin (Fintype.card V),
      Γ.netLapEigenvalues k = (hA.add hB).eigenvalues₀ k := fun k ↦ by
    rw [SignedSimpleGraph.netLapEigenvalues_eq]
    exact congrFun (eigenvalues₀_congr (Γ.isHermitian_netLapMatrix ℝ) (hA.add hB) hsum) k
  have hdel_eig : ∀ k : Fin (Fintype.card V),
      (Γ.deleteEdges {s(u, v)}).netLapEigenvalues k = hA.eigenvalues₀ k := fun k ↦ by
    rw [SignedSimpleGraph.netLapEigenvalues_eq]
  refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
  · rw [hdel_eig i, hΓ_eig i]
    have hweyl := courantWeyl_le_add hA hB (le_refl i)
    have hlast : hB.eigenvalues₀ ⟨(i : ℕ) + Fintype.card V - 1 - i, by omega⟩ = 0 :=
      hB_eig_zero _ (by dsimp only; omega)
    linarith
  · rw [hΓ_eig j, hdel_eig i]
    have hweyl := courantWeyl_add_le hA hB (i := j) (j := i) (by omega)
    have hone : hB.eigenvalues₀ ⟨(j : ℕ) - i, by omega⟩ = 0 :=
      hB_eig_zero _ (by dsimp only; omega)
    linarith

/-- **Eigenvalue interlacing for deletion of a negative edge**: if `e` is a negative edge of `Γ`,
then the sorted net Laplacian eigenvalues `λ` of `Γ` and `μ` of `Γ - e` interlace as
`μ₁ ≥ λ₁ ≥ μ₂ ≥ λ₂ ≥ ⋯ ≥ μₙ ≥ λₙ`. -/
theorem netLapEigenvalues_interlacing_of_edgeSign_eq_neg_one {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) {e : Sym2 V} (he : e ∈ Γ.toSimpleGraph.edgeSet)
    (hneg : Γ.edgeSign e = -1) :
    (∀ i : Fin (Fintype.card V), Γ.netLapEigenvalues i ≤ (Γ.deleteEdges {e}).netLapEigenvalues i) ∧
      (∀ {i j : Fin (Fintype.card V)}, (i : ℕ) + 1 = j →
        (Γ.deleteEdges {e}).netLapEigenvalues j ≤ Γ.netLapEigenvalues i) := by
  have he' : e ∈ (-Γ).toSimpleGraph.edgeSet := by simpa using he
  have hpos' : (-Γ).edgeSign e = 1 := by
    rw [SignedSimpleGraph.edgeSign_neg, hneg]; norm_num
  obtain ⟨h₁, h₂⟩ := netLapEigenvalues_interlacing_of_edgeSign_eq_one (-Γ) he' hpos'
  refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
  · have hi := h₁ (Fin.rev i)
    rw [← SignedSimpleGraph.neg_deleteEdges_eq, SignedSimpleGraph.netLapEigenvalues_neg,
      SignedSimpleGraph.netLapEigenvalues_neg, Fin.rev_rev] at hi
    linarith
  · have hrev : (Fin.rev j : ℕ) + 1 = (Fin.rev i : ℕ) := by
      simp only [Fin.val_rev]
      omega
    have hj := h₂ hrev
    rw [← SignedSimpleGraph.neg_deleteEdges_eq, SignedSimpleGraph.netLapEigenvalues_neg,
      SignedSimpleGraph.netLapEigenvalues_neg, Fin.rev_rev, Fin.rev_rev] at hj
    linarith

private lemma card_filter_eq_zero_bounds_of_interlacing {n : ℕ} {f g : Fin n → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (h1 : ∀ i : Fin n, g i ≤ f i) (h2 : ∀ {i j : Fin n}, (i : ℕ) + 1 = j → f j ≤ g i) :
    (Finset.univ.filter fun i : Fin n ↦ f i = 0).card - 1 ≤
        (Finset.univ.filter fun i : Fin n ↦ g i = 0).card ∧
      (Finset.univ.filter fun i : Fin n ↦ g i = 0).card ≤
        (Finset.univ.filter fun i : Fin n ↦ f i = 0).card + 1 := by
  let Sf : Finset (Fin n) := Finset.univ.filter fun i ↦ f i = 0
  let Sg : Finset (Fin n) := Finset.univ.filter fun i ↦ g i = 0
  have hSf_le : Sf.card ≤ Sg.card + 1 := by
    by_cases hne : Sf.Nonempty
    · obtain ⟨i₀, hi₀_eq⟩ : ∃ i₀ : Fin n, i₀ = Sf.min' hne := ⟨_, rfl⟩
      have hi₀_mem : i₀ ∈ Sf := hi₀_eq ▸ Finset.min'_mem Sf hne
      have hi₀_f : f i₀ = 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hi₀_min : ∀ k ∈ Sf, i₀ ≤ k := fun k hk ↦ hi₀_eq ▸ Finset.min'_le Sf k hk
      have hinj : (Sf.erase i₀).card ≤ Sg.card := by
        refine Finset.card_le_card_of_injOn
          (fun j ↦ ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
          (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        · obtain ⟨hne_j, hj_mem⟩ := Finset.mem_erase.mp hj
          have hj_f : f j = 0 := (Finset.mem_filter.mp hj_mem).2
          have hi₀_lt : i₀ < j := lt_of_le_of_ne (hi₀_min j hj_mem) hne_j.symm
          have hi₀_lt' : (i₀ : ℕ) < (j : ℕ) := hi₀_lt
          let j' : Fin n := ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
          have hj'_succ : (j' : ℕ) + 1 = j := by dsimp [j']; omega
          have hge : 0 ≤ g j' := hj_f ▸ h2 hj'_succ
          have hle : g j' ≤ 0 := by
            have hi₀_le : i₀ ≤ j' := Fin.le_def.mpr (by dsimp [j']; omega)
            exact (hg hi₀_le).trans ((h1 i₀).trans hi₀_f.le)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hle hge⟩)
        · obtain ⟨hne₁, hj₁_mem⟩ := Finset.mem_erase.mp hj₁
          obtain ⟨hne₂, hj₂_mem⟩ := Finset.mem_erase.mp hj₂
          have hlt₁ : (i₀ : ℕ) < (j₁ : ℕ) :=
            Fin.lt_def.mp (lt_of_le_of_ne (hi₀_min j₁ hj₁_mem) hne₁.symm)
          have hlt₂ : (i₀ : ℕ) < (j₂ : ℕ) :=
            Fin.lt_def.mp (lt_of_le_of_ne (hi₀_min j₂ hj₂_mem) hne₂.symm)
          have hval := congrArg Fin.val heq
          dsimp at hval
          exact Fin.ext (by omega)
      have hcard_erase := Finset.card_erase_add_one hi₀_mem
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hSg_le : Sg.card ≤ Sf.card + 1 := by
    by_cases hne : Sg.Nonempty
    · obtain ⟨i₁, hi₁_eq⟩ : ∃ i₁ : Fin n, i₁ = Sg.max' hne := ⟨_, rfl⟩
      have hi₁_mem : i₁ ∈ Sg := hi₁_eq ▸ Finset.max'_mem Sg hne
      have hi₁_g : g i₁ = 0 := (Finset.mem_filter.mp hi₁_mem).2
      have hi₁_max : ∀ k ∈ Sg, k ≤ i₁ := fun k hk ↦ hi₁_eq ▸ Finset.le_max' Sg k hk
      have hinj : (Sg.erase i₁).card ≤ Sf.card := by
        refine Finset.card_le_card_of_injOn
          (fun j ↦ if h : (j : ℕ) + 1 < n then ⟨(j : ℕ) + 1, h⟩ else j)
          (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        · obtain ⟨hne_j, hj_mem⟩ := Finset.mem_erase.mp hj
          have hj_g : g j = 0 := (Finset.mem_filter.mp hj_mem).2
          have hj_lt : j < i₁ := lt_of_le_of_ne (hi₁_max j hj_mem) hne_j
          have hj_lt' : (j : ℕ) < (i₁ : ℕ) := hj_lt
          have hj1_lt : (j : ℕ) + 1 < n := lt_of_le_of_lt hj_lt' i₁.isLt
          let j'' : Fin n := ⟨(j : ℕ) + 1, hj1_lt⟩
          have hj_succ : (j : ℕ) + 1 = j'' := rfl
          have hle : f j'' ≤ 0 := (h2 hj_succ).trans hj_g.le
          have hge : 0 ≤ f j'' := by
            have hj''_le : j'' ≤ i₁ := Fin.le_def.mpr (by dsimp [j'']; omega)
            exact hi₁_g.symm.le.trans (h1 i₁) |>.trans (hf hj''_le)
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          simpa [hj1_lt] using le_antisymm hle hge
        · obtain ⟨hne₁, hj₁_mem⟩ := Finset.mem_erase.mp hj₁
          obtain ⟨hne₂, hj₂_mem⟩ := Finset.mem_erase.mp hj₂
          have hlt₁ : (j₁ : ℕ) + 1 < n :=
            lt_of_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne (hi₁_max j₁ hj₁_mem) hne₁)) i₁.isLt
          have hlt₂ : (j₂ : ℕ) + 1 < n :=
            lt_of_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne (hi₁_max j₂ hj₂_mem) hne₂)) i₁.isLt
          have hval := congrArg Fin.val heq
          simp only [hlt₁, ↓reduceDIte, hlt₂] at hval
          exact Fin.ext (by omega)
      have hcard_erase := Finset.card_erase_add_one hi₁_mem
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  dsimp [Sf, Sg] at hSf_le hSg_le
  exact ⟨by omega, hSg_le⟩

/-- **Edge-deletion nullity bounds**: deleting a single pair `e : Sym2 V` changes the net Laplacian
nullity by at most `1`: `η(Γ) - 1 ≤ η(Γ - e) ≤ η(Γ) + 1`. -/
theorem netLapNullity_deleteEdges_singleton_bounds {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) (e : Sym2 V) :
    Γ.netLapNullity - 1 ≤ (Γ.deleteEdges {e}).netLapNullity ∧
      (Γ.deleteEdges {e}).netLapNullity ≤ Γ.netLapNullity + 1 := by
  classical
  by_cases he : e ∈ Γ.toSimpleGraph.edgeSet
  · have hΓ_card : Γ.netLapNullity =
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ Γ.netLapEigenvalues i = 0).card := by
      rw [Γ.netLapNullity_eq_card_eigenvalues₀_eq_zero, Fintype.card_subtype]
    have hdel_card : (Γ.deleteEdges {e}).netLapNullity =
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          (Γ.deleteEdges {e}).netLapEigenvalues i = 0).card := by
      rw [(Γ.deleteEdges {e}).netLapNullity_eq_card_eigenvalues₀_eq_zero, Fintype.card_subtype]
    rw [hΓ_card, hdel_card]
    rcases Γ.edgeSign_mem_edgeSet he with hpos | hneg
    · obtain ⟨h1, h2⟩ := netLapEigenvalues_interlacing_of_edgeSign_eq_one Γ he hpos
      exact card_filter_eq_zero_bounds_of_interlacing
        Γ.netLapEigenvalues_antitone (Γ.deleteEdges {e}).netLapEigenvalues_antitone h1 h2
    · obtain ⟨h1, h2⟩ := netLapEigenvalues_interlacing_of_edgeSign_eq_neg_one Γ he hneg
      have hb := card_filter_eq_zero_bounds_of_interlacing
        (Γ.deleteEdges {e}).netLapEigenvalues_antitone Γ.netLapEigenvalues_antitone h1 h2
      omega
  · have hpos_not : e ∉ Γ.pos.edgeSet :=
      fun hp ↦ he (SimpleGraph.edgeSet_mono Γ.pos_le_toSimpleGraph hp)
    have hneg_not : e ∉ Γ.neg.edgeSet :=
      fun hn ↦ he (SimpleGraph.edgeSet_mono Γ.neg_le_toSimpleGraph hn)
    have hdel_eq : Γ.deleteEdges {e} = Γ := SignedSimpleGraph.ext
      (by rw [SignedSimpleGraph.pos_deleteEdges, SimpleGraph.deleteEdges_eq_self]
          simpa using hpos_not)
      (by rw [SignedSimpleGraph.neg_deleteEdges, SimpleGraph.deleteEdges_eq_self]
          simpa using hneg_not)
    rw [hdel_eq]
    omega

/-- Deleting a single pair `e : Sym2 V` decreases the net Laplacian nullity by at most `1`:
`η(Γ) ≤ η(Γ - e) + 1`. -/
theorem netLapNullity_deleteEdges_singleton_le {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) (e : Sym2 V) :
    Γ.netLapNullity ≤ (Γ.deleteEdges {e}).netLapNullity + 1 := by
  have h := (netLapNullity_deleteEdges_singleton_bounds Γ e).1
  omega

end Interlacing

end Papers.arxiv_2310_12784
