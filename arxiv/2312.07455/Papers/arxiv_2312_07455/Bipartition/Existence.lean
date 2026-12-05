module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07455.Bipartition.Network

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Inductive Core Existence for Functional Hierarchical Tensors

Formalization of the inductive core existence theorem (converse to
`rank_bipartitionUnfold_contractTensor_le`) from Section 2.2 of Xun Tang and Lexing Ying,
*Solving high-dimensional Fokker-Planck equation with functional hierarchical tensor*: any
coefficient tensor `C` whose non-root dyadic bipartition unfoldings satisfy `rank ≤ r l k` is
exact-realized by a `HierarchicalTensorNetwork L n r`.

## Main declarations

* `Papers.arxiv_2312_07455.exists_hierarchicalTensorNetwork_of_rank_le`:
  inductive core construction realizing any low-unfolding-rank tensor `C` as
  `htn.contractTensor`.

## Source correspondence

* Section 2.2 (`main.tex` line 242): `exists_hierarchicalTensorNetwork_of_rank_le`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2312_07455

private lemma sum_fin_lt_eq {r m : ℕ} (hm : m ≤ r) (f : Fin m → ℝ) :
    (∑ θ : Fin r, if h : θ.1 < m then f ⟨θ.1, h⟩ else 0) = ∑ q : Fin m, f q := by
  have h1 :
      (∑ θ : Fin r, if h : θ.1 < m then f ⟨θ.1, h⟩ else 0) =
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin r ↦ θ.1 < m),
          if h : θ.1 < m then f ⟨θ.1, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases h : θ.1 < m <;> simp [h]
  rw [h1]
  refine (Finset.sum_bij (i := fun q _ ↦ ⟨q.1, lt_of_lt_of_le q.2 hm⟩)
    (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩) ?_ ?_ ?_).symm
  · intro a _ b _ hab; exact Fin.ext (by simpa using hab)
  · intro θ hθ
    exact ⟨⟨θ.1, (Finset.mem_filter.mp hθ).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro q _; dsimp; simp [q.2]

private lemma exists_factorization_from_basis {α β γ : Type*}
    [Finite α] [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (A : Matrix α γ ℝ) {r : ℕ} (hr : M.rank ≤ r)
    (hsub : LinearMap.range M.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    ∃ (G : γ → Fin r → ℝ) (V : Fin r → β → ℝ),
      let U : α → Fin r → ℝ := fun i θ ↦ ∑ g : γ, A i g * G g θ
      (∀ θ : Fin r, M.rank ≤ θ.1 → (∀ i, U i θ = 0) ∧ (∀ j, V θ j = 0)) ∧
      LinearIndependent ℝ (fun q : Fin M.rank ↦ fun i ↦ U i ⟨q.1, lt_of_lt_of_le q.2 hr⟩) ∧
      (∀ i j, M i j = ∑ θ : Fin r, U i θ * V θ j) := by
  classical
  let _ := Fintype.ofFinite α
  let B := Module.finBasis ℝ (LinearMap.range M.mulVecLin)
  have hcol (q : Fin M.rank) : ∃ g₀ : γ → ℝ, A *ᵥ g₀ = (B q).1 := hsub (B q).2
  choose g₀ hg₀ using hcol
  let G : γ → Fin r → ℝ := fun g θ ↦ if h : θ.1 < M.rank then g₀ ⟨θ.1, h⟩ g else 0
  let V : Fin r → β → ℝ := fun θ j ↦
    if h : θ.1 < M.rank then
      B.repr ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ ⟨θ.1, h⟩
    else 0
  refine ⟨G, V, ?_, ?_, ?_⟩
  · intro θ hθ
    have hnot : ¬ (θ.1 < M.rank) := by omega
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [G, dite_eq_right hnot]
    · simp [V, dite_eq_right hnot]
  · have hlin : LinearIndependent ℝ (fun q : Fin M.rank ↦ (B q).1) :=
      B.linearIndependent.map' (Submodule.subtype _)
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun q : Fin M.rank ↦ fun i ↦ ∑ g : γ, A i g * G g ⟨q.1, lt_of_lt_of_le q.2 hr⟩) =
        fun q : Fin M.rank ↦ (B q).1 := by
      ext q i
      have hq := congrFun (hg₀ q) i
      simpa [G, dite_eq_left q.2, Matrix.mulVec, dotProduct] using hq
    rwa [heq]
  · intro i j
    let y : LinearMap.range M.mulVecLin := ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have hrepr : (∑ q : Fin M.rank, (B.repr y q) * (B q).1 i) = y.1 i := by
      have hs := congrArg Subtype.val (B.sum_repr y)
      have hsi := congrFun hs i
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul] at hsi
      exact hsi
    have hmul : y.1 i = M i j := by
      simp [y, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hmul, ← hrepr]
    have hmul_q (q : Fin M.rank) : (B q).1 i = ∑ g : γ, A i g * g₀ q g := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun (hg₀ q) i).symm
    have hlhs :
        (∑ q : Fin M.rank, (B.repr y q) * (B q).1 i) =
          ∑ q : Fin M.rank, (∑ g : γ, A i g * g₀ q g) * (B.repr y q) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hmul_q q, mul_comm]
    rw [hlhs, ← sum_fin_lt_eq hr]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases h : θ.1 < M.rank
    · simp only [G, V, dite_eq_left h]; rfl
    · simp [G, V, dite_eq_right h]

private lemma matrix_mul_factor_of_subtrees {d n r_a r_b rk_a : ℕ}
    {p a b : Finset (Fin d)} (hp : p = a ∪ b) (hdisj : Disjoint a b)
    (C : (Fin d → Fin n) → ℝ)
    (U_a : (a → Fin n) → Fin r_a → ℝ) (V_a : Fin r_a → ((aᶜ : Finset (Fin d)) → Fin n) → ℝ)
    (hrk : rk_a ≤ r_a) (hV_zero : ∀ α : Fin r_a, rk_a ≤ α.1 → ∀ v, V_a α v = 0)
    (hlin_a : LinearIndependent ℝ
      (fun α : Fin rk_a ↦ fun u ↦ U_a u ⟨α.1, lt_of_lt_of_le α.2 hrk⟩))
    (hfac_a : ∀ I, C I = ∑ α : Fin r_a, U_a (subvec a I) α * V_a α (subvec aᶜ I))
    (U_b : (b → Fin n) → Fin r_b → ℝ) (V_b : Fin r_b → ((bᶜ : Finset (Fin d)) → Fin n) → ℝ)
    (hfac_b : ∀ I, C I = ∑ β : Fin r_b, U_b (subvec b I) β * V_b β (subvec bᶜ I)) :
    let subL : (p → Fin n) → (a → Fin n) :=
      fun ip j ↦ ip ⟨j.1, hp ▸ Finset.mem_union_left b j.2⟩
    let subR : (p → Fin n) → (b → Fin n) :=
      fun ip j ↦ ip ⟨j.1, hp ▸ Finset.mem_union_right a j.2⟩
    let AB : Matrix (p → Fin n) (Fin r_a × Fin r_b) ℝ :=
      Matrix.of fun ip pIdx ↦ U_a (subL ip) pIdx.1 * U_b (subR ip) pIdx.2
    ∃ K : Matrix (Fin r_a × Fin r_b) ((pᶜ : Finset (Fin d)) → Fin n) ℝ,
      bipartitionUnfold p C = AB * K := by
  classical
  intro subL subR AB
  let U0 : Matrix (a → Fin n) (Fin rk_a) ℝ :=
    Matrix.of fun u α ↦ U_a u ⟨α.1, lt_of_lt_of_le α.2 hrk⟩
  have hker : LinearMap.ker U0.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hsum : ∑ α : Fin rk_a, c α • (fun u ↦ U_a u ⟨α.1, lt_of_lt_of_le α.2 hrk⟩) = 0 := by
      ext u
      have hu := congrFun hc u
      simpa [U0, Matrix.mulVec, dotProduct, mul_comm] using hu
    exact funext (Fintype.linearIndependent_iff.mp hlin_a c hsum)
  obtain ⟨L_a, hL_a⟩ := U0.mulVecLin.exists_leftInverse_of_injective hker
  let glueBranch (u_a : a → Fin n) (u_b : b → Fin n) : p → Fin n := fun j ↦
    if hj : j.1 ∈ a then u_a ⟨j.1, hj⟩
    else u_b ⟨j.1, by
      have hjab : j.1 ∈ a ∪ b := hp ▸ j.2
      exact (Finset.mem_union.mp hjab).resolve_left hj⟩
  let glueAC (u_b : b → Fin n) (v : (pᶜ : Finset (Fin d)) → Fin n) :
      (aᶜ : Finset (Fin d)) → Fin n := fun j ↦
    if hj : j.1 ∈ b then u_b ⟨j.1, hj⟩
    else v ⟨j.1, Finset.mem_compl.mpr (by
      rw [hp, Finset.mem_union]
      exact not_or.mpr ⟨Finset.mem_compl.mp j.2, hj⟩)⟩
  let glueBC (u_a : a → Fin n) (v : (pᶜ : Finset (Fin d)) → Fin n) :
      (bᶜ : Finset (Fin d)) → Fin n := fun j ↦
    if hj : j.1 ∈ a then u_a ⟨j.1, hj⟩
    else v ⟨j.1, Finset.mem_compl.mpr (by
      rw [hp, Finset.mem_union]
      exact not_or.mpr ⟨hj, Finset.mem_compl.mp j.2⟩)⟩
  let K : Matrix (Fin r_a × Fin r_b) ((pᶜ : Finset (Fin d)) → Fin n) ℝ :=
    Matrix.of fun ⟨α, β⟩ v ↦
      if h : α.1 < rk_a then L_a (fun u_a ↦ V_b β (glueBC u_a v)) ⟨α.1, h⟩ else 0
  refine ⟨K, ?_⟩
  ext ip v
  have hsubL : glueBranch (subL ip) (subR ip) = ip := by
    ext ⟨j, hj⟩
    by_cases hja : j ∈ a
    · simp [glueBranch, subL, hja]
    · simp [glueBranch, subR, hja]
  let u_a0 := subL ip
  let u_b0 := subR ip
  have hU0_eq :
      (fun u_a : a → Fin n ↦ C (glueSubvec p (glueBranch u_a u_b0) v)) =
        U0.mulVecLin (fun α : Fin rk_a ↦ V_a ⟨α.1, lt_of_lt_of_le α.2 hrk⟩ (glueAC u_b0 v)) := by
    ext u_a
    let I := glueSubvec p (glueBranch u_a u_b0) v
    have hsa : subvec a I = u_a := by
      ext ⟨j, hj⟩
      simp [I, glueSubvec_of_mem p _ _ (hp ▸ Finset.mem_union_left b hj), glueBranch, hj]
    have hsac : subvec aᶜ I = glueAC u_b0 v := by
      ext ⟨j, hj⟩
      have hja : j ∉ a := Finset.mem_compl.mp hj
      by_cases hjb : j ∈ b
      · have hjp : j ∈ p := hp ▸ Finset.mem_union_right a hjb
        simp [I, glueSubvec_of_mem p _ _ hjp, glueBranch, hja, glueAC, hjb]
      · have hjp : j ∉ p := by rw [hp, Finset.mem_union]; exact not_or.mpr ⟨hja, hjb⟩
        simp [I, glueSubvec_of_not_mem p _ _ hjp, glueAC, hjb]
    rw [hfac_a I, hsa, hsac]
    have hzero :
        (∑ α : Fin r_a, if h : α.1 < rk_a then U_a u_a α * V_a α (glueAC u_b0 v) else 0) =
          ∑ α : Fin r_a, U_a u_a α * V_a α (glueAC u_b0 v) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases h : α.1 < rk_a
      · simp [h]
      · simp [h, hV_zero α (by omega)]
    rw [← hzero]
    rw [sum_fin_lt_eq hrk (fun α ↦ U_a u_a ⟨α.1, lt_of_lt_of_le α.2 hrk⟩ *
      V_a ⟨α.1, lt_of_lt_of_le α.2 hrk⟩ (glueAC u_b0 v))]
    simp [U0, Matrix.mulVec, dotProduct]
  have hV_repr (α : Fin rk_a) :
      V_a ⟨α.1, lt_of_lt_of_le α.2 hrk⟩ (glueAC u_b0 v) =
        ∑ β : Fin r_b, U_b u_b0 β * L_a (fun u_a ↦ V_b β (glueBC u_a v)) α := by
    have h2 : (L_a.comp U0.mulVecLin) (fun α : Fin rk_a ↦
        V_a ⟨α.1, lt_of_lt_of_le α.2 hrk⟩ (glueAC u_b0 v)) α =
        V_a ⟨α.1, lt_of_lt_of_le α.2 hrk⟩ (glueAC u_b0 v) := by
      rw [hL_a]; rfl
    rw [← h2, LinearMap.comp_apply, ← hU0_eq]
    have hsum_fn :
        (fun u_a : a → Fin n ↦ C (glueSubvec p (glueBranch u_a u_b0) v)) =
          ∑ β : Fin r_b, U_b u_b0 β • (fun u_a ↦ V_b β (glueBC u_a v)) := by
      ext u_a
      let I := glueSubvec p (glueBranch u_a u_b0) v
      have hsb : subvec b I = u_b0 := by
        ext ⟨j, hj⟩
        have hja : j ∉ a := Finset.disjoint_right.mp hdisj hj
        simp [I, glueSubvec_of_mem p _ _ (hp ▸ Finset.mem_union_right a hj), glueBranch, hja]
      have hsbc : subvec bᶜ I = glueBC u_a v := by
        ext ⟨j, hj⟩
        have hjb : j ∉ b := Finset.mem_compl.mp hj
        by_cases hja : j ∈ a
        · simp [I, glueSubvec_of_mem p _ _ (hp ▸ Finset.mem_union_left b hja), glueBranch, hja,
            glueBC]
        · have hjp : j ∉ p := by rw [hp, Finset.mem_union]; exact not_or.mpr ⟨hja, hjb⟩
          simp [I, glueSubvec_of_not_mem p _ _ hjp, glueBC, hja]
      simpa [hsb, hsbc, Finset.sum_apply] using hfac_b I
    rw [hsum_fn, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hmain := congrFun hU0_eq u_a0
  simp only [u_a0, u_b0, hsubL] at hmain
  rw [bipartitionUnfold_apply, hmain]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, U0, AB, K,
    Matrix.mul_apply, Fintype.sum_prod_type]
  rw [← sum_fin_lt_eq hrk (fun α ↦ U_a (subL ip) ⟨α.1, lt_of_lt_of_le α.2 hrk⟩ *
    V_a ⟨α.1, lt_of_lt_of_le α.2 hrk⟩ (glueAC (subR ip) v))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h : α.1 < rk_a
  · simp only [dite_eq_left h]
    have hα : (⟨α.1, lt_of_lt_of_le h hrk⟩ : Fin r_a) = α := Fin.ext rfl
    have hV' := hV_repr ⟨α.1, h⟩
    dsimp [u_b0] at hV'
    rw [hα, hV', Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  · simp [dite_eq_right h]

private def updateInternalCore {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l₀ : Fin (L - 1))
    (G : (k : Fin (2 ^ (l₀.1 + 1))) →
      Fin (r ⟨l₀.1 + 1, by omega⟩ (leftChild k)) →
      Fin (r ⟨l₀.1 + 1, by omega⟩ (rightChild k)) →
      Fin (r ⟨l₀.1, by omega⟩ k) → ℝ) :
    HierarchicalTensorNetwork L n r where
  hL := htn.hL
  leafCore := htn.leafCore
  internalCore l k := if h : l = l₀ then by subst h; exact G k else htn.internalCore l k
  rootCore := htn.rootCore

private lemma updateInternalCore_self {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l₀ : Fin (L - 1))
    (G : (k : Fin (2 ^ (l₀.1 + 1))) →
      Fin (r ⟨l₀.1 + 1, by omega⟩ (leftChild k)) →
      Fin (r ⟨l₀.1 + 1, by omega⟩ (rightChild k)) →
      Fin (r ⟨l₀.1, by omega⟩ k) → ℝ)
    (k : Fin (2 ^ (l₀.1 + 1))) :
    (updateInternalCore htn l₀ G).internalCore l₀ k = G k := by
  simp [updateInternalCore]

private lemma updateInternalCore_of_ne {L n : ℕ} {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l₀ : Fin (L - 1))
    (G : (k : Fin (2 ^ (l₀.1 + 1))) →
      Fin (r ⟨l₀.1 + 1, by omega⟩ (leftChild k)) →
      Fin (r ⟨l₀.1 + 1, by omega⟩ (rightChild k)) →
      Fin (r ⟨l₀.1, by omega⟩ k) → ℝ)
    {l : Fin (L - 1)} (hl : l ≠ l₀) (k : Fin (2 ^ (l.1 + 1))) :
    (updateInternalCore htn l₀ G).internalCore l k = htn.internalCore l k := by
  simp [updateInternalCore, hl]

/-- Inductive core existence (converse to `rank_bipartitionUnfold_contractTensor_le`, `main.tex`
line 242): any coefficient tensor `C` whose non-root dyadic bipartition unfoldings satisfy
`(bipartitionUnfold (dyadicBlock L (l.1 + 1) l.2 k) C).rank ≤ r l k` is realized by a
`HierarchicalTensorNetwork L n r`. -/
theorem exists_hierarchicalTensorNetwork_of_rank_le {L n : ℕ} (hL : 0 < L)
    (r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ) (C : (Fin (2 ^ L) → Fin n) → ℝ)
    (hr : ∀ (l : Fin L) (k : Fin (2 ^ (l.1 + 1))),
      (bipartitionUnfold (dyadicBlock L (l.1 + 1) l.2 k) C).rank ≤ r l k) :
    ∃ htn : HierarchicalTensorNetwork L n r, htn.contractTensor = C := by
  classical
  by_cases hn : n = 0
  · subst hn
    refine ⟨{
      hL := hL
      leafCore := fun _ i ↦ Fin.elim0 i
      internalCore := fun _ _ _ _ _ ↦ 0
      rootCore := fun _ _ ↦ 0
    }, funext fun I ↦ Fin.elim0 (I ⟨0, by positivity⟩)⟩
  let defIdx : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let GoodNode (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
      Prop :=
    let S := dyadicBlock L (l.1 + 1) l.2 k
    let M := bipartitionUnfold S C
    ∃ V : Fin (r l k) → ((Sᶜ : Finset (Fin (2 ^ L))) → Fin n) → ℝ,
      (∀ θ : Fin (r l k), M.rank ≤ θ.1 →
        (∀ u, htn.subtreeVec l k (glueSubvec S u (fun _ ↦ defIdx)) θ = 0) ∧ (∀ v, V θ v = 0)) ∧
      LinearIndependent ℝ (fun q : Fin M.rank ↦ fun u ↦
        htn.subtreeVec l k (glueSubvec S u (fun _ ↦ defIdx))
          ⟨q.1, lt_of_lt_of_le q.2 (hr l k)⟩) ∧
      (∀ I, C I = ∑ θ : Fin (r l k), htn.subtreeVec l k I θ * V θ (subvec Sᶜ I))
  have hbuild : ∀ h : ℕ, h < L →
      ∃ htn : HierarchicalTensorNetwork L n r,
        ∀ (l : Fin L), L - 1 - l.1 ≤ h → ∀ k : Fin (2 ^ (l.1 + 1)), GoodNode htn l k := by
    intro h
    induction h with
    | zero =>
      intro _
      let lLeaf : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
      have hL1 : lLeaf.1 + 1 = L := Nat.sub_add_cancel hL
      have hleaf_ex (k : Fin (2 ^ L)) :
          ∃ (g : Fin n → Fin (leafRank hL r k) → ℝ)
            (V : Fin (leafRank hL r k) →
              (((dyadicBlock L (lLeaf.1 + 1) lLeaf.2
                (finCongr (congrArg (2 ^ ·) hL1.symm) k))ᶜ :
                Finset (Fin (2 ^ L))) → Fin n) → ℝ),
            let k₀ := finCongr (congrArg (2 ^ ·) hL1.symm) k
            let S := dyadicBlock L (lLeaf.1 + 1) lLeaf.2 k₀
            let M := bipartitionUnfold S C
            (∀ θ : Fin (leafRank hL r k), M.rank ≤ θ.1 →
              (∀ i, g i θ = 0) ∧ (∀ v, V θ v = 0)) ∧
            LinearIndependent ℝ (fun q : Fin M.rank ↦ fun (u : S → Fin n) ↦
              g (u ⟨k, by
                have hk0 : k₀.1 = k.1 := by simp [k₀]
                simp only [S, mem_dyadicBlock, hL1, Nat.sub_self, pow_zero, one_mul, hk0]
                omega⟩) ⟨q.1, lt_of_lt_of_le q.2
                ((hr lLeaf k₀).trans_eq (rank_congr r rfl (by simp [k₀])))⟩) ∧
            (∀ I, C I = ∑ θ : Fin (leafRank hL r k), g (I k) θ * V θ (subvec Sᶜ I)) := by
        let k₀ := finCongr (congrArg (2 ^ ·) hL1.symm) k
        let S := dyadicBlock L (lLeaf.1 + 1) lLeaf.2 k₀
        let M := bipartitionUnfold S C
        have hk0 : k₀.1 = k.1 := by simp [k₀]
        have hS_eq : ∀ j, j ∈ S ↔ j = k := by
          intro j
          simp only [S, mem_dyadicBlock, hL1, Nat.sub_self, pow_zero,
            one_mul, hk0, Fin.ext_iff]
          omega
        have hkmem : k ∈ S := (hS_eq k).mpr rfl
        have hrk : M.rank ≤ leafRank hL r k :=
          (hr lLeaf k₀).trans_eq (rank_congr r rfl (by simp [k₀]))
        obtain ⟨G, V, hzero, hlin, hfac⟩ := exists_factorization_from_basis M (1 : Matrix _ _ ℝ)
          hrk (by rw [Matrix.mulVecLin_one, LinearMap.range_id]; exact le_top)
        let g : Fin n → Fin (leafRank hL r k) → ℝ := fun i θ ↦ G (fun _ ↦ i) θ
        refine ⟨g, V, ?_, ?_, ?_⟩
        · intro θ hθ
          obtain ⟨hU, hV⟩ := hzero θ hθ
          refine ⟨fun i ↦ ?_, hV⟩
          simpa [g, Matrix.one_apply] using hU (fun _ ↦ i)
        · have hsum_eq :
              (fun q : Fin M.rank ↦ fun (u : S → Fin n) ↦
                ∑ g' : S → Fin n, (1 : Matrix _ _ ℝ) u g' *
                  G g' ⟨q.1, lt_of_lt_of_le q.2 hrk⟩) =
              fun q : Fin M.rank ↦ fun (u : S → Fin n) ↦
                g (u ⟨k, hkmem⟩) ⟨q.1, lt_of_lt_of_le q.2 hrk⟩ := by
            ext q u
            simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, g]
            congr 1; ext ⟨j, hj⟩
            have hjk : j = k := (hS_eq j).mp hj
            subst hjk; rfl
          rwa [← hsum_eq]
        · intro I
          have hI := hfac (subvec S I) (subvec Sᶜ I)
          have hgl : glueSubvec S (subvec S I) (subvec Sᶜ I) = I := glueSubvec_subvec S I
          simp only [M, bipartitionUnfold_apply, hgl] at hI
          rw [hI]
          refine Finset.sum_congr rfl fun θ _ ↦ ?_
          have hU_eq : (∑ g' : S → Fin n, (1 : Matrix _ _ ℝ) (subvec S I) g' * G g' θ) =
              g (I k) θ := by
            simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, g]
            congr 1; ext ⟨j, hj⟩
            have hjk : j = k := (hS_eq j).mp hj
            subst hjk; rfl
          rw [hU_eq]
      choose leafG leafV hleaf_prop using hleaf_ex
      let htn0 : HierarchicalTensorNetwork L n r := {
        hL := hL
        leafCore := leafG
        internalCore := fun _ _ _ _ _ ↦ 0
        rootCore := fun _ _ ↦ 0
      }
      refine ⟨htn0, fun l hl k ↦ ?_⟩
      have hl_eq : l = lLeaf := Fin.ext (by have := l.2; dsimp [lLeaf]; omega)
      subst hl_eq
      let k' : Fin (2 ^ L) := finCongr (by rw [Nat.sub_add_cancel hL]) k
      have hkk' : k = finCongr (by rw [Nat.sub_add_cancel hL]) k' := by ext; simp [k']
      rw [hkk']
      obtain ⟨hzero, hlin, hfac⟩ := hleaf_prop k'
      have hk_eq : finCongr (by rw [Nat.sub_add_cancel hL]) k' = k := hkk'.symm
      have hkmem' : k' ∈ dyadicBlock L (lLeaf.1 + 1) lLeaf.2
          (finCongr (by rw [Nat.sub_add_cancel hL]) k') := by
        simp [mem_dyadicBlock, lLeaf, Nat.sub_add_cancel hL]
      refine ⟨leafV k', ?_, ?_, ?_⟩
      · intro θ hθ
        refine ⟨fun u ↦ ?_, fun v ↦ (hzero θ hθ).2 v⟩
        rw [htn0.subtreeVec_leaf k' _ θ]
        simpa [glueSubvec_of_mem _ _ _ hkmem'] using (hzero θ hθ).1 (u ⟨k', hkmem'⟩)
      · have hsub_eq :
            (fun q : Fin (bipartitionUnfold _ C).rank ↦ fun u ↦
              htn0.subtreeVec lLeaf (finCongr (by rw [Nat.sub_add_cancel hL]) k')
                (glueSubvec _ u (fun _ ↦ defIdx))
                ⟨q.1, lt_of_lt_of_le q.2 (hr lLeaf _)⟩) =
            fun q : Fin (bipartitionUnfold _ C).rank ↦ fun u ↦
              leafG k' (u ⟨k', hkmem'⟩) ⟨q.1, lt_of_lt_of_le q.2 (by
                simpa [leafRank_def] using hr lLeaf _)⟩ := by
          ext q u
          have hleaf1 := htn0.subtreeVec_leaf k'
            (glueSubvec (dyadicBlock L (lLeaf.1 + 1) lLeaf.2
              (finCongr (by rw [Nat.sub_add_cancel hL]) k')) u (fun _ ↦ defIdx))
            ⟨q.1, lt_of_lt_of_le q.2 (by simpa [leafRank_def] using hr lLeaf _)⟩
          simpa [glueSubvec_of_mem _ _ _ hkmem'] using hleaf1
        rwa [hsub_eq]
      · intro I
        refine (hfac I).trans (Finset.sum_congr rfl fun θ _ ↦ ?_)
        rw [htn0.subtreeVec_leaf k' I θ]
    | succ h ih =>
      intro hh
      obtain ⟨htn_prev, hprev⟩ := ih (Nat.lt_of_succ_lt hh)
      let l₀ : ℕ := L - 1 - (h + 1)
      have hl₀_lt : l₀ < L - 1 := by omega
      let l₀Fin : Fin L := ⟨l₀, by omega⟩
      have hlt_l₀ : l₀Fin.1 + 1 < L := by dsimp [l₀Fin, l₀]; omega
      let l₁Fin : Fin L := ⟨l₀Fin.1 + 1, hlt_l₀⟩
      have hcore_ex (k : Fin (2 ^ (l₀ + 1))) :
          ∃ (G : Fin (r l₁Fin (leftChild k)) → Fin (r l₁Fin (rightChild k)) →
              Fin (r l₀Fin k) → ℝ)
            (V : Fin (r l₀Fin k) →
              (((dyadicBlock L (l₀Fin.1 + 1) l₀Fin.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n) →
              ℝ),
            let S := dyadicBlock L (l₀Fin.1 + 1) l₀Fin.2 k
            let M := bipartitionUnfold S C
            (∀ θ : Fin (r l₀Fin k), M.rank ≤ θ.1 →
              (∀ u, (∑ α, ∑ β,
                htn_prev.subtreeVec l₁Fin (leftChild k) (glueSubvec S u (fun _ ↦ defIdx)) α *
                htn_prev.subtreeVec l₁Fin (rightChild k) (glueSubvec S u (fun _ ↦ defIdx)) β *
                G α β θ) = 0) ∧ (∀ v, V θ v = 0)) ∧
            LinearIndependent ℝ (fun q : Fin M.rank ↦ fun u ↦
              ∑ α, ∑ β,
                htn_prev.subtreeVec l₁Fin (leftChild k) (glueSubvec S u (fun _ ↦ defIdx)) α *
                htn_prev.subtreeVec l₁Fin (rightChild k) (glueSubvec S u (fun _ ↦ defIdx)) β *
                G α β ⟨q.1, lt_of_lt_of_le q.2 (hr l₀Fin k)⟩) ∧
            (∀ I, C I = ∑ θ : Fin (r l₀Fin k),
              (∑ α, ∑ β,
                htn_prev.subtreeVec l₁Fin (leftChild k) I α *
                htn_prev.subtreeVec l₁Fin (rightChild k) I β *
                G α β θ) * V θ (subvec Sᶜ I)) := by
        let p := dyadicBlock L (l₀Fin.1 + 1) l₀Fin.2 k
        let a := dyadicBlock L (l₁Fin.1 + 1) l₁Fin.2 (leftChild k)
        let b := dyadicBlock L (l₁Fin.1 + 1) l₁Fin.2 (rightChild k)
        have hp : p = a ∪ b := dyadicBlock_eq_union_children l₁Fin.2 k
        have hdisj : Disjoint a b := disjoint_dyadicBlock_children l₁Fin.2 k
        have hl₁_le : L - 1 - l₁Fin.1 ≤ h := by dsimp [l₁Fin, l₀Fin, l₀]; omega
        obtain ⟨V_a, hV_a_zero, hlin_a, hfac_a⟩ := hprev l₁Fin hl₁_le (leftChild k)
        obtain ⟨V_b, _, _, hfac_b⟩ := hprev l₁Fin hl₁_le (rightChild k)
        let U_a : (a → Fin n) → Fin (r l₁Fin (leftChild k)) → ℝ :=
          fun u α ↦ htn_prev.subtreeVec l₁Fin (leftChild k) (glueSubvec a u (fun _ ↦ defIdx)) α
        let U_b : (b → Fin n) → Fin (r l₁Fin (rightChild k)) → ℝ :=
          fun u β ↦ htn_prev.subtreeVec l₁Fin (rightChild k) (glueSubvec b u (fun _ ↦ defIdx)) β
        have hfac_a' (I : Fin (2 ^ L) → Fin n) :
            C I = ∑ α, U_a (subvec a I) α * V_a α (subvec aᶜ I) := by
          rw [hfac_a I]
          refine Finset.sum_congr rfl fun α _ ↦ congrArg (· * _) ?_
          exact congrFun (htn_prev.subtreeVec_eq_of_eq_on_block (L - 1 - l₁Fin.1) l₁Fin rfl
            (leftChild k) I (glueSubvec a (subvec a I) (fun _ ↦ defIdx))
            fun j hj ↦ (glueSubvec_of_mem a (subvec a I) (fun _ ↦ defIdx) hj).symm) α
        have hfac_b' (I : Fin (2 ^ L) → Fin n) :
            C I = ∑ β, U_b (subvec b I) β * V_b β (subvec bᶜ I) := by
          rw [hfac_b I]
          refine Finset.sum_congr rfl fun β _ ↦ congrArg (· * _) ?_
          exact congrFun (htn_prev.subtreeVec_eq_of_eq_on_block (L - 1 - l₁Fin.1) l₁Fin rfl
            (rightChild k) I (glueSubvec b (subvec b I) (fun _ ↦ defIdx))
            fun j hj ↦ (glueSubvec_of_mem b (subvec b I) (fun _ ↦ defIdx) hj).symm) β
        obtain ⟨K, hfac_K⟩ := matrix_mul_factor_of_subtrees hp hdisj C U_a V_a
          (hr l₁Fin (leftChild k)) (fun α hα v ↦ (hV_a_zero α hα).2 v) hlin_a hfac_a'
          U_b V_b hfac_b'
        let subL : (p → Fin n) → (a → Fin n) :=
          fun ip j ↦ ip ⟨j.1, hp ▸ Finset.mem_union_left b j.2⟩
        let subR : (p → Fin n) → (b → Fin n) :=
          fun ip j ↦ ip ⟨j.1, hp ▸ Finset.mem_union_right a j.2⟩
        let AB : Matrix (p → Fin n) (Fin (r l₁Fin (leftChild k)) × Fin (r l₁Fin (rightChild k)))
            ℝ := Matrix.of fun ip pIdx ↦ U_a (subL ip) pIdx.1 * U_b (subR ip) pIdx.2
        have hsub : LinearMap.range (bipartitionUnfold p C).mulVecLin ≤
            LinearMap.range AB.mulVecLin := by
          rintro _ ⟨v, rfl⟩
          refine ⟨K *ᵥ v, ?_⟩
          change AB *ᵥ (K *ᵥ v) = bipartitionUnfold p C *ᵥ v
          rw [Matrix.mulVec_mulVec, ← hfac_K]
        obtain ⟨G', V, hzero, hlin, hfac_M⟩ :=
          exists_factorization_from_basis (bipartitionUnfold p C) AB (hr l₀Fin k) hsub
        let G : Fin (r l₁Fin (leftChild k)) → Fin (r l₁Fin (rightChild k)) →
            Fin (r l₀Fin k) → ℝ := fun α β θ ↦ G' (α, β) θ
        have hsum_AB (I : Fin (2 ^ L) → Fin n) (θ : Fin (r l₀Fin k)) :
            (∑ g : Fin (r l₁Fin (leftChild k)) × Fin (r l₁Fin (rightChild k)),
              AB (subvec p I) g * G' g θ) =
            ∑ α, ∑ β,
              htn_prev.subtreeVec l₁Fin (leftChild k) I α *
              htn_prev.subtreeVec l₁Fin (rightChild k) I β * G α β θ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          have hUa : U_a (subL (subvec p I)) α = htn_prev.subtreeVec l₁Fin (leftChild k) I α :=
            congrFun (htn_prev.subtreeVec_eq_of_eq_on_block (L - 1 - l₁Fin.1) l₁Fin rfl
              (leftChild k) (glueSubvec a (subL (subvec p I)) (fun _ ↦ defIdx)) I
              fun j hj ↦ by
                rw [glueSubvec_of_mem a _ _ hj]
                rfl) α
          have hUb : U_b (subR (subvec p I)) β = htn_prev.subtreeVec l₁Fin (rightChild k) I β :=
            congrFun (htn_prev.subtreeVec_eq_of_eq_on_block (L - 1 - l₁Fin.1) l₁Fin rfl
              (rightChild k) (glueSubvec b (subR (subvec p I)) (fun _ ↦ defIdx)) I
              fun j hj ↦ by
                rw [glueSubvec_of_mem b _ _ hj]
                rfl) β
          change (U_a (subL (subvec p I)) α * U_b (subR (subvec p I)) β) * G' (α, β) θ =
            htn_prev.subtreeVec l₁Fin (leftChild k) I α *
              htn_prev.subtreeVec l₁Fin (rightChild k) I β * G α β θ
          rw [hUa, hUb]
        refine ⟨G, V, ?_, ?_, ?_⟩
        · intro θ hθ
          refine ⟨fun u ↦ ?_, (hzero θ hθ).2⟩
          have h1 := (hzero θ hθ).1 u
          have h2 := hsum_AB (glueSubvec p u (fun _ ↦ defIdx)) θ
          rw [subvec_glueSubvec] at h2
          exact h2.symm.trans h1
        · have hfun :
              (fun q : Fin (bipartitionUnfold p C).rank ↦ fun u ↦
                ∑ α, ∑ β,
                  htn_prev.subtreeVec l₁Fin (leftChild k) (glueSubvec p u (fun _ ↦ defIdx)) α *
                  htn_prev.subtreeVec l₁Fin (rightChild k) (glueSubvec p u (fun _ ↦ defIdx)) β *
                  G α β ⟨q.1, lt_of_lt_of_le q.2 (hr l₀Fin k)⟩) =
              fun q : Fin (bipartitionUnfold p C).rank ↦ fun u ↦
                ∑ g, AB u g * G' g ⟨q.1, lt_of_lt_of_le q.2 (hr l₀Fin k)⟩ := by
            ext q u
            have h2 := hsum_AB (glueSubvec p u (fun _ ↦ defIdx))
              ⟨q.1, lt_of_lt_of_le q.2 (hr l₀Fin k)⟩
            simpa [subvec_glueSubvec] using h2.symm
          rwa [hfun]
        · intro I
          have hI := hfac_M (subvec p I) (subvec pᶜ I)
          have hgl : glueSubvec p (subvec p I) (subvec pᶜ I) = I := glueSubvec_subvec p I
          simp only [bipartitionUnfold_apply, hgl] at hI
          rw [hI]
          refine Finset.sum_congr rfl fun θ _ ↦ congrArg (· * _) (hsum_AB I θ)
      choose coreG coreV hcore_prop using hcore_ex
      let htn_next := updateInternalCore htn_prev ⟨l₀, hl₀_lt⟩ coreG
      have hsub_ge : ∀ (l' : Fin L), l₀ < l'.1 → ∀ k' I',
          htn_next.subtreeVec l' k' I' = htn_prev.subtreeVec l' k' I' := by
        intro l' hl' k' I'
        refine htn_next.subtreeVec_eq_of_cores_ge_eq htn_prev rfl (L - 1 - l'.1) l' rfl
          (fun j hj ↦ funext fun k'' ↦ ?_) k' I'
        refine updateInternalCore_of_ne htn_prev ⟨l₀, hl₀_lt⟩ coreG ?_ k''
        intro h
        have hjv : j.1 = l₀ := by simpa using congrArg Fin.val h
        omega
      refine ⟨htn_next, fun l hl k ↦ ?_⟩
      by_cases hl_gt : l₀ < l.1
      · have hl_le : L - 1 - l.1 ≤ h := by dsimp [l₀] at hl_gt; omega
        obtain ⟨V, hzero, hlin, hfac⟩ := hprev l hl_le k
        refine ⟨V, ?_, ?_, ?_⟩
        · intro θ hθ
          refine ⟨fun u ↦ ?_, (hzero θ hθ).2⟩
          rw [hsub_ge l hl_gt k _]
          exact (hzero θ hθ).1 u
        · simp_rw [hsub_ge l hl_gt k _]
          exact hlin
        · intro I
          simp_rw [hsub_ge l hl_gt k _]
          exact hfac I
      · have hl_eq : l = l₀Fin := Fin.ext (by dsimp [l₀Fin, l₀] at *; omega)
        subst hl_eq
        obtain ⟨hzero, hlin, hfac⟩ := hcore_prop k
        have hstep (I' : Fin (2 ^ L) → Fin n) (θ : Fin (r l₀Fin k)) :
            htn_next.subtreeVec l₀Fin k I' θ =
              ∑ α, ∑ β,
                htn_prev.subtreeVec l₁Fin (leftChild k) I' α *
                htn_prev.subtreeVec l₁Fin (rightChild k) I' β *
                coreG k α β θ := by
          rw [htn_next.subtreeVec_step hlt_l₀ k I' θ]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [hsub_ge l₁Fin (by dsimp [l₁Fin, l₀Fin]; omega) (leftChild k) I',
            hsub_ge l₁Fin (by dsimp [l₁Fin, l₀Fin]; omega) (rightChild k) I',
            updateInternalCore_self htn_prev ⟨l₀, hl₀_lt⟩ coreG k]
        refine ⟨coreV k, ?_, ?_, ?_⟩
        · intro θ hθ
          refine ⟨fun u ↦ ?_, (hzero θ hθ).2⟩
          rw [hstep _ θ]
          exact (hzero θ hθ).1 u
        · simp_rw [hstep _ _]
          exact hlin
        · intro I
          simp_rw [hstep I _]
          exact hfac I
  obtain ⟨htn_all, hall⟩ := hbuild (L - 1) (Nat.sub_lt hL Nat.one_pos)
  let p : Finset (Fin (2 ^ L)) := Finset.univ
  let a := dyadicBlock L 1 hL 0
  let b := dyadicBlock L 1 hL 1
  have hp : p = a ∪ b := by
    have h0 : p = dyadicBlock L 0 (Nat.zero_le L) ⟨0, by positivity⟩ :=
      (dyadicBlock_zero L).symm
    have h1 := h0.trans (dyadicBlock_eq_union_children hL ⟨0, by positivity⟩)
    have hL0 : leftChild (⟨0, by positivity⟩ : Fin (2 ^ 0)) = (0 : Fin 2) := Fin.ext (by simp)
    have hR0 : rightChild (⟨0, by positivity⟩ : Fin (2 ^ 0)) = (1 : Fin 2) := Fin.ext (by simp)
    exact h1.trans (by rw [hL0, hR0])
  have hdisj : Disjoint a b := disjoint_dyadicBlock hL (by decide)
  let lRoot : Fin L := ⟨0, hL⟩
  have hleRoot : L - 1 - lRoot.1 ≤ L - 1 := Nat.sub_le _ _
  obtain ⟨V_a, hV_a_zero, hlin_a, hfac_a⟩ := hall lRoot hleRoot 0
  obtain ⟨V_b, _, _, hfac_b⟩ := hall lRoot hleRoot 1
  let U_a : (a → Fin n) → Fin (r lRoot 0) → ℝ :=
    fun u α ↦ htn_all.subtreeVec lRoot 0 (glueSubvec a u (fun _ ↦ defIdx)) α
  let U_b : (b → Fin n) → Fin (r lRoot 1) → ℝ :=
    fun u β ↦ htn_all.subtreeVec lRoot 1 (glueSubvec b u (fun _ ↦ defIdx)) β
  have hfac_a' (I : Fin (2 ^ L) → Fin n) :
      C I = ∑ α, U_a (subvec a I) α * V_a α (subvec aᶜ I) := by
    rw [hfac_a I]
    refine Finset.sum_congr rfl fun α _ ↦ congrArg (· * _) ?_
    exact congrFun (htn_all.subtreeVec_eq_of_eq_on_block (L - 1 - lRoot.1) lRoot rfl 0 I
      (glueSubvec a (subvec a I) (fun _ ↦ defIdx))
      fun j hj ↦ (glueSubvec_of_mem a (subvec a I) (fun _ ↦ defIdx) hj).symm) α
  have hfac_b' (I : Fin (2 ^ L) → Fin n) :
      C I = ∑ β, U_b (subvec b I) β * V_b β (subvec bᶜ I) := by
    rw [hfac_b I]
    refine Finset.sum_congr rfl fun β _ ↦ congrArg (· * _) ?_
    exact congrFun (htn_all.subtreeVec_eq_of_eq_on_block (L - 1 - lRoot.1) lRoot rfl 1 I
      (glueSubvec b (subvec b I) (fun _ ↦ defIdx))
      fun j hj ↦ (glueSubvec_of_mem b (subvec b I) (fun _ ↦ defIdx) hj).symm) β
  obtain ⟨K, hfac_K⟩ := matrix_mul_factor_of_subtrees hp hdisj C U_a V_a
    (hr lRoot 0) (fun α hα v ↦ (hV_a_zero α hα).2 v) hlin_a hfac_a' U_b V_b hfac_b'
  let v0 : ((pᶜ : Finset (Fin (2 ^ L))) → Fin n) :=
    fun j ↦ False.elim (Finset.notMem_empty j.1 (by simpa [p] using j.2))
  let htn_final : HierarchicalTensorNetwork L n r := {
    hL := hL
    leafCore := htn_all.leafCore
    internalCore := htn_all.internalCore
    rootCore := fun α β ↦ K (α, β) v0
  }
  have hsub0 : htn_final.subtreeVec lRoot 0 = htn_all.subtreeVec lRoot 0 := funext fun I ↦
    htn_final.subtreeVec_eq_of_cores_ge_eq htn_all rfl (L - 1 - lRoot.1) lRoot rfl
      (fun _ _ ↦ rfl) 0 I
  have hsub1 : htn_final.subtreeVec lRoot 1 = htn_all.subtreeVec lRoot 1 := funext fun I ↦
    htn_final.subtreeVec_eq_of_cores_ge_eq htn_all rfl (L - 1 - lRoot.1) lRoot rfl
      (fun _ _ ↦ rfl) 1 I
  refine ⟨htn_final, funext fun I ↦ ?_⟩
  have hI := congrFun (congrFun hfac_K (subvec p I)) v0
  have hgl : glueSubvec p (subvec p I) v0 = I := by
    ext j; rw [glueSubvec_of_mem p (subvec p I) v0 (Finset.mem_univ j)]; rfl
  simp only [bipartitionUnfold_apply, hgl, Matrix.mul_apply, Fintype.sum_prod_type] at hI
  rw [htn_final.contractTensor_def, hsub0, hsub1, hI]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hUa : U_a (fun j ↦ subvec p I ⟨j.1, hp ▸ Finset.mem_union_left b j.2⟩) α =
      htn_all.subtreeVec lRoot 0 I α :=
    congrFun (htn_all.subtreeVec_eq_of_eq_on_block (L - 1 - lRoot.1) lRoot rfl 0
      (glueSubvec a _ (fun _ ↦ defIdx)) I fun j hj ↦ by
        rw [glueSubvec_of_mem a _ _ hj]; rfl) α
  have hUb : U_b (fun j ↦ subvec p I ⟨j.1, hp ▸ Finset.mem_union_right a j.2⟩) β =
      htn_all.subtreeVec lRoot 1 I β :=
    congrFun (htn_all.subtreeVec_eq_of_eq_on_block (L - 1 - lRoot.1) lRoot rfl 1
      (glueSubvec b _ (fun _ ↦ defIdx)) I fun j hj ↦ by
        rw [glueSubvec_of_mem b _ _ hj]; rfl) β
  simp only [Matrix.of_apply, hUa, hUb]
  rfl

end Papers.arxiv_2312_07455
