module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2310_20239.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination

/-!
# Multiaccess Coded Caching Model, Three-Array Schemes, and Convexification (`arXiv:2310.20239`)

Multiaccess coded caching (MACC) scheme carrier, node-placement/user-retrieve/user-delivery
three-array realization, Vandermonde MDS multicast compression, rational memory-sharing
combinations, lower-convex-envelope achievability, and zero-memory anchor schemes for
Cheng--Wan--Elia--Caire, *Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design*
(`GMACC-10-10.tex`).

## Main declarations

- `Papers.arxiv_2310_20239.MACCScheme`, `MACCScheme.worstCaseLoad`, `MACCScheme.Realizes`,
  `IsExactMACCAchievable`, `IsMACCAchievable`.
- `Papers.arxiv_2310_20239.NodePlacementArray`, `UserRetrieveArray`, `inducedRetrieveArray`,
  `maccSchemeOfThreeArrays`, `maccSchemeOfThreeArrays_realizes`.
- `Papers.arxiv_2310_20239.maccSchemeOfMDSCompression`, `maccSchemeOfMDSCompression_realizes`.
- `Papers.arxiv_2310_20239.MACCScheme.finComb`, `MACCScheme.ratConvexComb`,
  `isMACCAchievable_of_mem_convexHull`, `trivialZeroMemMACCScheme`,
  `isExactMACCAchievable_zero_min`, `isExactMACCAchievable_zero_K`.

## Source correspondence

- Section II.B (`GMACC-10-10.tex`, lines 425--439): `MACCScheme`, `MACCScheme.worstCaseLoad`,
  `MACCScheme.Realizes`, `IsExactMACCAchievable`, `IsMACCAchievable`, `MACCScheme.finComb`,
  `MACCScheme.ratConvexComb`, `isMACCAchievable_of_mem_convexHull`, `trivialZeroMemMACCScheme`.
- Definition 2 (lines 441--465): `NodePlacementArray`, `UserRetrieveArray`,
  `inducedRetrieveArray`, `maccSchemeOfThreeArrays`, `maccSchemeOfThreeArrays_realizes`.
- Section V.D Vandermonde MDS multicast compression (lines 1569--1620):
  `maccSchemeOfMDSCompression`, `maccSchemeOfMDSCompression_realizes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_20239

open Finset

/-! ### 1. Multiaccess coded caching (MACC) model -/

/-- An `F`-division `(L, K, Γ, M, N)` multiaccess coded caching (MACC) scheme for access topology
`B : usr → Finset X` over packet alphabet `A`. -/
structure MACCScheme (L K Γ N F : ℕ) {X usr : Type*} [Fintype X] [Fintype usr]
    (B : usr → Finset X) (A : Type*) where
  /-- Exact number of cache-nodes equals `Γ`. -/ card_nodes : Fintype.card X = Γ
  /-- Exact number of users equals `K`. -/ card_users : Fintype.card usr = K
  /-- Positive number of users. -/ pos_K : 0 < K
  /-- Positive library size. -/ pos_N : 0 < N
  /-- Positive subpacketization level. -/ pos_F : 0 < F
  /-- Each user accesses `L` cache-nodes. -/ card_access : ∀ u : usr, #(B u) = L
  /-- Number of packets stored at each cache-node. -/ nodeCacheSize : X → ℕ
  /-- Node cache placement encoder. -/
  placeNode : ∀ x : X, (Fin N → Fin F → A) → (Fin (nodeCacheSize x) → A)
  /-- Number of coded packets broadcast for each demand vector. -/
  broadcastLen : (usr → Fin N) → ℕ
  /-- Shared-link broadcast delivery encoder. -/
  deliver : ∀ d : usr → Fin N, (Fin N → Fin F → A) → (Fin (broadcastLen d) → A)
  /-- User decoding map from accessible node caches `B u` and the broadcast. -/
  decode : ∀ (u : usr) (d : usr → Fin N),
    (∀ x : B u, Fin (nodeCacheSize x.1) → A) → (Fin (broadcastLen d) → A) → (Fin F → A)
  /-- Zero-error recovery guarantee for every library, demand vector, and user. -/
  decode_correct : ∀ (W : Fin N → Fin F → A) (d : usr → Fin N) (u : usr),
    decode u d (fun x : B u ↦ placeNode x.1 W) (deliver d W) = W (d u)

attribute [nolint defsWithUnderscore] MACCScheme.nodeCacheSize MACCScheme.placeNode
  MACCScheme.broadcastLen MACCScheme.deliver MACCScheme.decode

namespace MACCScheme

variable {L K Γ N F : ℕ} {X usr : Type*} [Fintype X] [Fintype usr] {B : usr → Finset X}
  {A : Type*}

/-- Worst-case normalized transmission load of an MACC scheme. -/
@[nolint defsWithUnderscore]
noncomputable def worstCaseLoad (S : MACCScheme L K Γ N F B A) : ℝ :=
  by classical exact (((Finset.univ : Finset (usr → Fin N)).sup S.broadcastLen : ℕ) : ℝ) / (F : ℝ)

/-- Definitional unfolding of `MACCScheme.worstCaseLoad`. -/
theorem worstCaseLoad_def (S : MACCScheme L K Γ N F B A) :
    S.worstCaseLoad = (by classical
      exact (((Finset.univ : Finset (usr → Fin N)).sup S.broadcastLen : ℕ) : ℝ) / (F : ℝ)) :=
  by rfl

/-- Worst-case normalized MACC load is nonnegative. -/
theorem worstCaseLoad_nonneg (S : MACCScheme L K Γ N F B A) : 0 ≤ S.worstCaseLoad :=
  maxLoad_nonneg N F S.broadcastLen

/-- Per-demand normalized broadcast length is at most `worstCaseLoad`. -/
theorem broadcastLen_div_le_worstCaseLoad (S : MACCScheme L K Γ N F B A) (d : usr → Fin N) :
    (S.broadcastLen d : ℝ) / (F : ℝ) ≤ S.worstCaseLoad := div_le_maxLoad N F S.broadcastLen d

/-- Pointwise bound criterion for `MACCScheme.worstCaseLoad`. -/
theorem worstCaseLoad_le_of_forall_le (S : MACCScheme L K Γ N F B A) {R : ℝ}
    (h : ∀ d : usr → Fin N, (S.broadcastLen d : ℝ) / (F : ℝ) ≤ R) : S.worstCaseLoad ≤ R :=
  maxLoad_le_of_forall S.pos_N S.pos_F S.broadcastLen h

/-- Constant-length evaluation for `MACCScheme.worstCaseLoad`. -/
theorem worstCaseLoad_eq_of_forall_eq (S : MACCScheme L K Γ N F B A) {B_len : ℕ}
    (h : ∀ d : usr → Fin N, S.broadcastLen d = B_len) : S.worstCaseLoad = (B_len : ℝ) / (F : ℝ) :=
  maxLoad_eq_of_forall S.pos_N F S.broadcastLen h

/-- Memory-load realization predicate `(M, R)` for an MACC scheme. -/
@[nolint defsWithUnderscore]
def Realizes (S : MACCScheme L K Γ N F B A) (M R : ℝ) : Prop :=
  0 ≤ M ∧ (∀ x : X, (S.nodeCacheSize x : ℝ) ≤ M * (F : ℝ)) ∧ S.worstCaseLoad ≤ R

/-- Definitional unfolding of `MACCScheme.Realizes`. -/
theorem realizes_def (S : MACCScheme L K Γ N F B A) (M R : ℝ) : S.Realizes M R ↔
    0 ≤ M ∧ (∀ x : X, (S.nodeCacheSize x : ℝ) ≤ M * (F : ℝ)) ∧ S.worstCaseLoad ≤ R := by rfl

@[simp, grind =] theorem realizes_iff (S : MACCScheme L K Γ N F B A) (M R : ℝ) :
    S.Realizes M R ↔ 0 ≤ M ∧ (∀ x : X, (S.nodeCacheSize x : ℝ) ≤ M * (F : ℝ)) ∧
      S.worstCaseLoad ≤ R := by rfl

/-- Monotonicity of `MACCScheme.Realizes` in memory and load budgets. -/
theorem Realizes.mono {S : MACCScheme L K Γ N F B A} {M M' R R' : ℝ}
    (h : S.Realizes M R) (hM : M ≤ M') (hR : R ≤ R') : S.Realizes M' R' := by
  rw [realizes_iff] at h ⊢
  exact ⟨le_trans h.1 hM,
    fun x ↦ le_trans (h.2.1 x) (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg F)),
    le_trans h.2.2 hR⟩

/-- Casts the subpacketization index `F` of an MACC scheme along `F = F'`. -/
@[nolint defsWithUnderscore]
def castDiv {F' : ℕ} (hF : F = F') (S : MACCScheme L K Γ N F B A) :
    MACCScheme L K Γ N F' B A := hF ▸ S

/-- Subpacketization index casting preserves memory-load realization. -/
theorem Realizes.castDiv {F' : ℕ} (hF : F = F') {S : MACCScheme L K Γ N F B A} {M R : ℝ}
    (h : S.Realizes M R) : (S.castDiv hF).Realizes M R := by subst hF; exact h

/-- Transports an MACC scheme along an equivalence of packet alphabets. -/
@[nolint defsWithUnderscore]
def mapAlphabet {A' : Type*} (eA : A ≃ A') (S : MACCScheme L K Γ N F B A) :
    MACCScheme L K Γ N F B A' where
  card_nodes := S.card_nodes; card_users := S.card_users; pos_K := S.pos_K; pos_N := S.pos_N
  pos_F := S.pos_F; card_access := S.card_access; nodeCacheSize := S.nodeCacheSize
  placeNode x W i := eA (S.placeNode x (fun n l ↦ eA.symm (W n l)) i)
  broadcastLen := S.broadcastLen; deliver d W i := eA (S.deliver d (fun n l ↦ eA.symm (W n l)) i)
  decode u d z b l := eA (S.decode u d (fun x i ↦ eA.symm (z x i)) (fun i ↦ eA.symm (b i)) l)
  decode_correct W d u := by
    ext l; simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
      congrArg eA (congrFun (S.decode_correct (fun n j ↦ eA.symm (W n j)) d u) l)

/-- Alphabet transport preserves memory-load realization for MACC schemes. -/
theorem Realizes.mapAlphabet {A' : Type*} (eA : A ≃ A') {S : MACCScheme L K Γ N F B A}
    {M R : ℝ} (h : S.Realizes M R) : (S.mapAlphabet eA).Realizes M R := by
  rw [realizes_iff] at h ⊢; exact ⟨h.1, h.2.1, h.2.2⟩

end MACCScheme

/-- Exact achievability of `(M, R)` for an MACC system with topology `B : usr → Finset X`. -/
@[nolint defsWithUnderscore]
def IsExactMACCAchievable (L K Γ N : ℕ) {X usr : Type*} [Fintype X] [Fintype usr]
    (B : usr → Finset X) (M R : ℝ) : Prop :=
  ∃ (F : ℕ) (A : Type) (_ : Fintype A) (_ : Nontrivial A)
    (S : MACCScheme L K Γ N F B A), S.Realizes M R

@[simp, grind =] theorem isExactMACCAchievable_iff (L K Γ N : ℕ) {X usr : Type*} [Fintype X]
    [Fintype usr] (B : usr → Finset X) (M R : ℝ) :
    IsExactMACCAchievable L K Γ N B M R ↔
      ∃ (F : ℕ) (A : Type) (_ : Fintype A) (_ : Nontrivial A)
        (S : MACCScheme L K Γ N F B A), S.Realizes M R := by rfl

/-- Epsilon-achievability of `(M, R)` for an MACC system with topology `B : usr → Finset X`. -/
@[nolint defsWithUnderscore]
def IsMACCAchievable (L K Γ N : ℕ) {X usr : Type*} [Fintype X] [Fintype usr]
    (B : usr → Finset X) (M R : ℝ) : Prop :=
  0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → IsExactMACCAchievable L K Γ N B M (R + ε)

@[simp, grind =] theorem isMACCAchievable_iff (L K Γ N : ℕ) {X usr : Type*} [Fintype X]
    [Fintype usr] (B : usr → Finset X) (M R : ℝ) :
    IsMACCAchievable L K Γ N B M R ↔
      0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → IsExactMACCAchievable L K Γ N B M (R + ε) := by rfl

/-- Exact MACC achievability implies epsilon-achievability. -/
theorem IsExactMACCAchievable.isMACCAchievable {L K Γ N : ℕ} {X usr : Type*} [Fintype X]
    [Fintype usr] {B : usr → Finset X} {M R : ℝ}
    (h : IsExactMACCAchievable L K Γ N B M R) : IsMACCAchievable L K Γ N B M R := by
  rcases h with ⟨F, A, hA, hnt, S, hS⟩
  exact ⟨(MACCScheme.realizes_iff _ _ _).mp hS |>.1,
    fun ε hε ↦ ⟨F, A, hA, hnt, S, hS.mono le_rfl (by linarith)⟩⟩

/-- Monotonicity of `IsExactMACCAchievable`. -/
theorem IsExactMACCAchievable.mono {L K Γ N : ℕ} {X usr : Type*} [Fintype X] [Fintype usr]
    {B : usr → Finset X} {M M' R R' : ℝ}
    (h : IsExactMACCAchievable L K Γ N B M R) (hM : M ≤ M') (hR : R ≤ R') :
    IsExactMACCAchievable L K Γ N B M' R' := by
  rcases h with ⟨F, A, hA, hnt, S, hS⟩; exact ⟨F, A, hA, hnt, S, hS.mono hM hR⟩

/-- Monotonicity of `IsMACCAchievable`. -/
theorem IsMACCAchievable.mono {L K Γ N : ℕ} {X usr : Type*} [Fintype X] [Fintype usr]
    {B : usr → Finset X} {M M' R R' : ℝ}
    (h : IsMACCAchievable L K Γ N B M R) (hM : M ≤ M') (hR : R ≤ R') :
    IsMACCAchievable L K Γ N B M' R' := by
  rw [isMACCAchievable_iff] at h ⊢
  exact ⟨le_trans h.1 hM, fun ε hε ↦ (h.2 ε hε).mono hM (by linarith)⟩

/-- Constructs `IsExactMACCAchievable` from any finite-alphabet MACC scheme. -/
theorem IsExactMACCAchievable.of_scheme {L K Γ N F : ℕ} {X usr : Type*} [Fintype X]
    [Fintype usr] {B : usr → Finset X} {A : Type*} [Finite A] [Nontrivial A]
    (S : MACCScheme L K Γ N F B A) {M R : ℝ} (hS : S.Realizes M R) :
    IsExactMACCAchievable L K Γ N B M R := by
  obtain ⟨n, ⟨eA⟩⟩ := Finite.exists_equiv_fin A
  exact ⟨F, Fin n, inferInstance, eA.injective.nontrivial, S.mapAlphabet eA, hS.mapAlphabet eA⟩

/-! ### 2. Three-array MACC schemes and Vandermonde MDS multicast compression -/

/-- Node-placement array `C`, represented as an `F × Γ` boolean matrix. -/
@[nolint defsWithUnderscore]
abbrev NodePlacementArray (row X : Type*) := Matrix row X Bool

/-- User-retrieve array `U`, represented as an `F × K` boolean matrix. -/
@[nolint defsWithUnderscore]
abbrev UserRetrieveArray (row usr : Type*) := Matrix row usr Bool

/-- Induced user-retrieve array from node-placement array `C` and access topology `B`. -/
@[nolint defsWithUnderscore]
def inducedRetrieveArray {row X usr : Type*} (C : NodePlacementArray row X)
    (B : usr → Finset X) : UserRetrieveArray row usr :=
  Matrix.of fun j u ↦ by classical exact decide (∃ x ∈ B u, C j x = true)

@[simp]
theorem inducedRetrieveArray_apply {row X usr : Type*} (C : NodePlacementArray row X)
    (B : usr → Finset X) (j : row) (u : usr) :
    inducedRetrieveArray C B j u = true ↔ ∃ x ∈ B u, C j x = true := by
  classical simp [inducedRetrieveArray]

/-- Explicit `F`-division MACC scheme induced by a node-placement array `C` and a user-delivery
array `Q` satisfying the Latin-star C3 condition. -/
@[nolint defsWithUnderscore]
noncomputable def maccSchemeOfThreeArrays {L K Γ N F S : ℕ} {row X usr : Type*}
    [Fintype row] [Fintype X] [Fintype usr] {B : usr → Finset X}
    (C : NodePlacementArray row X) (Q : Matrix row usr (PDAEntry (Fin S)))
    (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K) (hF : Fintype.card row = F)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hF_pos : 0 < F) (hB : ∀ u : usr, #(B u) = L)
    (hQstar : ∀ j u, Q j u = .star ↔ inducedRetrieveArray C B j u = true)
    (hC3 : ∀ (j₁ j₂ : row) (u₁ u₂ : usr) (s : Fin S),
      (j₁, u₁) ≠ (j₂, u₂) → Q j₁ u₁ = .msg s → Q j₂ u₂ = .msg s →
      j₁ ≠ j₂ ∧ u₁ ≠ u₂ ∧ Q j₁ u₂ = .star ∧ Q j₂ u₁ = .star)
    {A : Type*} [AddCommGroup A] : MACCScheme L K Γ N F B A :=
  let eRow : row ≃ Fin F := Fintype.equivFinOfCardEq hF
  let nodeRows (x : X) : Finset row := Finset.univ.filter fun j : row ↦ C j x = true
  let eNode (x : X) : Fin (N * #(nodeRows x)) ≃ Fin N × nodeRows x :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe])).symm
  { card_nodes := hΓ, card_users := hK, pos_K := hK_pos, pos_N := hN_pos, pos_F := hF_pos
    card_access := hB, nodeCacheSize := fun x ↦ N * #(nodeRows x)
    placeNode := fun x W i ↦ W (eNode x i).1 (eRow (eNode x i).2.1), broadcastLen := fun _ ↦ S
    deliver := fun d W s ↦
      ∑ ju ∈ Finset.univ.filter (fun ju : row × usr ↦ Q ju.1 ju.2 = .msg s),
        W (d ju.2) (eRow ju.1)
    decode := fun u d z b l ↦
      let j := eRow.symm l
      match h : Q j u with
      | .star =>
          have hj := (inducedRetrieveArray_apply C B j u).mp ((hQstar j u).mp h)
          let x := Classical.choose hj; let hx := Classical.choose_spec hj
          z ⟨x, hx.1⟩ ((eNode x).symm (d u, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩⟩))
      | .msg s =>
          let rem : Finset (row × usr) := by
            classical exact (Finset.univ.filter (fun ju : row × usr ↦
              Q ju.1 ju.2 = .msg s)).erase (j, u)
          b s - ∑ ju ∈ rem,
            if h' : Q ju.1 u = .star then
              have hj' := (inducedRetrieveArray_apply C B ju.1 u).mp ((hQstar ju.1 u).mp h')
              let x := Classical.choose hj'; let hx := Classical.choose_spec hj'
              z ⟨x, hx.1⟩ ((eNode x).symm (d ju.2,
                ⟨ju.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩⟩))
            else 0
    decode_correct := fun W d u ↦ by
      ext l
      exact c3_decode_eq Q hC3 eRow W d u
        (fun n j' h' ↦ by
          have hj' := (inducedRetrieveArray_apply C B j' u).mp ((hQstar j' u).mp h')
          let x := Classical.choose hj'; let hx := Classical.choose_spec hj'
          exact W (eNode x ((eNode x).symm (n, ⟨j', Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hx.2⟩⟩))).1 (eRow (eNode x ((eNode x).symm (n, ⟨j',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩⟩))).2.1))
        (fun n j' h' ↦ by simp) l }

/-- Cache-node capacity bound for `maccSchemeOfThreeArrays`. -/
theorem maccSchemeOfThreeArrays_nodeCacheSize_le {L K Γ N F Z_node S : ℕ} {row X usr : Type*}
    [Fintype row] [Fintype X] [Fintype usr] {B : usr → Finset X} (C : NodePlacementArray row X)
    (Q : Matrix row usr (PDAEntry (Fin S))) (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K)
    (hF : Fintype.card row = F) (hK_pos : 0 < K) (hN_pos : 0 < N) (hF_pos : 0 < F)
    (hB : ∀ u : usr, #(B u) = L)
    (hC_col : ∀ x : X, #(Finset.univ.filter fun j : row ↦ C j x = true) ≤ Z_node)
    (hQstar : ∀ j u, Q j u = .star ↔ inducedRetrieveArray C B j u = true)
    (hC3 : ∀ (j₁ j₂ : row) (u₁ u₂ : usr) (s : Fin S), (j₁, u₁) ≠ (j₂, u₂) →
      Q j₁ u₁ = .msg s → Q j₂ u₂ = .msg s →
      j₁ ≠ j₂ ∧ u₁ ≠ u₂ ∧ Q j₁ u₂ = .star ∧ Q j₂ u₁ = .star)
    {A : Type*} [AddCommGroup A] (x : X) :
    (maccSchemeOfThreeArrays C Q hΓ hK hF hK_pos hN_pos hF_pos hB hQstar hC3
      (A := A)).nodeCacheSize x ≤ N * Z_node :=
  Nat.mul_le_mul_left N (hC_col x)

@[simp] theorem maccSchemeOfThreeArrays_broadcastLen {L K Γ N F S : ℕ} {row X usr : Type*}
    [Fintype row] [Fintype X] [Fintype usr] {B : usr → Finset X} (C : NodePlacementArray row X)
    (Q : Matrix row usr (PDAEntry (Fin S))) (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K)
    (hF : Fintype.card row = F) (hK_pos : 0 < K) (hN_pos : 0 < N) (hF_pos : 0 < F)
    (hB : ∀ u : usr, #(B u) = L)
    (hQstar : ∀ j u, Q j u = .star ↔ inducedRetrieveArray C B j u = true)
    (hC3 : ∀ (j₁ j₂ : row) (u₁ u₂ : usr) (s : Fin S), (j₁, u₁) ≠ (j₂, u₂) →
      Q j₁ u₁ = .msg s → Q j₂ u₂ = .msg s →
      j₁ ≠ j₂ ∧ u₁ ≠ u₂ ∧ Q j₁ u₂ = .star ∧ Q j₂ u₁ = .star)
    {A : Type*} [AddCommGroup A] (d : usr → Fin N) :
    (maccSchemeOfThreeArrays C Q hΓ hK hF hK_pos hN_pos hF_pos hB hQstar hC3
      (A := A)).broadcastLen d = S := by rfl

/-- Exact memory-load realization of `maccSchemeOfThreeArrays`. -/
theorem maccSchemeOfThreeArrays_realizes {L K Γ N F Z_node S : ℕ} {row X usr : Type*}
    [Fintype row] [Fintype X] [Fintype usr] {B : usr → Finset X} (C : NodePlacementArray row X)
    (Q : Matrix row usr (PDAEntry (Fin S))) (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K)
    (hF : Fintype.card row = F) (hK_pos : 0 < K) (hN_pos : 0 < N) (hF_pos : 0 < F)
    (hB : ∀ u : usr, #(B u) = L)
    (hC_col : ∀ x : X, #(Finset.univ.filter fun j : row ↦ C j x = true) ≤ Z_node)
    (hQstar : ∀ j u, Q j u = .star ↔ inducedRetrieveArray C B j u = true)
    (hC3 : ∀ (j₁ j₂ : row) (u₁ u₂ : usr) (s : Fin S), (j₁, u₁) ≠ (j₂, u₂) →
      Q j₁ u₁ = .msg s → Q j₂ u₂ = .msg s →
      j₁ ≠ j₂ ∧ u₁ ≠ u₂ ∧ Q j₁ u₂ = .star ∧ Q j₂ u₁ = .star)
    {A : Type*} [AddCommGroup A] :
    (maccSchemeOfThreeArrays C Q hΓ hK hF hK_pos hN_pos hF_pos hB hQstar hC3
      (A := A)).Realizes ((Z_node : ℝ) / (F : ℝ) * (N : ℝ)) ((S : ℝ) / (F : ℝ)) := by
  have hF_ne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_pos.ne'
  refine ⟨by positivity, fun x ↦ ?_, (MACCScheme.worstCaseLoad_eq_of_forall_eq _ fun _ ↦ rfl).le⟩
  have hle : ((maccSchemeOfThreeArrays C Q hΓ hK hF hK_pos hN_pos hF_pos hB hQstar hC3
      (A := A)).nodeCacheSize x : ℝ) ≤ (N : ℝ) * (Z_node : ℝ) := by
    exact_mod_cast maccSchemeOfThreeArrays_nodeCacheSize_le C Q hΓ hK hF hK_pos hN_pos hF_pos
      hB hC_col hQstar hC3 x
  exact (show (N : ℝ) * (Z_node : ℝ) = (Z_node : ℝ) / (F : ℝ) * (N : ℝ) * (F : ℝ) by
    field_simp) ▸ hle

private lemma mds_decode_eq {Fq I : Type*} [Field Fq] [Fintype I] [DecidableEq I]
    {α : I → Fq} (hα : Function.Injective α) {known : Finset I} {s' : ℕ}
    (hs'_card : s' ≤ #known) (v : I → Fq) :
    let U := Finset.univ \ known; let m := #U
    have hm : m ≤ Fintype.card I - s' := by
      have hU : m = Fintype.card I - #known := by
        simpa [m, U, Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ known)
      exact hU ▸ Nat.sub_le_sub_left hs'_card (Fintype.card I)
    let eU : Fin m ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let V : Matrix (Fin m) (Fin m) Fq := Matrix.vandermonde fun j ↦ α (eU j).1
    let b : Fin (Fintype.card I - s') → Fq := fun r ↦ ∑ i : I, v i * (α i) ^ (r : ℕ)
    let rhs : Fin m → Fq := fun r ↦
      b (Fin.castLE hm r) - ∑ i ∈ known.attach, v i.1 * (α i.1) ^ (r : ℕ)
    let unk := Matrix.mulVec (V.transpose)⁻¹ rhs
    (fun i ↦ if hi : i ∈ known then v i
      else unk (eU.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)) = v := by
  intro U m hm eU V b rhs unk
  have hdet : V.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hα.comp (Subtype.val_injective.comp eU.injective)
  have hrhs : rhs = V.transpose.mulVec (fun j ↦ v (eU j).1) := by
    ext r; simp only [rhs, b, Fin.val_castLE]
    have hsplit : ∑ i : I, v i * (α i) ^ (r : ℕ) =
        ∑ i ∈ U, v i * (α i) ^ (r : ℕ) + ∑ i ∈ known, v i * (α i) ^ (r : ℕ) := by simp [U]
    rw [hsplit, Finset.sum_attach known (fun i ↦ v i * (α i) ^ (r : ℕ)), add_sub_cancel_right,
      Matrix.mulVec, dotProduct,
      show ∑ i ∈ U, v i * (α i) ^ (r : ℕ) = ∑ x : U, v x.1 * (α x.1) ^ (r : ℕ) from
        (Finset.sum_coe_sort U _).symm,
      ← Fintype.sum_equiv eU (fun j : Fin m ↦ V.transpose r j * v (eU j).1)
        (fun x : U ↦ v x.1 * (α x.1) ^ (r : ℕ)) fun j ↦ by simp [V, mul_comm]]
  have hunk : unk = fun j ↦ v (eU j).1 := by
    dsimp [unk]; rw [hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit,
      Matrix.one_mulVec]
  ext i; by_cases hi : i ∈ known <;> simp [hi, hunk]

/-- Vandermonde MDS linear-multicast compression construction over a finite field `Fq`. -/
@[nolint defsWithUnderscore]
noncomputable def maccSchemeOfMDSCompression {L K Γ N F s' : ℕ} {row X usr I Fq : Type*}
    [Fintype row] [Fintype X] [Fintype usr] [Fintype I] [DecidableEq I] [Field Fq]
    {B : usr → Finset X} (C : NodePlacementArray row X)
    (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K) (hF : Fintype.card row = F)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hF_pos : 0 < F) (hB : ∀ u : usr, #(B u) = L)
    (α : I → Fq) (hα : Function.Injective α)
    (msg : (usr → Fin N) → (Fin N → row → Fq) → (I → Fq))
    (rec : (usr → Fin N) → ∀ u : usr,
      (Fin N → {j : row // ∃ x ∈ B u, C j x = true} → Fq) → (I → Fq) → (row → Fq))
    (hrec : ∀ d u (W : Fin N → row → Fq), rec d u (fun n j ↦ W n j.1) (msg d W) = W (d u))
    (known : (usr → Fin N) → usr → Finset I) (hk_card : ∀ d u, s' ≤ #(known d u))
    (comp : ∀ (d : usr → Fin N) (u : usr),
      (Fin N → {j : row // ∃ x ∈ B u, C j x = true} → Fq) → (known d u → Fq))
    (hcomp : ∀ d u (W : Fin N → row → Fq), comp d u (fun n j ↦ W n j.1) = fun i ↦ msg d W i.1) :
    MACCScheme L K Γ N F B Fq :=
  let eRow : row ≃ Fin F := Fintype.equivFinOfCardEq hF
  let nodeRows (x : X) : Finset row := Finset.univ.filter fun j : row ↦ C j x = true
  let eNode (x : X) : Fin (N * #(nodeRows x)) ≃ Fin N × nodeRows x :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe])).symm
  { card_nodes := hΓ, card_users := hK, pos_K := hK_pos, pos_N := hN_pos, pos_F := hF_pos
    card_access := hB, nodeCacheSize := fun x ↦ N * #(nodeRows x)
    placeNode := fun x W i ↦ W (eNode x i).1 (eRow (eNode x i).2.1)
    broadcastLen := fun _ ↦ Fintype.card I - s'
    deliver := fun d W r ↦ ∑ i : I, msg d (fun n j ↦ W n (eRow j)) i * (α i) ^ (r : ℕ)
    decode := fun u d z b l ↦
      let loc : Fin N → {j : row // ∃ x ∈ B u, C j x = true} → Fq := fun n j ↦
        let x := Classical.choose j.2; let hx := Classical.choose_spec j.2
        z ⟨x, hx.1⟩ ((eNode x).symm (n, ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩⟩))
      let knownVals := comp d u loc
      let U := Finset.univ \ known d u
      let hm : #U ≤ Fintype.card I - s' := by
        have hU : #U = Fintype.card I - #(known d u) := by
          simpa [U, Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ _)
        exact hU ▸ Nat.sub_le_sub_left (hk_card d u) (Fintype.card I)
      let eU : Fin #U ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
      let V : Matrix (Fin #U) (Fin #U) Fq := Matrix.vandermonde fun j ↦ α (eU j).1
      let rhs : Fin #U → Fq := fun r ↦
        b (Fin.castLE hm r) - ∑ i ∈ (known d u).attach, knownVals i * (α i.1) ^ (r : ℕ)
      let unk := Matrix.mulVec (V.transpose)⁻¹ rhs
      let msgEst : I → Fq := fun i ↦
        if hi : i ∈ known d u then knownVals ⟨i, hi⟩
        else unk (eU.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      rec d u loc msgEst (eRow.symm l)
    decode_correct := fun W d u ↦ by
      ext l
      let W' : Fin N → row → Fq := fun n j ↦ W n (eRow j)
      have hloc : (fun n (j : {j : row // ∃ x ∈ B u, C j x = true}) ↦
          let x := Classical.choose j.2; let hx := Classical.choose_spec j.2
          W (eNode x ((eNode x).symm (n, ⟨j.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hx.2⟩⟩))).1 (eRow (eNode x ((eNode x).symm (n,
            ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩⟩))).2.1)) =
          fun n j ↦ W' n j.1 := by ext n j; simp [W']
      dsimp only; rw [hloc, hcomp d u W']
      have hmsg := mds_decode_eq hα (hk_card d u) (msg d W')
      dsimp only at hmsg; rw [hmsg, hrec d u W']; simp [W'] }

/-- Exact memory-load realization of `maccSchemeOfMDSCompression`. -/
theorem maccSchemeOfMDSCompression_realizes {L K Γ N F Z_node s' : ℕ}
    {row X usr I Fq : Type*} [Fintype row] [Fintype X] [Fintype usr] [Fintype I]
    [DecidableEq I] [Field Fq] {B : usr → Finset X} (C : NodePlacementArray row X)
    (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K) (hF : Fintype.card row = F)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hF_pos : 0 < F) (hB : ∀ u : usr, #(B u) = L)
    (hC_col : ∀ x : X, #(Finset.univ.filter fun j : row ↦ C j x = true) ≤ Z_node)
    (α : I → Fq) (hα : Function.Injective α)
    (msg : (usr → Fin N) → (Fin N → row → Fq) → (I → Fq))
    (rec : (usr → Fin N) → ∀ u : usr,
      (Fin N → {j : row // ∃ x ∈ B u, C j x = true} → Fq) → (I → Fq) → (row → Fq))
    (hrec : ∀ d u (W : Fin N → row → Fq), rec d u (fun n j ↦ W n j.1) (msg d W) = W (d u))
    (known : (usr → Fin N) → usr → Finset I) (hk_card : ∀ d u, s' ≤ #(known d u))
    (comp : ∀ (d : usr → Fin N) (u : usr),
      (Fin N → {j : row // ∃ x ∈ B u, C j x = true} → Fq) → (known d u → Fq))
    (hcomp : ∀ d u (W : Fin N → row → Fq), comp d u (fun n j ↦ W n j.1) = fun i ↦ msg d W i.1) :
    (maccSchemeOfMDSCompression C hΓ hK hF hK_pos hN_pos hF_pos hB α hα msg rec hrec known
      hk_card comp hcomp).Realizes
      ((Z_node : ℝ) / (F : ℝ) * (N : ℝ)) (((Fintype.card I - s' : ℕ) : ℝ) / (F : ℝ)) := by
  have hF_ne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_pos.ne'
  refine ⟨by positivity, fun x ↦ ?_,
    (MACCScheme.worstCaseLoad_eq_of_forall_eq _ fun _ ↦ rfl).le⟩
  have hle : ((maccSchemeOfMDSCompression C hΓ hK hF hK_pos hN_pos hF_pos hB α hα msg rec hrec
      known hk_card comp hcomp).nodeCacheSize x : ℝ) ≤ (N : ℝ) * (Z_node : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left N (hC_col x)
  exact (show (N : ℝ) * (Z_node : ℝ) = (Z_node : ℝ) / (F : ℝ) * (N : ℝ) * (F : ℝ) by
    field_simp) ▸ hle

/-! ### 3. Memory-sharing combinations, lower convex envelope, and zero-memory anchor -/

private lemma finComb_card_pack {m : ℕ} (F w : Fin m → ℕ) :
    Fintype.card (Σ i : Fin m, Fin (w i) × Fin (∏ j ∈ Finset.univ.erase i, F j) × Fin (F i)) =
      (∑ i : Fin m, w i) * ∏ j : Fin m, F j := by
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have hmul : ∀ i : Fin m, (∏ j ∈ Finset.univ.erase i, F j) * F i = ∏ j : Fin m, F j := fun i ↦ by
    rw [mul_comm, Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)]
  simp_rw [hmul, ← Finset.sum_mul]

private lemma finComb_card_sigma {m : ℕ} (F w g : Fin m → ℕ) :
    Fintype.card (Σ i : Fin m, Fin (w i) × Fin (∏ j ∈ Finset.univ.erase i, F j) × Fin (g i)) =
      ∑ i : Fin m, w i * (∏ j ∈ Finset.univ.erase i, F j) * g i := by
  simp [Fintype.card_sigma, Fintype.card_prod, mul_assoc]

/-- Finite `ℕ`-weighted multi-point product MACC scheme over `(i : Fin m)`. -/
@[nolint defsWithUnderscore]
noncomputable def MACCScheme.finComb {L K Γ N m : ℕ} {X usr : Type*} [Fintype X] [Fintype usr]
    {B : usr → Finset X} {A : Type*} (hm : 1 ≤ m) {F : Fin m → ℕ}
    (S : ∀ i : Fin m, MACCScheme L K Γ N (F i) B A) (w : Fin m → ℕ)
    (hw : 0 < ∑ i : Fin m, w i) :
    MACCScheme L K Γ N ((∑ i : Fin m, w i) * ∏ i : Fin m, F i) B A :=
  let i₀ : Fin m := ⟨0, hm⟩
  let Q (i : Fin m) : ℕ := ∏ j ∈ Finset.univ.erase i, F j
  let ePack : Fin ((∑ i : Fin m, w i) * ∏ i : Fin m, F i) ≃
      Σ i : Fin m, Fin (w i) × Fin (Q i) × Fin (F i) :=
    Fintype.equivOfCardEq (by simp [finComb_card_pack F w, Q])
  let eCache (x : X) : Fin (∑ i : Fin m, w i * Q i * (S i).nodeCacheSize x) ≃
      Σ i : Fin m, Fin (w i) × Fin (Q i) × Fin ((S i).nodeCacheSize x) :=
    Fintype.equivOfCardEq (by simp [finComb_card_sigma F w (fun i ↦ (S i).nodeCacheSize x), Q])
  let eBcast (d : usr → Fin N) : Fin (∑ i : Fin m, w i * Q i * (S i).broadcastLen d) ≃
      Σ i : Fin m, Fin (w i) × Fin (Q i) × Fin ((S i).broadcastLen d) :=
    Fintype.equivOfCardEq (by simp [finComb_card_sigma F w (fun i ↦ (S i).broadcastLen d), Q])
  { card_nodes := (S i₀).card_nodes, card_users := (S i₀).card_users
    pos_K := (S i₀).pos_K, pos_N := (S i₀).pos_N
    pos_F := Nat.mul_pos hw (Finset.prod_pos fun i _ ↦ (S i).pos_F)
    card_access := (S i₀).card_access
    nodeCacheSize := fun x ↦ ∑ i : Fin m, w i * Q i * (S i).nodeCacheSize x
    placeNode := fun x W idx ↦
      let p := eCache x idx
      (S p.1).placeNode x (fun n f ↦ W n (ePack.symm ⟨p.1, p.2.1, p.2.2.1, f⟩)) p.2.2.2
    broadcastLen := fun d ↦ ∑ i : Fin m, w i * Q i * (S i).broadcastLen d
    deliver := fun d W idx ↦
      let p := eBcast d idx
      (S p.1).deliver d (fun n f ↦ W n (ePack.symm ⟨p.1, p.2.1, p.2.2.1, f⟩)) p.2.2.2
    decode := fun u d z b idx ↦
      let p := ePack idx
      (S p.1).decode u d (fun x c ↦ z x ((eCache x.1).symm ⟨p.1, p.2.1, p.2.2.1, c⟩))
        (fun k ↦ b ((eBcast d).symm ⟨p.1, p.2.1, p.2.2.1, k⟩)) p.2.2.2
    decode_correct := fun W d u ↦ by
      ext idx; dsimp only; set p := ePack idx
      have hz : (fun (x : B u) (c : Fin ((S p.1).nodeCacheSize x.1)) ↦
          let q := eCache x.1 ((eCache x.1).symm ⟨p.1, p.2.1, p.2.2.1, c⟩)
          (S q.1).placeNode x.1 (fun n f' ↦ W n (ePack.symm ⟨q.1, q.2.1, q.2.2.1, f'⟩))
            q.2.2.2) = fun x c ↦ (S p.1).placeNode x.1
            (fun n f' ↦ W n (ePack.symm ⟨p.1, p.2.1, p.2.2.1, f'⟩)) c := by
        ext x c; exact congrArg (fun q : (Σ i, Fin (w i) × Fin (Q i) ×
          Fin ((S i).nodeCacheSize x.1)) ↦ (S q.1).placeNode x.1 (fun n f' ↦
          W n (ePack.symm ⟨q.1, q.2.1, q.2.2.1, f'⟩)) q.2.2.2)
          ((eCache x.1).apply_symm_apply ⟨p.1, p.2.1, p.2.2.1, c⟩)
      have hb : (fun k : Fin ((S p.1).broadcastLen d) ↦
          let q := eBcast d ((eBcast d).symm ⟨p.1, p.2.1, p.2.2.1, k⟩)
          (S q.1).deliver d (fun n f' ↦ W n (ePack.symm ⟨q.1, q.2.1, q.2.2.1, f'⟩)) q.2.2.2) =
          fun k ↦ (S p.1).deliver d (fun n f' ↦ W n (ePack.symm ⟨p.1, p.2.1, p.2.2.1, f'⟩)) k := by
        ext k; exact congrArg (fun q : (Σ i, Fin (w i) × Fin (Q i) ×
          Fin ((S i).broadcastLen d)) ↦ (S q.1).deliver d (fun n f' ↦
          W n (ePack.symm ⟨q.1, q.2.1, q.2.2.1, f'⟩)) q.2.2.2)
          ((eBcast d).apply_symm_apply ⟨p.1, p.2.1, p.2.2.1, k⟩)
      rw [hz, hb]
      have hdec := congrFun ((S p.1).decode_correct
        (fun n f' ↦ W n (ePack.symm ⟨p.1, p.2.1, p.2.2.1, f'⟩)) d u) p.2.2.2
      have hp : ePack.symm ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ = idx := by simp [p]
      rw [hp] at hdec; exact hdec }

private lemma finComb_weighted_sum_le {m : ℕ} (F w g : Fin m → ℕ) (vals : Fin m → ℝ)
    (hw : 0 < ∑ i : Fin m, w i) (hg : ∀ i, (g i : ℝ) ≤ vals i * (F i : ℝ)) :
    ((∑ i : Fin m, w i * (∏ j ∈ Finset.univ.erase i, F j) * g i : ℕ) : ℝ) ≤
      (∑ i : Fin m, (w i : ℝ) / (∑ j : Fin m, w j : ℝ) * vals i) *
        ((∑ i : Fin m, w i) * ∏ j : Fin m, F j : ℝ) := by
  let W : ℝ := (∑ j : Fin m, w j : ℝ); let P : ℝ := (∏ j : Fin m, F j : ℝ)
  have hW_ne : W ≠ 0 := by dsimp only [W]; exact_mod_cast hw.ne'
  have h1 : ((∑ i : Fin m, w i * (∏ j ∈ Finset.univ.erase i, F j) * g i : ℕ) : ℝ) ≤
      ∑ i : Fin m, (w i : ℝ) * (∏ j ∈ Finset.univ.erase i, F j : ℝ) * (vals i * (F i : ℝ)) := by
    push_cast; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i) (by positivity)
  have hFP : ∀ i : Fin m, (∏ j ∈ Finset.univ.erase i, F j : ℝ) * (F i : ℝ) = P := fun i ↦ by
    have h := Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i)
    have h' : (∏ j ∈ Finset.univ.erase i, F j) * F i = ∏ j : Fin m, F j := mul_comm (F i) _ ▸ h
    dsimp only [P]; exact_mod_cast h'
  have h2 : ∑ i : Fin m, (w i : ℝ) * (∏ j ∈ Finset.univ.erase i, F j : ℝ) * (vals i * (F i : ℝ)) =
      (∑ i : Fin m, (w i : ℝ) / W * vals i) * (W * P) := by
    calc
      ∑ i : Fin m, (w i : ℝ) * (∏ j ∈ Finset.univ.erase i, F j : ℝ) * (vals i * (F i : ℝ))
          = ∑ i : Fin m, (w i : ℝ) * vals i * ((∏ j ∈ Finset.univ.erase i, F j : ℝ) * (F i : ℝ)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin m, (w i : ℝ) * vals i * P := Finset.sum_congr rfl fun i _ ↦ by rw [hFP i]
      _ = (∑ i : Fin m, (w i : ℝ) / W * vals i) * (W * P) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by field_simp
  have hcast : ((∑ i : Fin m, w i) * ∏ j : Fin m, F j : ℝ) = W * P := by push_cast; rfl
  rw [hcast]; exact h1.trans_eq h2

/-- Weighted memory-load realization of `MACCScheme.finComb`. -/
theorem MACCScheme.finComb_realizes {L K Γ N m : ℕ} {X usr : Type*} [Fintype X] [Fintype usr]
    {B : usr → Finset X} {A : Type*} (hm : 1 ≤ m) {F : Fin m → ℕ}
    (S : ∀ i : Fin m, MACCScheme L K Γ N (F i) B A) (w : Fin m → ℕ)
    (hw : 0 < ∑ i : Fin m, w i) {M R : Fin m → ℝ}
    (hS : ∀ i : Fin m, (S i).Realizes (M i) (R i)) :
    (MACCScheme.finComb hm S w hw).Realizes
      (∑ i : Fin m, (w i : ℝ) / (∑ j : Fin m, w j : ℝ) * M i)
      (∑ i : Fin m, (w i : ℝ) / (∑ j : Fin m, w j : ℝ) * R i) := by
  have hF_tot : (0 : ℝ) < ((∑ i : Fin m, w i) * ∏ j : Fin m, F j : ℕ) := by
    exact_mod_cast Nat.mul_pos hw (Finset.prod_pos fun i _ ↦ (S i).pos_F)
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg (w i))
      (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (w j))) (hS i).1,
    fun x ↦ by simpa [MACCScheme.finComb] using
      finComb_weighted_sum_le F w (fun i ↦ (S i).nodeCacheSize x) M hw fun i ↦ (hS i).2.1 x,
    MACCScheme.worstCaseLoad_le_of_forall_le _ fun d ↦ by
      rw [div_le_iff₀ hF_tot]
      simpa [MACCScheme.finComb] using
        finComb_weighted_sum_le F w (fun i ↦ (S i).broadcastLen d) R hw fun i ↦
          (div_le_iff₀ (Nat.cast_pos.mpr (S i).pos_F)).mp
            ((S i).broadcastLen_div_le_worstCaseLoad d |>.trans (hS i).2.2)⟩

/-- Explicit `b * F₁ * F₂`-division rational convex combination of two MACC schemes. -/
@[nolint defsWithUnderscore]
noncomputable def MACCScheme.ratConvexComb {L K Γ N F₁ F₂ : ℕ} {X usr : Type*} [Fintype X]
    [Fintype usr] {B : usr → Finset X} {A : Type*}
    (S₁ : MACCScheme L K Γ N F₁ B A) (S₂ : MACCScheme L K Γ N F₂ B A)
    {a b : ℕ} (ha : a ≤ b) (hb : 0 < b) : MACCScheme L K Γ N (b * F₁ * F₂) B A :=
  let F : Fin 2 → ℕ := ![F₁, F₂]
  let S : ∀ i : Fin 2, MACCScheme L K Γ N (F i) B A := fun i ↦ match i with | 0 => S₁ | 1 => S₂
  let w : Fin 2 → ℕ := ![a, b - a]
  have hw : 0 < ∑ i : Fin 2, w i := by simpa [w, Fin.sum_univ_two, Nat.add_sub_of_le ha] using hb
  have hF : (∑ i : Fin 2, w i) * ∏ i : Fin 2, F i = b * F₁ * F₂ := by
    simp [w, F, Fin.sum_univ_two, Fin.prod_univ_two, Nat.add_sub_of_le ha, mul_assoc]
  (MACCScheme.finComb (by decide : 1 ≤ 2) S w hw).castDiv hF

/-- Rational convex combination realization for `MACCScheme.ratConvexComb`. -/
theorem MACCScheme.ratConvexComb_realizes {L K Γ N F₁ F₂ : ℕ} {X usr : Type*} [Fintype X]
    [Fintype usr] {B : usr → Finset X} {A : Type*}
    (S₁ : MACCScheme L K Γ N F₁ B A) (S₂ : MACCScheme L K Γ N F₂ B A)
    {a b : ℕ} (ha : a ≤ b) (hb : 0 < b) {M₁ M₂ R₁ R₂ : ℝ}
    (h1 : S₁.Realizes M₁ R₁) (h2 : S₂.Realizes M₂ R₂) :
    (S₁.ratConvexComb S₂ ha hb).Realizes
      ((a : ℝ) / (b : ℝ) * M₁ + (1 - (a : ℝ) / (b : ℝ)) * M₂)
      ((a : ℝ) / (b : ℝ) * R₁ + (1 - (a : ℝ) / (b : ℝ)) * R₂) := by
  let F : Fin 2 → ℕ := ![F₁, F₂]
  let S : ∀ i : Fin 2, MACCScheme L K Γ N (F i) B A := fun i ↦ match i with | 0 => S₁ | 1 => S₂
  let w : Fin 2 → ℕ := ![a, b - a]
  have hw : 0 < ∑ i : Fin 2, w i := by simpa [w, Fin.sum_univ_two, Nat.add_sub_of_le ha] using hb
  have hsum : (∑ j : Fin 2, w j : ℝ) = (b : ℝ) := by
    exact_mod_cast show ∑ j : Fin 2, w j = b by simp [w, Fin.sum_univ_two, Nat.add_sub_of_le ha]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hsub : ((b - a : ℕ) : ℝ) / (b : ℝ) = 1 - (a : ℝ) / (b : ℝ) := by
    rw [Nat.cast_sub ha]; field_simp
  have hfin := MACCScheme.finComb_realizes (by decide : 1 ≤ 2) S w hw
    (M := ![M₁, M₂]) (R := ![R₁, R₂]) (fun i ↦ match i with | 0 => h1 | 1 => h2)
  have heqM : (∑ i : Fin 2, (w i : ℝ) / (∑ j : Fin 2, w j : ℝ) * ![M₁, M₂] i) =
      (a : ℝ) / (b : ℝ) * M₁ + (1 - (a : ℝ) / (b : ℝ)) * M₂ := by
    simp [Fin.sum_univ_two, hsum, w, hsub]
  have heqR : (∑ i : Fin 2, (w i : ℝ) / (∑ j : Fin 2, w j : ℝ) * ![R₁, R₂] i) =
      (a : ℝ) / (b : ℝ) * R₁ + (1 - (a : ℝ) / (b : ℝ)) * R₂ := by
    simp [Fin.sum_univ_two, hsum, w, hsub]
  rw [heqM, heqR] at hfin; exact hfin.castDiv _

private lemma convexHull_pair_coeffs {m : ℕ} {M_pt R_pt : Fin m → ℝ} {M R : ℝ}
    (hmem : (M, R) ∈ convexHull ℝ (Set.range fun i : Fin m ↦ (M_pt i, R_pt i))) :
    ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i : Fin m, c i = 1) ∧
      (∑ i : Fin m, c i * M_pt i = M) ∧ (∑ i : Fin m, c i * R_pt i = R) := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  obtain ⟨s, w₀, hw₀, hw₁, hs⟩ := hmem
  rw [Finset.affineCombination_eq_linear_combination s _ w₀ hw₁] at hs
  let c : Fin m → ℝ := fun i ↦ if i ∈ s then w₀ i else 0
  refine ⟨c, fun i ↦ by by_cases hi : i ∈ s <;> simp [c, hi, hw₀],
    by simpa [c, Finset.sum_ite_mem] using hw₁,
    by simpa [c, Finset.sum_ite_mem, smul_eq_mul, Prod.fst_sum] using congrArg Prod.fst hs,
    by simpa [c, Finset.sum_ite_mem, smul_eq_mul, Prod.snd_sum] using congrArg Prod.snd hs⟩

private lemma floor_weights_approx {m D : ℕ} (hm : 1 ≤ m) (hD : 0 < D) (i₀ : Fin m)
    {c : Fin m → ℝ} (hc_nn : ∀ i, 0 ≤ c i) (hc_sum : ∑ i : Fin m, c i = 1)
    (w : Fin m → ℕ) (hw_sum : ∑ i : Fin m, w i = D)
    (hw_ne : ∀ i ≠ i₀, w i = Nat.floor (c i * (D : ℝ))) (i : Fin m) :
    |(w i : ℝ) / (D : ℝ) - c i| ≤ (m : ℝ) / (D : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hterm : ∀ j ≠ i₀,
      0 ≤ c j - (w j : ℝ) / (D : ℝ) ∧ c j - (w j : ℝ) / (D : ℝ) ≤ 1 / (D : ℝ) := by
    intro j hj
    have h1 : (w j : ℝ) ≤ c j * (D : ℝ) :=
      hw_ne j hj ▸ Nat.floor_le (mul_nonneg (hc_nn j) hD_pos.le)
    have h2 : c j * (D : ℝ) < (w j : ℝ) + 1 := hw_ne j hj ▸ Nat.lt_floor_add_one (c j * (D : ℝ))
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hD_pos).mpr h1), ?_⟩
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hD_pos]; linarith
  by_cases hi : i = i₀
  · rw [hi]
    have hsum_eq : ∑ j : Fin m, ((w j : ℝ) / (D : ℝ) - c j) = 0 := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      have : (∑ x : Fin m, (w x : ℝ)) = (D : ℝ) := by exact_mod_cast hw_sum
      rw [this, div_self hD_pos.ne', hc_sum, sub_self]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum_eq
    have heq : (w i₀ : ℝ) / (D : ℝ) - c i₀ =
        ∑ j ∈ Finset.univ.erase i₀, (c j - (w j : ℝ) / (D : ℝ)) := by
      linarith [show ∑ j ∈ Finset.univ.erase i₀, ((w j : ℝ) / (D : ℝ) - c j) =
        -∑ j ∈ Finset.univ.erase i₀, (c j - (w j : ℝ) / (D : ℝ)) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [abs_of_nonneg (heq ▸ Finset.sum_nonneg fun j hj ↦ (hterm j (Finset.mem_erase.mp hj).1).1),
      heq]
    calc
      ∑ j ∈ Finset.univ.erase i₀, (c j - (w j : ℝ) / (D : ℝ))
          ≤ ∑ _j ∈ Finset.univ.erase i₀, (1 / (D : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ (hterm j (Finset.mem_erase.mp hj).1).2
      _ ≤ (m : ℝ) * (1 / (D : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.card_erase_le.trans (by simp))) (by positivity)
      _ = (m : ℝ) / (D : ℝ) := mul_one_div _ _
  · rcases hterm i hi with ⟨hnn, hub⟩; rw [abs_sub_comm, abs_of_nonneg hnn]
    exact hub.trans (div_le_div_of_nonneg_right hm1 hD_pos.le)

/-- Lower convex envelope theorem: every `(M, R)` in the convex hull of MACC-realized points
`(M_pt i, R_pt i)` over a common finite nontrivial alphabet `A` (with at least one zero-memory
anchor `M_pt i₀ = 0`) is MACC achievable. -/
theorem isMACCAchievable_of_mem_convexHull {L K Γ N m : ℕ} {X usr : Type*} [Fintype X]
    [Fintype usr] {B : usr → Finset X} {A : Type*} [Finite A] [Nontrivial A]
    (hm : 1 ≤ m) (M_pt R_pt : Fin m → ℝ)
    (hpts : ∀ i : Fin m, ∃ (F_i : ℕ) (S_i : MACCScheme L K Γ N F_i B A),
      S_i.Realizes (M_pt i) (R_pt i))
    (h0 : ∃ i₀ : Fin m, M_pt i₀ = 0)
    {M R : ℝ} (hmem : (M, R) ∈ convexHull ℝ (Set.range fun i : Fin m ↦ (M_pt i, R_pt i))) :
    IsMACCAchievable L K Γ N B M R := by
  classical
  let F : Fin m → ℕ := fun i ↦ Classical.choose (hpts i)
  let S : ∀ i : Fin m, MACCScheme L K Γ N (F i) B A :=
    fun i ↦ Classical.choose (Classical.choose_spec (hpts i))
  have hS : ∀ i : Fin m, (S i).Realizes (M_pt i) (R_pt i) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hpts i))
  obtain ⟨c, hc_nn, hc_sum, hc_M, hc_R⟩ := convexHull_pair_coeffs hmem
  obtain ⟨i₀, hi₀⟩ := h0
  refine ⟨hc_M ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_nn i) (hS i).1, fun ε hε ↦ ?_⟩
  let Bnd : ℝ := (m : ℝ) * ∑ i : Fin m, |R_pt i|
  let D : ℕ := Nat.floor (Bnd / ε) + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  let w_aux : Fin m → ℕ := fun i ↦ Nat.floor (c i * (D : ℝ))
  have hS_le : ∑ i ∈ Finset.univ.erase i₀, w_aux i ≤ D := by
    have hcast : ((∑ i ∈ Finset.univ.erase i₀, w_aux i : ℕ) : ℝ) ≤ (D : ℝ) := by
      push_cast
      exact (Finset.sum_le_sum fun i _ ↦
        Nat.floor_le (mul_nonneg (hc_nn i) (Nat.cast_nonneg D))).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun i ↦
          mul_nonneg (hc_nn i) (Nat.cast_nonneg D)).trans_eq
          (by rw [← Finset.sum_mul, hc_sum, one_mul]))
    exact_mod_cast hcast
  let w : Fin m → ℕ := fun i ↦ if i = i₀ then D - ∑ j ∈ Finset.univ.erase i₀, w_aux j else w_aux i
  have hw_sum : ∑ i : Fin m, w i = D := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)]
    have h_other : ∑ i ∈ Finset.univ.erase i₀, w i = ∑ j ∈ Finset.univ.erase i₀, w_aux j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [w, (Finset.mem_erase.mp hj).1]
    simp only [w, ↓reduceIte, h_other]; exact Nat.sub_add_cancel hS_le
  have hw_pos : 0 < ∑ i : Fin m, w i := hw_sum.symm ▸ hD_pos
  have hM_le : (∑ i : Fin m, (w i : ℝ) / (∑ j : Fin m, w j : ℝ) * M_pt i) ≤ M := by
    rw [← hc_M]; simp_rw [← Nat.cast_sum, hw_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · simp [hi, hi₀]
    · exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr hD_pos)).mpr (by
        simpa [w, hi, w_aux] using Nat.floor_le (mul_nonneg (hc_nn i) (Nat.cast_nonneg D))))
        (hS i).1
  have hR_le : (∑ i : Fin m, (w i : ℝ) / (∑ j : Fin m, w j : ℝ) * R_pt i) ≤ R + ε := by
    simp_rw [← Nat.cast_sum, hw_sum, ← hc_R]
    have hdiff := floor_weights_approx hm hD_pos i₀ hc_nn hc_sum w hw_sum
      (fun i hi ↦ by simp [w, hi, w_aux])
    have hsub : (∑ i : Fin m, (w i : ℝ) / (D : ℝ) * R_pt i) - ∑ i : Fin m, c i * R_pt i ≤
        Bnd / (D : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_le_sum fun _ _ ↦ by
        rw [← sub_mul]; exact (le_abs_self _).trans_eq (abs_mul _ _)).trans
        ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdiff i) (abs_nonneg _)).trans_eq
          (by rw [← Finset.mul_sum]; dsimp [Bnd]; ring))
    have hD_cast : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hBnd_lt : Bnd / (D : ℝ) < ε := by
      rw [div_lt_iff₀ hD_cast, show Bnd = (Bnd / ε) * ε by field_simp, mul_comm ε (D : ℝ)]
      exact mul_lt_mul_of_pos_right (by simpa [D] using Nat.lt_floor_add_one (Bnd / ε)) hε
    linarith
  exact IsExactMACCAchievable.of_scheme (MACCScheme.finComb hm S w hw_pos)
    ((MACCScheme.finComb_realizes hm S w hw_pos hS).mono hM_le hR_le)

/-- Trivial `1`-division zero-memory MACC scheme broadcasting `min K N` uncoded packets. -/
@[nolint defsWithUnderscore]
noncomputable def trivialZeroMemMACCScheme (L K Γ N : ℕ) {X usr : Type*} [Fintype X]
    [Fintype usr] (B : usr → Finset X) (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hB : ∀ u : usr, #(B u) = L) (A : Type*) :
    MACCScheme L K Γ N 1 B A :=
  let eUsr : usr ≃ Fin K := Fintype.equivFinOfCardEq hK
  { card_nodes := hΓ, card_users := hK, pos_K := hK_pos, pos_N := hN_pos, pos_F := zero_lt_one
    card_access := hB, nodeCacheSize := fun _ ↦ 0, placeNode := fun _ _ ↦ Fin.elim0
    broadcastLen := fun _ ↦ min K N
    deliver := fun d W i ↦ if hKN : K ≤ N then W (d (eUsr.symm (Fin.cast (min_eq_left hKN) i))) 0
      else W (Fin.cast (min_eq_right (Nat.le_of_not_ge hKN)) i) 0
    decode := fun u d _ b _ ↦ if hKN : K ≤ N then b (Fin.cast (min_eq_left hKN).symm (eUsr u))
      else b (Fin.cast (min_eq_right (Nat.le_of_not_ge hKN)).symm (d u))
    decode_correct := fun W d u ↦ by
      ext l; rw [Fin.fin_one_eq_zero l]; by_cases hKN : K ≤ N <;> simp [hKN] }

/-- The zero-memory MACC scheme realizes `(0, min K N)`. -/
theorem trivialZeroMemMACCScheme_realizes (L K Γ N : ℕ) {X usr : Type*} [Fintype X]
    [Fintype usr] (B : usr → Finset X) (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hB : ∀ u : usr, #(B u) = L) (A : Type*) :
    (trivialZeroMemMACCScheme L K Γ N B hΓ hK hK_pos hN_pos hB A).Realizes 0
      ((min K N : ℕ) : ℝ) := by
  refine ⟨le_rfl, fun _ ↦ by
    simp only [trivialZeroMemMACCScheme, Nat.cast_zero, zero_mul, le_refl], ?_⟩
  rw [MACCScheme.worstCaseLoad_eq_of_forall_eq _ (B_len := min K N) fun _ ↦ rfl]
  simp only [Nat.cast_one, div_one, le_refl]

/-- Exact zero-memory MACC achievability with broadcast load `min K N`. -/
theorem isExactMACCAchievable_zero_min {L K Γ N : ℕ} {X usr : Type*} [Fintype X] [Fintype usr]
    {B : usr → Finset X} (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hB : ∀ u : usr, #(B u) = L) :
    IsExactMACCAchievable L K Γ N B 0 ((min K N : ℕ) : ℝ) :=
  IsExactMACCAchievable.of_scheme
    (trivialZeroMemMACCScheme L K Γ N B hΓ hK hK_pos hN_pos hB (ZMod 2))
    (trivialZeroMemMACCScheme_realizes L K Γ N B hΓ hK hK_pos hN_pos hB (ZMod 2))

/-- Exact zero-memory MACC achievability with broadcast load `K`. -/
theorem isExactMACCAchievable_zero_K {L K Γ N : ℕ} {X usr : Type*} [Fintype X] [Fintype usr]
    {B : usr → Finset X} (hΓ : Fintype.card X = Γ) (hK : Fintype.card usr = K)
    (hK_pos : 0 < K) (hN_pos : 0 < N) (hB : ∀ u : usr, #(B u) = L) :
    IsExactMACCAchievable L K Γ N B 0 (K : ℝ) :=
  (isExactMACCAchievable_zero_min hΓ hK hK_pos hN_pos hB).mono le_rfl
    (Nat.cast_le.mpr (Nat.min_le_left K N))

end Papers.arxiv_2310_20239
