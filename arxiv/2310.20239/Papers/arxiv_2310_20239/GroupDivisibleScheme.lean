module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_20239/README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DesignExistence
public import Papers.arxiv_2310_20239.GroupDivisibleArrays

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group Divisible Multiaccess and Shared-Link Schemes (`arXiv:2310.20239`)

Node-and-user reindexing for multiaccess coded caching (MACC) schemes, arbitrary-carrier group
divisible MACC realization (`t-(m, q, L, 1)` GDD + `OA_1(m, q, s)`), shared-link PDA corollaries,
exact label-count regimes, four-division example, and strict `t < L` witnesses under standard Lean
axioms (`GMACC-10-10.tex`).

## Source correspondence

- Theorem 2 (`\label{th-GDD}`, Eq. (14) `\label{eq-load for t GDD}`, lines 897--909, 960, 1661):
  `MACCScheme.reindex`, `tGDDProdMACCScheme`, `tGDDMACCScheme`, `theorem_tGDD_macc_scheme`,
  `theorem_tGDD_macc_eq17`, `theorem_tGDD_macc_case1`, `theorem_tGDD_macc_case2`.
- Corollary 2 (`\label{corollary-GDD}`, Eq. (17) `\label{eq-load-PDA-th-2}`, lines 981--996,
  1005--1068): `corollary_tGDD_exists_isPDA`, `corollary_tGDD_sharedLink_achievable`,
  `corollary_tGDD_case1_exact_S`, `corollary_tGDD_case1_sharedLink_achievable`,
  `corollary_tGDD_case1_t_eq_one`, `corollary_tGDD_case2_exact_S`,
  `corollary_tGDD_case2_sharedLink_achievable`, `corollary_tGDD_case3_exact_S_of_L_eq_t`,
  `corollary_tGDD_case3_sharedLink_achievable`, `corollary_tGDD_two_three_one_isPDA`.
- Section IV.D Sketch 2 (`\label{subsect-sketch-2}`, Eqs. (21a)--(23), lines 1279--1444):
  `sketch2Blocks`, `isTGDD_sketch2Blocks`, `sketch2_isPDA`, `sketch2_macc_realizes`,
  `lexSlice_strict_t_lt_L_witness`.

## Formalization Notes

- Section IV.B (`GMACC-10-10.tex`, line 1067) writes `S = (q - 1)^2 q^m` for `2-(m, q, 3, 1)` GDD
  + `OA_1(m, q, m)` instead of Case 3's `S ≤ (q - 1)^2 q^m` (line 993); at `m = 3`
  (`strict_lt_S_two_three_three_one`, `example3GDD_strict_lt_S`), `S < (q - 1)^2 q^3` strictly.
  `corollary_tGDD_two_three_one_isPDA` proves `0 < S ≤ (q - 1)^2 q^m` and shared-link achievability.
-/

public section
namespace Papers.arxiv_2310_20239
open Finset

/-! ### 1. Node-and-user reindexing for `MACCScheme` and arbitrary-carrier transport -/

namespace MACCScheme
variable {L K Γ N F : ℕ} {X X' usr usr' : Type*} [Fintype X] [Fintype X'] [Fintype usr]
  [Fintype usr'] {B : usr → Finset X} {B' : usr' → Finset X'} {A : Type*}

/-- Reindexes cache-nodes along `eX : X ≃ X'` and users along `eU : usr ≃ usr'` when
`B' u' = (B (eU.symm u')).map eX.toEmbedding`. -/
def reindex (eX : X ≃ X') (eU : usr ≃ usr')
    (hcompat : ∀ u' : usr', B' u' = (B (eU.symm u')).map eX.toEmbedding)
    (S : MACCScheme L K Γ N F B A) : MACCScheme L K Γ N F B' A where
  card_nodes := (Fintype.card_congr eX.symm).trans S.card_nodes
  card_users := (Fintype.card_congr eU.symm).trans S.card_users
  pos_K := S.pos_K; pos_N := S.pos_N; pos_F := S.pos_F
  card_access u' := by rw [hcompat u', Finset.card_map]; exact S.card_access (eU.symm u')
  nodeCacheSize x' := S.nodeCacheSize (eX.symm x')
  placeNode x' W := S.placeNode (eX.symm x') W
  broadcastLen d' := S.broadcastLen (d' ∘ eU)
  deliver d' W := S.deliver (d' ∘ eU) W
  decode u' d' z' b' := S.decode (eU.symm u') (d' ∘ eU) (fun x i ↦
    z' ⟨eX x.1, hcompat u' ▸ Finset.mem_map_of_mem eX.toEmbedding x.2⟩
      (Fin.cast (congrArg S.nodeCacheSize (eX.symm_apply_apply x.1)).symm i)) b'
  decode_correct W d' u' := by
    have hz : (fun (x : ↥(B (eU.symm u'))) (i : Fin (S.nodeCacheSize x.1)) ↦
        S.placeNode (eX.symm (eX x.1)) W
          (Fin.cast (congrArg S.nodeCacheSize (eX.symm_apply_apply x.1)).symm i)) =
        fun x : ↥(B (eU.symm u')) ↦ S.placeNode x.1 W := by
      ext x i; exact (fun (y : X) (hy : y = x.1) ↦ show S.placeNode y W
        (Fin.cast (congrArg S.nodeCacheSize hy).symm i) = S.placeNode x.1 W i by subst hy; rfl)
        (eX.symm (eX x.1)) (eX.symm_apply_apply x.1)
    rw [hz]; simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      S.decode_correct W (d' ∘ eU) (eU.symm u')

/-- Node-and-user reindexing preserves `MACCScheme.worstCaseLoad`. -/
theorem worstCaseLoad_reindex (eX : X ≃ X') (eU : usr ≃ usr')
    (hcompat : ∀ u' : usr', B' u' = (B (eU.symm u')).map eX.toEmbedding)
    (S : MACCScheme L K Γ N F B A) : (S.reindex eX eU hcompat).worstCaseLoad = S.worstCaseLoad := by
  refine le_antisymm
    (worstCaseLoad_le_of_forall_le _ fun d' ↦ S.broadcastLen_div_le_worstCaseLoad (d' ∘ eU))
    (S.worstCaseLoad_le_of_forall_le fun d ↦ ?_)
  simpa only [reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
    (S.reindex eX eU hcompat).broadcastLen_div_le_worstCaseLoad (d ∘ eU.symm)

/-- Node-and-user reindexing preserves `MACCScheme.Realizes`. -/
theorem Realizes.reindex (eX : X ≃ X') (eU : usr ≃ usr')
    (hcompat : ∀ u' : usr', B' u' = (B (eU.symm u')).map eX.toEmbedding)
    {S : MACCScheme L K Γ N F B A} {M R : ℝ} (h : S.Realizes M R) :
    (S.reindex eX eU hcompat).Realizes M R := by
  rw [realizes_iff] at h ⊢
  exact ⟨h.1, fun x' ↦ h.2.1 (eX.symm x'), by simpa [worstCaseLoad_reindex] using h.2.2⟩

private def castParams {L' K' Γ' N' F' : ℕ} (hL : L = L') (hK : K = K') (hΓ : Γ = Γ')
    (hN : N = N') (hF : F = F') (S : MACCScheme L K Γ N F B A) : MACCScheme L' K' Γ' N' F' B A :=
  hL ▸ hK ▸ hΓ ▸ hN ▸ hF ▸ S
private theorem Realizes.castParams {L' K' Γ' N' F' : ℕ} (hL : L = L') (hK : K = K')
    (hΓ : Γ = Γ') (hN : N = N') (hF : F = F') {S : MACCScheme L K Γ N F B A} {M R : ℝ}
    (h : S.Realizes M R) : (S.castParams hL hK hΓ hN hF).Realizes M R := by
  subst hL hK hΓ hN hF; exact h
end MACCScheme

private theorem castIsPDA {row col : Type*} [Fintype row] [Fintype col] {K K' F F' Z Z' S S' : ℕ}
    (hK : K = K') (hF : F = F') (hZ : Z = Z') (hS : S = S')
    {P : Matrix row col (PDAEntry (Fin S))} (h : IsPDA K F Z S P) :
    ∃ P' : Matrix row col (PDAEntry (Fin S')), IsPDA K' F' Z' S' P' := by
  subst hK hF hZ hS; exact ⟨P, h⟩
private theorem tGDD_node_mem_eq {q t L s N : ℕ} (hq : 0 < q) (htL : t ≤ L) (hs1 : 1 ≤ s) :
    ((q ^ (s - 1) * L.choose t : ℕ) : ℝ) / ((q ^ s * L.choose t : ℕ) : ℝ) * (N : ℝ) =
      (N : ℝ) / (q : ℝ) := by
  have hqs : (q : ℝ) ^ s = (q : ℝ) * (q : ℝ) ^ (s - 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hs1, pow_add, pow_one]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'; have hqs1_ne := pow_ne_zero (s - 1) hq_ne
  have hch_ne : (L.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htL).ne'
  push_cast; rw [hqs]; field_simp

/-- Explicit MACC scheme on `col × α` built from `tGDDNodePlacement` and `tGDDCandidatePDA`. -/
noncomputable def tGDDProdMACCScheme {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    [DecidableEq α] {t m q L s N : ℕ} {B_set : Finset (Finset (col × α))}
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col)) {A : Matrix ρ col α}
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N)
    {A_pkt : Type*} [AddCommGroup A_pkt] :
    MACCScheme L #B_set (m * q) N (q ^ s * L.choose t)
      (Subtype.val : B_set → Finset (col × α)) A_pkt :=
  have hPDA := (tGDD_isPDA_compressPDA hB hA ht hLs).1
  maccSchemeOfThreeArrays (tGDDNodePlacement A L t) (compressPDA (tGDDCandidatePDA hB hA))
    (by rw [Fintype.card_prod, hA.card_cols, hA.card_levels]) (Fintype.card_coe B_set)
    hPDA.card_row (by rw [← Fintype.card_coe, hPDA.card_col]; exact hPDA.pos_K) hN hPDA.pos_F
    (fun b ↦ BlockDesign.IsTGDD.card_block hB b)
    (fun j b ↦ by rw [compressPDA_eq_star_iff, tGDDCandidatePDA_eq_star_iff,
      ← tGDDUserRetrieve_eq_inducedRetrieveArray]; simp)
    (fun _ _ _ _ _ hne h1 h2 ↦ hPDA.c3 hne h1 h2)

/-- `tGDDProdMACCScheme` realizes `(N / q, #(usedLabels ...) / (q ^ s * L.choose t))`. -/
theorem tGDDProdMACCScheme_realizes_exact {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    [DecidableEq α] {t m q L s N : ℕ} {B_set : Finset (Finset (col × α))}
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col)) {A : Matrix ρ col α}
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N)
    {A_pkt : Type*} [AddCommGroup A_pkt] :
    (tGDDProdMACCScheme hB hA ht hLs hN (A_pkt := A_pkt)).Realizes ((N : ℝ) / (q : ℝ))
      ((#(usedLabels (tGDDCandidatePDA hB hA)) : ℝ) / ((q ^ s * L.choose t : ℕ) : ℝ)) := by
  have htL := BlockDesign.IsTGDD.t_le_L hB; have hs1 : 1 ≤ s := (ht.trans htL).trans hLs
  have hPDA := (tGDD_isPDA_compressPDA hB hA ht hLs).1
  exact (maccSchemeOfThreeArrays_realizes (tGDDNodePlacement A L t)
    (compressPDA (tGDDCandidatePDA hB hA))
    (by rw [Fintype.card_prod, hA.card_cols, hA.card_levels]) (Fintype.card_coe B_set)
    hPDA.card_row (by rw [← Fintype.card_coe, hPDA.card_col]; exact hPDA.pos_K) hN hPDA.pos_F
    (fun b ↦ BlockDesign.IsTGDD.card_block hB b)
    (fun uv ↦ (tGDDNodePlacement_card_col hA hs1 L t uv).le)
    (fun j b ↦ by rw [compressPDA_eq_star_iff, tGDDCandidatePDA_eq_star_iff,
      ← tGDDUserRetrieve_eq_inducedRetrieveArray]; simp)
    (fun _ _ _ _ _ hne h1 h2 ↦ hPDA.c3 hne h1 h2) (A := A_pkt)).mono
    (le_of_eq (tGDD_node_mem_eq hA.pos_levels htL hs1)) le_rfl

private theorem exists_prod_gdd_transport {X ι col α : Type*} [Fintype X] [Fintype ι]
    [Fintype col] [Fintype α] {t m q L : ℕ} {g : X → ι} {B_set : Finset (Finset X)}
    (hB : B_set.IsTGDD t m q L 1 g) (hcol : Fintype.card col = m) (hα : Fintype.card α = q) :
    ∃ (eX : col × α ≃ X) (B_prod : Finset (Finset (col × α))) (eU : B_prod ≃ B_set),
      B_prod.IsTGDD t m q L 1 (Prod.fst : col × α → col) ∧
      ∀ b' : B_set, b'.1 = (eU.symm b').1.map eX.toEmbedding := by
  classical
  obtain ⟨eX₀, eι₀, hcompat₀⟩ := BlockDesign.exists_equiv_prod_of_card_fiber
    (BlockDesign.IsTGDD.card_groups hB) (BlockDesign.IsTGDD.card_fiber hB)
  let ecol := Fintype.equivFinOfCardEq hcol; let eα := Fintype.equivFinOfCardEq hα
  let eX : col × α ≃ X := (Equiv.prodCongr ecol eα).trans eX₀; let eι : col ≃ ι := ecol.trans eι₀
  have hcompat_symm : ∀ x : X, (eX.symm x).1 = eι.symm (g x) := fun x ↦ eι.injective (by
    rw [eι.apply_symm_apply]
    exact (hcompat₀ (ecol (eX.symm x).1, eα (eX.symm x).2)).symm.trans
      (congrArg g (eX.apply_symm_apply x)))
  let B_prod := B_set.map (Finset.mapEmbedding eX.symm.toEmbedding).toEmbedding
  let eU : B_prod ≃ B_set :=
    ⟨fun b ↦ ⟨b.1.map eX.toEmbedding, by
        rcases Finset.mem_map.mp b.2 with ⟨a, ha, ha_eq⟩
        rw [show b.1 = a.map eX.symm.toEmbedding by simpa using ha_eq.symm]
        simpa [Finset.map_map] using ha⟩,
     fun a ↦ ⟨a.1.map eX.symm.toEmbedding, Finset.mem_map_of_mem _ a.2⟩,
     fun _ ↦ Subtype.ext (by ext; simp), fun _ ↦ Subtype.ext (by ext; simp)⟩
  exact ⟨eX, B_prod, eU, (Finset.isTGDD_map_iff eX.symm eι.symm hcompat_symm).mpr hB,
    fun b' ↦ by ext x; simp [eU]⟩
private theorem tGDD_load_upper_bound {t m q L s S : ℕ} (hq : 2 ≤ q) (htL : t ≤ L) (hsm : s ≤ m)
    (hS : S ≤ (q - 1) ^ t * q ^ m) : (S : ℝ) / ((q ^ s * L.choose t : ℕ) : ℝ) ≤
      (q : ℝ) ^ (m - s) * ((q : ℝ) - 1) ^ t / (L.choose t : ℝ) := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : 0 < (L.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htL)
  have hqm : (q : ℝ) ^ m = q ^ (m - s) * q ^ s := by rw [← pow_add, Nat.sub_add_cancel hsm]
  have hq1 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity)).trans_eq ?_
  push_cast; rw [hq1, hqm]; field_simp
private theorem tGDD_sharedLink_mem_eq {q t L s N : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) (htL : t ≤ L)
    (hLs : L ≤ s) : (((q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t : ℕ) : ℝ) /
        ((q ^ s * L.choose t : ℕ) : ℝ) * (N : ℝ) =
      (N : ℝ) - ((q : ℝ) - 1) ^ L * (N : ℝ) / (q : ℝ) ^ L := by
  have hle := (pow_sub_one_mul_pow_lt hq (ht.trans htL) hLs).le
  have hqs : (q : ℝ) ^ s = q ^ L * q ^ (s - L) := by rw [← pow_add, Nat.add_sub_cancel' hLs]
  have hq1 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqL_ne := pow_ne_zero L hq_pos.ne'; have hqsL_ne := pow_ne_zero (s - L) hq_pos.ne'
  have hch_ne : (L.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htL).ne'
  rw [Nat.cast_mul, Nat.cast_sub hle]; push_cast; rw [hq1, hqs]; field_simp

/-! ### 2. Exact `S` on product carriers in Cases 1, 2, and 3 -/

section ProdCarrier
variable {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α] {t m q L s : ℕ}
  {B_set : Finset (Finset (col × α))} {A : Matrix ρ col α}

/-- Exact message count `(q - 1) ^ t * q ^ (m - 1)` when `L = t`, `s = m - 1`, `t ≤ m - 1`. -/
theorem corollary_tGDD_case1_exact_S [DecidableEq α]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hs : s = m - 1) (htm1 : t ≤ m - 1) :
    #(usedLabels (tGDDCandidatePDA hB hA)) = (q - 1) ^ t * q ^ (m - 1) := by
  let _ : DecidableEq col := Classical.decEq col
  obtain ⟨U₀, -, hU₀⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_univ, hA.card_cols]; omega : t ≤ #(Finset.univ : Finset col))
  have hsup : ∀ e : col → α, (Finset.univ : Finset B_set).sup (fun b ↦ #(colFiber hB A b e)) =
      oaAgreeExact A e U₀ := fun e ↦ by
    rw [sup_colFiber_eq_sup_oaAgreeExact hB hLt A e]
    exact le_antisymm
      (Finset.sup_le fun U hU ↦ (oaAgreeExact_eq_of_s_eq_pred hA hs e
        (Finset.mem_powersetCard.mp hU).2 hU₀).le)
      (Finset.le_sup (f := fun U ↦ oaAgreeExact A e U)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU₀⟩))
  rw [card_usedLabels_tGDDCandidatePDA_eq_sum_sup hB hA, Finset.sum_congr rfl fun e _ ↦ hsup e]
  simp only [oaAgreeExact_def, Finset.card_filter]; rw [Finset.sum_comm]
  have hr_cnt : ∀ r : ρ, (∑ e : col → α,
      if (Finset.univ.filter fun u ↦ A r u = e u) = Finset.univ \ U₀ then 1 else 0) =
      (q - 1) ^ t := fun r ↦ by
    rw [← Finset.card_filter, show (Finset.univ.filter fun e : col → α ↦
      (Finset.univ.filter fun u ↦ A r u = e u) = Finset.univ \ U₀) = Finset.univ.filter fun e ↦
        (Finset.univ.filter fun u ↦ e u = A r u) = Finset.univ \ U₀ by
      congr 1; ext e; simp only [eq_comm (a := A r _)],
      card_vectors_agree_compl (A r) U₀, hA.card_levels, hU₀]
  rw [Finset.sum_congr rfl fun r _ ↦ hr_cnt r, Finset.sum_const, Finset.card_univ, hA.card_rows,
    one_mul, hs, smul_eq_mul, mul_comm]

private theorem case1_load_eq [DecidableEq α]
    (hBp : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hs : s = m - 1) (htm1 : t ≤ m - 1) :
    (#(usedLabels (tGDDCandidatePDA hBp hA)) : ℝ) / ((q ^ s * L.choose t : ℕ) : ℝ) =
      ((q : ℝ) - 1) ^ t := by
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := hA.two_le_levels; omega : 1 ≤ q), Nat.cast_one]
  have hqm_ne : (q : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hA.pos_levels.ne')
  rw [corollary_tGDD_case1_exact_S hBp hA hLt hs htm1, hs, hLt, Nat.choose_self, mul_one]
  push_cast; rw [hq1]; field_simp

/-- Specialization of `L = t, s = m - 1` to `t = L = 1` (`2 ≤ m`), yielding an exact
`(m * q, q ^ (m - 1), q ^ (m - 2), (q - 1) * q ^ (m - 1))` PDA. -/
theorem corollary_tGDD_case1_t_eq_one (hm : 2 ≤ m)
    (hB : B_set.IsTGDD 1 m q 1 1 (Prod.fst : col × α → col))
    (hA : A.IsOrthogonalArray 1 m q (m - 1)) :
    ∃ P : Matrix (TGDDRow ρ 1 1) B_set (PDAEntry (Fin ((q - 1) * q ^ (m - 1)))),
      IsPDA (m * q) (q ^ (m - 1)) (q ^ (m - 2)) ((q - 1) * q ^ (m - 1)) P := by
  let _ : DecidableEq α := Classical.decEq α
  have hPDA := (tGDD_isPDA_compressPDA hB hA le_rfl (by omega)).1; have hq := hA.two_le_levels
  have hS : #(usedLabels (tGDDCandidatePDA hB hA)) = (q - 1) * q ^ (m - 1) := by
    simpa using corollary_tGDD_case1_exact_S hB hA rfl rfl (by omega)
  have hZ : (q ^ (m - 1) - (q - 1) ^ 1 * q ^ (m - 1 - 1)) * Nat.choose 1 1 = q ^ (m - 2) := by
    have hpow : q ^ (m - 1) = q ^ (m - 2) + (q - 1) * q ^ (m - 2) := by
      calc q ^ (m - 1) = q * q ^ (m - 2) := by
            rw [show m - 1 = 1 + (m - 2) by omega, pow_add, pow_one]
        _ = (1 + (q - 1)) * q ^ (m - 2) := by congr 1; omega
        _ = q ^ (m - 2) + (q - 1) * q ^ (m - 2) := by ring
    simp only [Nat.choose_self, mul_one, pow_one, show m - 1 - 1 = m - 2 by omega, hpow]; omega
  exact castIsPDA (by simp) (by simp) hZ hS hPDA
private theorem cameron_exists_row_agree_eq_s [DecidableEq α]
    (hA : A.IsOrthogonalArray 1 m q s) (hstm : s + t = m) (hts : t < s) (ht : 1 ≤ t)
    {e : col → α} (he : ∀ r : ρ, A r ≠ e) :
    ∃ r : ρ, #(Finset.univ.filter fun u : col ↦ A r u = e u) = s := by
  let _ : DecidableEq col := Classical.decEq col
  let M_set (r : ρ) : Finset col := Finset.univ.filter fun u : col ↦ A r u = e u
  have hM_lt_m : ∀ r : ρ, #(M_set r) < m := fun r ↦ by
    rw [← hA.card_cols, ← Finset.card_univ]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq ↦
      he r (funext fun u ↦ ?_)⟩)
    have hu : u ∈ M_set r := by rw [hEq]; exact Finset.mem_univ u
    exact (Finset.mem_filter.mp hu).2
  have hex_row : ∀ S : Finset col, #S = s → ∃ r : ρ, S ⊆ M_set r := fun S hS ↦ by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hA.card_filter_eq hS (fun c ↦ e c.1)]; decide)
    exact ⟨r, fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      (Finset.mem_filter.mp hr).2 ⟨u, hu⟩⟩⟩
  have huniq_row : ∀ {S : Finset col} {r₁ r₂ : ρ},
      #S = s → S ⊆ M_set r₁ → S ⊆ M_set r₂ → r₁ = r₂ := fun {_ _ _} hS h₁ h₂ ↦
    Finset.card_le_one.mp (hA.card_filter_eq hS (fun c ↦ e c.1)).le _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c ↦ (Finset.mem_filter.mp (h₁ c.2)).2⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c ↦ (Finset.mem_filter.mp (h₂ c.2)).2⟩)
  by_contra hnone; have hne_s : ∀ r : ρ, #(M_set r) ≠ s := fun r hr ↦ hnone ⟨r, hr⟩
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_subset_card_eq
    (by simpa [hA.card_cols] using hA.le_cols : s ≤ #(Finset.univ : Finset col))
  obtain ⟨r₀, hr₀S⟩ := hex_row S₀ hS₀
  obtain ⟨x, hx_sdiff⟩ := (Finset.card_pos (s := Finset.univ \ M_set r₀)).mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ (M_set r₀)), Finset.card_univ, hA.card_cols]
    exact Nat.sub_pos_of_lt (hM_lt_m r₀))
  have hx_not : x ∉ M_set r₀ := (Finset.mem_sdiff.mp hx_sdiff).2
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq
    (hS₀ ▸ Finset.card_le_card hr₀S : s ≤ #(M_set r₀))
  have hSz_card : ∀ z : E, #(insert x (E.erase z.1)) = s := fun z ↦ by
    rw [Finset.card_insert_of_notMem fun h ↦ hx_not (hE_sub (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem z.2, hE_card]; omega
  let rz (z : E) : ρ := Classical.choose (hex_row (insert x (E.erase z.1)) (hSz_card z))
  have hrz_sub : ∀ z : E, insert x (E.erase z.1) ⊆ M_set (rz z) := fun z ↦
    Classical.choose_spec (hex_row (insert x (E.erase z.1)) (hSz_card z))
  have hrz_inter : ∀ z : E, M_set (rz z) ∩ M_set r₀ ⊆ E.erase z.1 := fun z w hw ↦ by
    by_contra hw_not
    have hw_card : #(insert w (E.erase z.1)) = s := by
      rw [Finset.card_insert_of_notMem hw_not, Finset.card_erase_of_mem z.2, hE_card]; omega
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
    have heq := huniq_row hw_card
      (Finset.insert_subset_iff.mpr ⟨hw₁, (Finset.subset_insert _ _).trans (hrz_sub z)⟩)
      (Finset.insert_subset_iff.mpr ⟨hw₂, (Finset.erase_subset _ _).trans hE_sub⟩)
    exact hx_not (by rw [← heq]; exact hrz_sub z (Finset.mem_insert_self x _))
  have hex_y : ∀ z : E, ∃ y : col, y ∈ M_set (rz z) \ insert x (M_set r₀) := fun z ↦ by
    by_contra h_emp
    have hsub_Sz : M_set (rz z) ⊆ insert x (E.erase z.1) := fun w hw ↦ by
      by_cases hwx : w ∈ insert x (M_set r₀)
      · rcases Finset.mem_insert.mp hwx with rfl | hw₀
        · exact Finset.mem_insert_self w _
        · exact Finset.mem_insert_of_mem (hrz_inter z (Finset.mem_inter.mpr ⟨hw, hw₀⟩))
      · exact False.elim (h_emp ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwx⟩⟩)
    exact hne_s (rz z) (le_antisymm ((Finset.card_le_card hsub_Sz).trans_eq (hSz_card z))
      ((hSz_card z).symm.trans_le (Finset.card_le_card (hrz_sub z))))
  let yMap (z : E) : ↥(Finset.univ \ insert x (M_set r₀)) :=
    ⟨Classical.choose (hex_y z), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (Finset.mem_sdiff.mp (Classical.choose_spec (hex_y z))).2⟩⟩
  have hy_inj : Function.Injective yMap := fun z₁ z₂ hy_eq ↦ by
    by_contra hz_ne; have hz12 : z₁.1 ≠ z₂.1 := fun h ↦ hz_ne (Subtype.ext h)
    set y := (yMap z₁).1; have hy₁ := Classical.choose_spec (hex_y z₁)
    have hy₂ : y ∈ M_set (rz z₂) := by
      simpa [y, congrArg Subtype.val hy_eq] using
        (Finset.mem_sdiff.mp (Classical.choose_spec (hex_y z₂))).1
    have hy_not_xM : y ∉ insert x (M_set r₀) := (Finset.mem_sdiff.mp hy₁).2
    let R := (E.erase z₁.1).erase z₂.1
    have hR_card : #R = s - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz12.symm, z₂.2⟩),
        Finset.card_erase_of_mem z₁.2, hE_card]; omega
    have hyR : y ∉ R := fun h ↦ hy_not_xM (Finset.mem_insert_of_mem
      (hE_sub ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _) h)))
    have hx_yR : x ∉ insert y R := fun h ↦ by
      rcases Finset.mem_insert.mp h with hxy | hxR
      · exact hy_not_xM (by rw [← hxy]; exact Finset.mem_insert_self x _)
      · exact hx_not (hE_sub ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _) hxR))
    have hF_card : #(insert x (insert y R)) = s := by
      rw [Finset.card_insert_of_notMem hx_yR, Finset.card_insert_of_notMem hyR, hR_card]; omega
    have hR₂ : R ⊆ E.erase z₂.1 := fun u hu ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2⟩
    have hrz_eq : rz z₁ = rz z₂ := huniq_row hF_card
      (Finset.insert_subset_iff.mpr ⟨hrz_sub z₁ (Finset.mem_insert_self x _),
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hy₁).1,
          (Finset.erase_subset _ _).trans ((Finset.subset_insert _ _).trans (hrz_sub z₁))⟩⟩)
      (Finset.insert_subset_iff.mpr ⟨hrz_sub z₂ (Finset.mem_insert_self x _),
        Finset.insert_subset_iff.mpr ⟨hy₂,
          hR₂.trans ((Finset.subset_insert _ _).trans (hrz_sub z₂))⟩⟩)
    exact (Finset.mem_erase.mp (hrz_inter z₁ (Finset.mem_inter.mpr
      ⟨by rw [hrz_eq]; exact hrz_sub z₂ (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hz12, z₁.2⟩)), hE_sub z₁.2⟩))).1 rfl
  have hcard_le := Fintype.card_le_of_injective yMap hy_inj
  have hr₀_ge : s + 1 ≤ #(M_set r₀) := by have := Finset.card_le_card hr₀S; have := hne_s r₀; omega
  rw [Fintype.card_coe, Fintype.card_coe, hE_card, Finset.card_sdiff_of_subset
    (Finset.subset_univ (insert x (M_set r₀))), Finset.card_univ, hA.card_cols,
    Finset.card_insert_of_notMem hx_not] at hcard_le; omega

/-- Exact message count `(q ^ t - 1) * q ^ (m - t)` when `L = t`, `s + t = m`, `t < s`, `1 ≤ t`. -/
theorem corollary_tGDD_case2_exact_S [DecidableEq α]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hstm : s + t = m) (hts : t < s)
    (ht : 1 ≤ t) : #(usedLabels (tGDDCandidatePDA hB hA)) = (q ^ t - 1) * q ^ (m - t) := by
  let _ : DecidableEq col := Classical.decEq col
  let rowImg : Finset (col → α) := Finset.univ.image fun r : ρ ↦ A r
  have hZcard : ∀ {U : Finset col}, #U = t → #(Finset.univ \ U) = s := fun hU ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hA.card_cols, hU]
    omega
  have hagree_le_one : ∀ (e : col → α) {U : Finset col}, #U = t → oaAgreeExact A e U ≤ 1 := by
    intro e U hU; rw [oaAgreeExact_def]
    refine (Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun c ↦ ?_⟩
      ).trans_eq (hA.card_filter_eq (hZcard hU) (fun c ↦ e c.1))
    have hc : c.1 ∈ Finset.univ.filter (fun u ↦ A r u = e u) := by
      rw [(Finset.mem_filter.mp hr).2]; exact c.2
    exact (Finset.mem_filter.mp hc).2
  have hsup_val : ∀ e : col → α,
      (Finset.univ : Finset B_set).sup (fun b ↦ #(colFiber hB A b e)) =
        if e ∈ rowImg then 0 else 1 := fun e ↦ by
    rw [sup_colFiber_eq_sup_oaAgreeExact hB hLt A e]; split_ifs with he
    · rcases Finset.mem_image.mp he with ⟨r₀, -, rfl⟩
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun U hU ↦ ?_)
      have hUc := (Finset.mem_powersetCard.mp hU).2
      rw [Nat.le_zero, oaAgreeExact_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hset
      have hr_eq : r = r₀ := Finset.card_le_one.mp
        (hA.card_filter_eq (hZcard hUc) (fun c ↦ A r₀ c.1)).le r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun c ↦ by
          have hc : c.1 ∈ Finset.univ.filter (fun u ↦ A r u = A r₀ u) := by rw [hset]; exact c.2
          exact (Finset.mem_filter.mp hc).2⟩) r₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, fun _ ↦ rfl⟩)
      subst hr_eq; obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #U)
      have hm : u₀ ∈ Finset.univ \ U := by
        rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, rfl⟩
      exact (Finset.mem_sdiff.mp hm).2 hu₀
    · obtain ⟨r₁, hr₁⟩ := cameron_exists_row_agree_eq_s hA hstm hts ht fun r hr ↦
        he (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
      let Mr₁ := Finset.univ.filter fun u ↦ A r₁ u = e u; let U₁ := Finset.univ \ Mr₁
      have hU₁_card : #U₁ = t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hA.card_cols, hr₁]
        omega
      have hge1 : 1 ≤ oaAgreeExact A e U₁ := by
        rw [oaAgreeExact_def]
        exact Finset.card_pos.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ r₁,
          by ext; simp [U₁, Mr₁]⟩⟩
      exact le_antisymm
        (Finset.sup_le fun U hU ↦ hagree_le_one e (Finset.mem_powersetCard.mp hU).2)
        (hge1.trans (Finset.le_sup (f := fun U ↦ oaAgreeExact A e U)
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U₁, hU₁_card⟩)))
  rw [card_usedLabels_tGDDCandidatePDA_eq_sum_sup hB hA, Finset.sum_congr rfl fun e _ ↦ hsup_val e]
  have himg_card : #rowImg = q ^ (m - t) := by
    rw [Finset.card_image_of_injective _ (isOrthogonalArray_row_injective hA), Finset.card_univ,
      hA.card_rows, one_mul, show s = m - t by omega]
  have hcompl : (∑ e : col → α, if e ∈ rowImg then 0 else 1) = #(Finset.univ \ rowImg) := by
    rw [show Finset.univ \ rowImg = Finset.univ.filter (· ∉ rowImg) by ext; simp,
      Finset.card_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e ∈ rowImg <;> simp [h]
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fun, hA.card_cols, hA.card_levels, himg_card, Nat.sub_mul, one_mul, ← pow_add,
    show t + (m - t) = m by omega]
private theorem case2_load_eq [DecidableEq α]
    (hBp : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hstm : s + t = m) (hts : t < s)
    (ht : 1 ≤ t) : (#(usedLabels (tGDDCandidatePDA hBp hA)) : ℝ) /
      ((q ^ s * L.choose t : ℕ) : ℝ) = (q : ℝ) ^ t - 1 := by
  have hqt1 : ((q ^ t - 1 : ℕ) : ℝ) = (q : ℝ) ^ t - 1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by have := hA.two_le_levels; omega : 1 ≤ q))]; push_cast; rfl
  have hqs_ne : (q : ℝ) ^ (m - t) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hA.pos_levels.ne')
  rw [corollary_tGDD_case2_exact_S hBp hA hLt hstm hts ht, show s = m - t by omega, hLt,
    Nat.choose_self, mul_one]; push_cast; rw [hqt1]; field_simp

/-- When `L = t` and `s = m`, `#(usedLabels (tGDDCandidatePDA hB hA)) = (q - 1) ^ t * q ^ m`. -/
theorem corollary_tGDD_case3_exact_S_of_L_eq_t [DecidableEq α]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hsm : s = m) :
    #(usedLabels (tGDDCandidatePDA hB hA)) = (q - 1) ^ t * q ^ m := by
  let _ : DecidableEq col := Classical.decEq col
  have htm : t ≤ m := hLt ▸ BlockDesign.IsTGDD.L_le_m hB
  obtain ⟨U₀, -, hU₀⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_univ, hA.card_cols]; exact htm : t ≤ #(Finset.univ : Finset col))
  have huniv_card : #(Finset.univ : Finset col) = s := by rw [Finset.card_univ, hA.card_cols, hsm]
  have hsurj : Function.Surjective (fun r : ρ ↦ A r) := fun w ↦ by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp
      (by rw [hA.card_filter_eq huniv_card (fun c ↦ w c.1)]; decide)
    exact ⟨r, funext fun u ↦ (Finset.mem_filter.mp hr).2 ⟨u, Finset.mem_univ u⟩⟩
  have hagree : ∀ (e : col → α) {U : Finset col}, #U = t → oaAgreeExact A e U = (q - 1) ^ t := by
    intro e U hU
    rw [oaAgreeExact_def, show #(Finset.univ.filter fun r : ρ ↦
      (Finset.univ.filter fun u ↦ A r u = e u) = Finset.univ \ U) = #(Finset.univ.filter
        fun w : col → α ↦ (Finset.univ.filter fun u ↦ w u = e u) = Finset.univ \ U) from
        Finset.card_bij (fun r _ ↦ A r)
          (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ _ _ h ↦ isOrthogonalArray_row_injective hA h) fun w hw ↦ by
            obtain ⟨r, rfl⟩ := hsurj w
            exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hw).2⟩, rfl⟩,
      card_vectors_agree_compl e U, hA.card_levels, hU]
  have hsup : ∀ e : col → α,
      (Finset.univ : Finset B_set).sup (fun b ↦ #(colFiber hB A b e)) = (q - 1) ^ t := fun e ↦ by
    rw [sup_colFiber_eq_sup_oaAgreeExact hB hLt A e]
    exact le_antisymm (Finset.sup_le fun U hU ↦ (hagree e (Finset.mem_powersetCard.mp hU).2).le)
      ((hagree e hU₀).ge.trans (Finset.le_sup (f := fun U ↦ oaAgreeExact A e U)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U₀, hU₀⟩)))
  rw [card_usedLabels_tGDDCandidatePDA_eq_sum_sup hB hA, Finset.sum_congr rfl fun e _ ↦ hsup e,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, hA.card_cols, hA.card_levels,
    smul_eq_mul, mul_comm]

/-- Strict-inequality witness at `m = 3`: for any `2-(3, q, 3, 1)` GDD `B_set` and any
`OA_1(3, q, s)` `A`, `#(usedLabels (tGDDCandidatePDA hB hA)) < (q - 1) ^ 2 * q ^ 3` strictly. -/
theorem strict_lt_S_two_three_three_one [DecidableEq α]
    (hB : B_set.IsTGDD 2 3 q 3 1 (Prod.fst : col × α → col)) (hA : A.IsOrthogonalArray 1 3 q s) :
    #(usedLabels (tGDDCandidatePDA hB hA)) < (q - 1) ^ 2 * q ^ 3 := by
  let _ : DecidableEq col := Classical.decEq col
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_right (hB.card_mul_choose_eq ▸
    mul_pos (by decide : 0 < 1 * Nat.choose 3 2) (pow_pos hA.pos_levels 2)))
  have hb₀_card : #b₀ = 3 := BlockDesign.IsTGDD.card_block hB ⟨b₀, hb₀⟩
  have hb₀_inj := BlockDesign.IsTGDD.injOn_block hB ⟨b₀, hb₀⟩
  have hb₀_img : b₀.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injOn hb₀_inj, hb₀_card, hA.card_cols])
  have hex_v : ∀ u : col, ∃ p ∈ b₀, p.1 = u := fun u ↦
    Finset.mem_image.mp (hb₀_img ▸ Finset.mem_univ u)
  let e₀ : col → α := fun u ↦ (Classical.choose (hex_v u)).2
  have he₀_mem : ∀ u : col, (u, e₀ u) ∈ b₀ := fun u ↦ by
    have hs := Classical.choose_spec (hex_v u)
    exact (Prod.ext hs.2.symm rfl : (u, e₀ u) = _) ▸ hs.1
  have hfib_empty : ∀ b : B_set, colFiber hB A b e₀ = ∅ := fun b ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    obtain ⟨hmiss, hvec⟩ := mem_colFiber.mp hj; let P := gddBlockSubset hB b j.2
    have hP_sub_b₀ : P ⊆ b₀ := fun p hp ↦ by
      simpa [show e₀ p.1 = p.2 from hvec ▸ gddVec_of_mem hB A j b hp] using he₀_mem p.1
    have hbeq : b = ⟨b₀, hb₀⟩ := Finset.card_le_one.mp (BlockDesign.IsTGDD.card_filter_subset_eq hB
      (card_gddBlockSubset hB b j.2) (injOn_fst_gddBlockSubset hB b j.2)).le b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, gddBlockSubset_subset hB b j.2⟩) ⟨b₀, hb₀⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_sub_b₀⟩)
    obtain ⟨p₃, hp₃_sdiff⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hP_sub_b₀, hb₀_card, card_gddBlockSubset hB b j.2]; decide)
    obtain ⟨hp₃_b₀, hp₃_notP⟩ := Finset.mem_sdiff.mp hp₃_sdiff
    have hp₃_not_fst : p₃.1 ∉ P.image Prod.fst := fun hfst ↦ by
      rcases Finset.mem_image.mp hfst with ⟨q_pt, hqP, hqp⟩
      exact hp₃_notP (hb₀_inj hp₃_b₀ (hP_sub_b₀ hqP) hqp.symm ▸ hqP)
    have hAp₃ : A j.1 p₃.1 = p₃.2 := by
      rw [← gddVec_of_notMem_image_fst hB A j b hp₃_not_fst, hvec]
      exact (Prod.ext_iff.mp (hb₀_inj (he₀_mem p₃.1) hp₃_b₀ rfl)).2
    exact hmiss p₃ (hbeq ▸ hp₃_b₀) hAp₃
  have hlt₀ : (Finset.univ : Finset B_set).sup (fun b ↦ #(colFiber hB A b e₀)) < (q - 1) ^ 2 :=
    (Finset.sup_le fun b _ ↦ by simp [hfib_empty b]).trans_lt
      (pow_pos (Nat.sub_pos_of_lt hA.two_le_levels) 2)
  rw [card_usedLabels_tGDDCandidatePDA_eq_sum_sup hB hA,
    ← Finset.insert_erase (Finset.mem_univ e₀), Finset.sum_insert (Finset.notMem_erase e₀ _)]
  have hsum_le : (∑ x ∈ (Finset.univ : Finset (col → α)).erase e₀,
      (Finset.univ : Finset B_set).sup (fun b ↦ #(colFiber hB A b x))) ≤
      (q ^ 3 - 1) * (q - 1) ^ 2 :=
    (Finset.sum_le_sum fun e _ ↦ Finset.sup_le fun b _ ↦ card_colFiber_le hB hA b e).trans_eq (by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ,
        Fintype.card_fun, hA.card_cols, hA.card_levels, smul_eq_mul])
  have htot : (q - 1) ^ 2 + (q ^ 3 - 1) * (q - 1) ^ 2 = (q - 1) ^ 2 * q ^ 3 := by
    rw [show (q - 1) ^ 2 + (q ^ 3 - 1) * (q - 1) ^ 2 = (1 + (q ^ 3 - 1)) * (q - 1) ^ 2 by ring,
      Nat.add_sub_cancel' (one_le_pow₀ (by have := hA.two_le_levels; omega : 1 ≤ q)), mul_comm]
  omega
end ProdCarrier

/-! ### 3. Arbitrary-carrier MACC and shared-link achievability -/

section ArbitraryCarrier
variable {X ι ρ col α : Type*} [Fintype X] [Fintype ι] [Fintype ρ] [Fintype col] [Fintype α]
  {t m q L s N : ℕ} {g : X → ι} {B_set : Finset (Finset X)} {A : Matrix ρ col α}

/-- General group divisible MACC scheme on any finite node set `X` with group partition `g : X → ι`
forming a `t-(m, q, L, 1)` GDD `B_set`, combined with any `OA_1(m, q, s)` `A`. -/
noncomputable def tGDDMACCScheme (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N)
    {A_pkt : Type*} [AddCommGroup A_pkt] :
    MACCScheme L #B_set (m * q) N (q ^ s * L.choose t) (Subtype.val : B_set → Finset X) A_pkt :=
  let _ : DecidableEq α := Classical.decEq α
  let htr := exists_prod_gdd_transport hB hA.card_cols hA.card_levels
  let eX := Classical.choose htr; let B_prod := Classical.choose (Classical.choose_spec htr)
  let eU := Classical.choose (Classical.choose_spec (Classical.choose_spec htr))
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec htr))
  ((tGDDProdMACCScheme hspec.1 hA ht hLs hN (A_pkt := A_pkt)).reindex eX eU hspec.2).castParams rfl
    ((Fintype.card_coe B_prod).symm.trans ((Fintype.card_congr eU).trans (Fintype.card_coe B_set)))
    rfl rfl rfl

/-- `tGDDMACCScheme` realizes `(N / q, q ^ (m - s) * (q - 1) ^ t / L.choose t)`. -/
theorem tGDDMACCScheme_realizes (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N)
    {A_pkt : Type*} [AddCommGroup A_pkt] :
    (tGDDMACCScheme hB hA ht hLs hN (A_pkt := A_pkt)).Realizes
      ((N : ℝ) / (q : ℝ)) ((q : ℝ) ^ (m - s) * ((q : ℝ) - 1) ^ t / (L.choose t : ℝ)) := by
  let _ : DecidableEq α := Classical.decEq α; dsimp only [tGDDMACCScheme]
  set htr := exists_prod_gdd_transport hB hA.card_cols hA.card_levels
  set eX := Classical.choose htr
  set eU := Classical.choose (Classical.choose_spec (Classical.choose_spec htr))
  set hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec htr))
  exact (((tGDDProdMACCScheme_realizes_exact hspec.1 hA ht hLs hN (A_pkt := A_pkt)).mono le_rfl
    (tGDD_load_upper_bound hA.two_le_levels (BlockDesign.IsTGDD.t_le_L hB) hA.le_cols
      (tGDD_isPDA_compressPDA hspec.1 hA ht hLs).2.2)).reindex eX eU hspec.2).castParams
    rfl _ rfl rfl rfl
/-- Exact MACC achievability for any `t-(m, q, L, 1)` GDD and `OA_1(m, q, s)` (`1 ≤ t ≤ L ≤ s ≤ m`)
at node memory `M = N / q` and load `q ^ (m - s) * (q - 1) ^ t / L.choose t`. -/
theorem theorem_tGDD_macc_scheme (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N) :
    IsExactMACCAchievable L #B_set (m * q) N (Subtype.val : B_set → Finset X)
      ((N : ℝ) / (q : ℝ)) ((q : ℝ) ^ (m - s) * ((q : ℝ) - 1) ^ t / (L.choose t : ℝ)) :=
  IsExactMACCAchievable.of_scheme (tGDDMACCScheme hB hA ht hLs hN (A_pkt := ZMod 2))
    (tGDDMACCScheme_realizes hB hA ht hLs hN)
/-- Exact MACC achievability of `(((q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t) /
(q ^ s * L.choose t) * N, q ^ (m - s) * (q - 1) ^ t / L.choose t)` for any `t-(m, q, L, 1)` GDD and
`OA_1(m, q, s)`. -/
theorem theorem_tGDD_macc_eq17 (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N) :
    IsExactMACCAchievable L #B_set (m * q) N (Subtype.val : B_set → Finset X)
      ((((q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t : ℕ) : ℝ) /
        ((q ^ s * L.choose t : ℕ) : ℝ) * (N : ℝ))
      ((q : ℝ) ^ (m - s) * ((q : ℝ) - 1) ^ t / (L.choose t : ℝ)) := by
  have htL := BlockDesign.IsTGDD.t_le_L hB; have hL1 : 1 ≤ L := ht.trans htL
  have hle_nat := Nat.mul_le_mul_right (L.choose t)
    (tGDD_node_stars_le_user_stars hA.two_le_levels hL1 hLs)
  refine (theorem_tGDD_macc_scheme hB hA ht hLs hN).mono ?_ le_rfl
  rw [← tGDD_node_mem_eq hA.pos_levels htL (hL1.trans hLs)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by positivity)) (by positivity)
private theorem exact_macc_of_usedLabels_div_le (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N) {R : ℝ}
    (hR : ∀ [DecidableEq α] {B_prod : Finset (Finset (col × α))}
      (hBp : B_prod.IsTGDD t m q L 1 Prod.fst),
      (#(usedLabels (tGDDCandidatePDA hBp hA)) : ℝ) / ((q ^ s * L.choose t : ℕ) : ℝ) ≤ R) :
    IsExactMACCAchievable L #B_set (m * q) N (Subtype.val : B_set → Finset X)
      ((N : ℝ) / (q : ℝ)) R := by
  let _ : DecidableEq α := Classical.decEq α
  obtain ⟨eX, B_prod, eU, hBp, hcompat⟩ := exists_prod_gdd_transport hB hA.card_cols hA.card_levels
  have hcard : #B_prod = #B_set :=
    (Fintype.card_coe B_prod).symm.trans ((Fintype.card_congr eU).trans (Fintype.card_coe B_set))
  exact IsExactMACCAchievable.of_scheme _
    ((((tGDDProdMACCScheme_realizes_exact hBp hA ht hLs hN (A_pkt := ZMod 2)).mono le_rfl
      (hR hBp)).reindex eX eU hcompat).castParams rfl hcard rfl rfl rfl)
/-- Existence of a `(m.choose t * q ^ t / L.choose t, q ^ s * L.choose t,
(q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t, S)` PDA with `0 < S ≤ (q - 1) ^ t * q ^ m`. -/
theorem corollary_tGDD_exists_isPDA (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) :
    ∃ (S : ℕ) (P : Matrix (TGDDRow ρ L t) B_set (PDAEntry (Fin S))),
      0 < S ∧ S ≤ (q - 1) ^ t * q ^ m ∧ IsPDA (m.choose t * q ^ t / L.choose t)
        (q ^ s * L.choose t) ((q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t) S P := by
  let _ : DecidableEq α := Classical.decEq α
  obtain ⟨_, B_prod, eU, hB_prod, _⟩ := exists_prod_gdd_transport hB hA.card_cols hA.card_levels
  obtain ⟨hPDA, hS_pos, hS_le⟩ := tGDD_isPDA_compressPDA hB_prod hA ht hLs
  exact ⟨_, Matrix.reindex (Equiv.refl _) eU (compressPDA (tGDDCandidatePDA hB_prod hA)),
    hS_pos, hS_le, hPDA.reindex (Equiv.refl _) eU⟩
/-- Shared-link achievability of `(N - (q - 1) ^ L * N / q ^ L, (q - 1) ^ t * q ^ (m - s) /
L.choose t)` from any `t-(m, q, L, 1)` GDD and `OA_1(m, q, s)` with `1 ≤ t ≤ L ≤ s ≤ m`. -/
theorem corollary_tGDD_sharedLink_achievable (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N) :
    IsExactSharedLinkAchievable (m.choose t * q ^ t / L.choose t) N
      ((N : ℝ) - ((q : ℝ) - 1) ^ L * (N : ℝ) / (q : ℝ) ^ L)
      (((q : ℝ) - 1) ^ t * (q : ℝ) ^ (m - s) / (L.choose t : ℝ)) := by
  obtain ⟨S, P, -, hS_le, hPDA⟩ := corollary_tGDD_exists_isPDA hB hA ht hLs
  have htL := BlockDesign.IsTGDD.t_le_L hB
  refine (IsExactSharedLinkAchievable.of_isPDA hPDA hN).mono
    (le_of_eq (tGDD_sharedLink_mem_eq hA.two_le_levels ht htL hLs)) ?_
  simpa [mul_comm] using tGDD_load_upper_bound hA.two_le_levels htL hA.le_cols hS_le
private theorem exact_sharedLink_of_L_eq_t (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (ht : 1 ≤ t) (hLs : L ≤ s) (hN : 0 < N)
    {R : ℝ} (hR : ∀ [DecidableEq α] {B_prod : Finset (Finset (col × α))}
      (hBp : B_prod.IsTGDD t m q L 1 Prod.fst),
      (#(usedLabels (tGDDCandidatePDA hBp hA)) : ℝ) / ((q ^ s * L.choose t : ℕ) : ℝ) ≤ R) :
    IsExactSharedLinkAchievable (m.choose t * q ^ t) N
      ((N : ℝ) - ((q : ℝ) - 1) ^ t * (N : ℝ) / (q : ℝ) ^ t) R := by
  let _ : DecidableEq α := Classical.decEq α
  obtain ⟨_, B_prod, _, hBp, _⟩ := exists_prod_gdd_transport hB hA.card_cols hA.card_levels
  have hach := (IsExactSharedLinkAchievable.of_isPDA (tGDD_isPDA_compressPDA hBp hA ht hLs).1
    hN).mono (le_of_eq (tGDD_sharedLink_mem_eq hA.two_le_levels ht
      (BlockDesign.IsTGDD.t_le_L hB) hLs)) (hR hBp)
  rwa [show m.choose t * q ^ t / L.choose t = m.choose t * q ^ t by simp [hLt], hLt] at hach
/-- Exact MACC achievability of `(N / q, (q - 1) ^ t)` (`L = t`, `s = m - 1`, `1 ≤ t ≤ m - 1`). -/
theorem theorem_tGDD_macc_case1 (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hs : s = m - 1) (ht : 1 ≤ t)
    (htm1 : t ≤ m - 1) (hN : 0 < N) :
    IsExactMACCAchievable L #B_set (m * q) N (Subtype.val : B_set → Finset X)
      ((N : ℝ) / (q : ℝ)) (((q : ℝ) - 1) ^ t) :=
  exact_macc_of_usedLabels_div_le hB hA ht (by omega) hN fun hBp ↦
    (case1_load_eq hBp hA hLt hs htm1).le
/-- Exact shared-link achievability when `L = t`, `s = m - 1`, `1 ≤ t ≤ m - 1`. -/
theorem corollary_tGDD_case1_sharedLink_achievable (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hs : s = m - 1) (ht : 1 ≤ t)
    (htm1 : t ≤ m - 1) (hN : 0 < N) :
    IsExactSharedLinkAchievable (m.choose t * q ^ t) N
      ((N : ℝ) - ((q : ℝ) - 1) ^ t * (N : ℝ) / (q : ℝ) ^ t) (((q : ℝ) - 1) ^ t) :=
  exact_sharedLink_of_L_eq_t hB hA hLt ht (by omega) hN fun hBp ↦
    (case1_load_eq hBp hA hLt hs htm1).le
/-- Exact MACC achievability of `(N / q, q ^ t - 1)` when `L = t`, `s + t = m`, `t < s`, `1 ≤ t`. -/
theorem theorem_tGDD_macc_case2 (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hstm : s + t = m) (hts : t < s)
    (ht : 1 ≤ t) (hN : 0 < N) :
    IsExactMACCAchievable L #B_set (m * q) N (Subtype.val : B_set → Finset X)
      ((N : ℝ) / (q : ℝ)) ((q : ℝ) ^ t - 1) :=
  exact_macc_of_usedLabels_div_le hB hA ht (by omega) hN fun hBp ↦
    (case2_load_eq hBp hA hLt hstm hts ht).le
/-- Exact shared-link achievability when `L = t`, `s + t = m`, `t < s`, `1 ≤ t`. -/
theorem corollary_tGDD_case2_sharedLink_achievable (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q s) (hLt : L = t) (hstm : s + t = m) (hts : t < s)
    (ht : 1 ≤ t) (hN : 0 < N) :
    IsExactSharedLinkAchievable (m.choose t * q ^ t) N
      ((N : ℝ) - ((q : ℝ) - 1) ^ t * (N : ℝ) / (q : ℝ) ^ t) ((q : ℝ) ^ t - 1) :=
  exact_sharedLink_of_L_eq_t hB hA hLt ht (by omega) hN fun hBp ↦
    (case2_load_eq hBp hA hLt hstm hts ht).le
/-- Full-strength (`s = m`) shared-link achievability at load `(q - 1) ^ t / L.choose t`. -/
theorem corollary_tGDD_case3_sharedLink_achievable (hB : B_set.IsTGDD t m q L 1 g)
    (hA : A.IsOrthogonalArray 1 m q m) (ht : 1 ≤ t) (hN : 0 < N) :
    IsExactSharedLinkAchievable (m.choose t * q ^ t / L.choose t) N
      ((N : ℝ) - ((q : ℝ) - 1) ^ L * (N : ℝ) / (q : ℝ) ^ L)
      (((q : ℝ) - 1) ^ t / (L.choose t : ℝ)) := by
  simpa using corollary_tGDD_sharedLink_achievable hB hA ht (BlockDesign.IsTGDD.L_le_m hB) hN

/-- Specialization to `2-(m, q, 3, 1)` GDD and `OA_1(m, q, m)`: `0 < S ≤ (q - 1) ^ 2 * q ^ m` and
shared-link achievability of `(N - (q - 1) ^ 3 * N / q ^ 3, (q - 1) ^ 2 / 3)`. -/
theorem corollary_tGDD_two_three_one_isPDA (hB : B_set.IsTGDD 2 m q 3 1 g)
    (hA : A.IsOrthogonalArray 1 m q m) (hN : 0 < N) :
    (∃ (S : ℕ) (P : Matrix (TGDDRow ρ 3 2) B_set (PDAEntry (Fin S))),
      0 < S ∧ S ≤ (q - 1) ^ 2 * q ^ m ∧ IsPDA (m * (m - 1) * q ^ 2 / 6) (3 * q ^ m)
        (3 * q ^ (m - 3) * (q ^ 3 - (q - 1) ^ 3)) S P) ∧
    IsExactSharedLinkAchievable (m * (m - 1) * q ^ 2 / 6) N
      ((N : ℝ) - ((q : ℝ) - 1) ^ 3 * (N : ℝ) / (q : ℝ) ^ 3) (((q : ℝ) - 1) ^ 2 / 3) := by
  have hm3 : 3 ≤ m := BlockDesign.IsTGDD.L_le_m hB; have hch3 : Nat.choose 3 2 = 3 := by decide
  have hdvd : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    exacts [⟨k * (2 * k - 1), Nat.mul_assoc 2 k _⟩, ⟨(2 * k + 1) * k, by simp; ring⟩]
  have hK : m.choose 2 * q ^ 2 / Nat.choose 3 2 = m * (m - 1) * q ^ 2 / 6 := by
    rw [hch3, ← Nat.mul_div_mul_right (m.choose 2 * q ^ 2) 3 (by decide : 0 < 2),
      show m.choose 2 * q ^ 2 * 2 = m.choose 2 * 2 * q ^ 2 by ring,
      Nat.choose_two_right, Nat.div_mul_cancel hdvd]
  have hZ : (q ^ m - (q - 1) ^ 3 * q ^ (m - 3)) * Nat.choose 3 2 =
      3 * q ^ (m - 3) * (q ^ 3 - (q - 1) ^ 3) := by
    rw [hch3, show q ^ m = q ^ 3 * q ^ (m - 3) by rw [← pow_add, show 3 + (m - 3) = m by omega],
      ← Nat.sub_mul]; ring
  obtain ⟨S, P, hS_pos, hS_le, hPDA⟩ := corollary_tGDD_exists_isPDA hB hA (by decide) hm3
  rw [hK, show q ^ m * Nat.choose 3 2 = 3 * q ^ m by rw [hch3, mul_comm], hZ] at hPDA
  have ha := corollary_tGDD_case3_sharedLink_achievable hB hA (by decide) hN
  exact ⟨⟨S, P, hS_pos, hS_le, hPDA⟩, by rwa [hK, show (Nat.choose 3 2 : ℝ) = 3 by norm_num] at ha⟩
end ArbitraryCarrier

/-! ### 4. Concrete `2-(3, 2, 2, 1)` four-division example and strict `t < L` witnesses -/

/-- The `12`-block `2-(3, 2, 2, 1)` GDD on `Fin 3 × Fin 2` of all transverse pairs across groups. -/
def sketch2Blocks : Finset (Finset (Fin 3 × Fin 2)) := BlockDesign.completeTransverseBlocks 3 2 2

/-- `sketch2Blocks` is a `2-(3, 2, 2, 1)` GDD with `12` blocks. -/
theorem isTGDD_sketch2Blocks : sketch2Blocks.IsTGDD 2 3 2 2 1 Prod.fst ∧ #sketch2Blocks = 12 :=
  have hB : sketch2Blocks.IsTGDD 2 3 2 2 1 Prod.fst :=
    BlockDesign.isTGDD_completeTransverseBlocks (by decide) (by decide)
  ⟨hB, hB.card_blocks_eq⟩

/-- Compressing `tGDDCandidatePDA` on `sketch2Blocks` and `oaFourThreeTwo` gives a `(12, 4, 3, 4)`
PDA. -/
theorem sketch2_isPDA :
    ∃ P : Matrix (TGDDRow (Fin 4) 2 2) sketch2Blocks (PDAEntry (Fin 4)), IsPDA 12 4 3 4 P := by
  have hB := isTGDD_sketch2Blocks.1; have hA := Matrix.isOrthogonalArray_oaFourThreeTwo
  exact castIsPDA (by decide) (by decide) (by decide)
    (by simpa using corollary_tGDD_case1_exact_S hB hA rfl rfl (by decide))
    (tGDD_isPDA_compressPDA hB hA (by decide) (by decide)).1

/-- Concrete `4`-division `(2, 12, 6, 3, 6)` MACC scheme on `sketch2Blocks` realizing `(3, 1)`. -/
theorem sketch2_macc_realizes :
    ∃ S : MACCScheme 2 12 6 6 4 (Subtype.val : sketch2Blocks → Finset (Fin 3 × Fin 2)) (ZMod 2),
      S.Realizes 3 1 := by
  have hB := isTGDD_sketch2Blocks.1; have hK := isTGDD_sketch2Blocks.2
  have hA := Matrix.isOrthogonalArray_oaFourThreeTwo
  have hS_cnt : #(usedLabels (tGDDCandidatePDA hB hA)) = 4 := by
    simpa using corollary_tGDD_case1_exact_S hB hA rfl rfl (by decide)
  let S₀ := tGDDProdMACCScheme hB hA (by decide) (by decide) (by decide : 0 < 6) (A_pkt := ZMod 2)
  have hreal₁ : S₀.Realizes 3 1 := (tGDDProdMACCScheme_realizes_exact hB hA (by decide) (by decide)
    (by decide : 0 < 6) (A_pkt := ZMod 2)).mono (by norm_num) (by rw [hS_cnt]; norm_num)
  exact ⟨S₀.castParams rfl hK (by decide) rfl (by decide),
    hreal₁.castParams rfl hK (by decide) rfl (by decide)⟩

/-- Strict `t < L` witness (`t = 1 < L = 2 = s < m = 3`) via `BlockDesign.lexSliceBlocks 3 2 2`. -/
theorem lexSlice_strict_t_lt_L_witness :
    (BlockDesign.lexSliceBlocks 3 2 2).IsTGDD 1 3 2 2 1 Prod.fst ∧
    Matrix.oaFourThreeTwo.IsOrthogonalArray 1 3 2 2 ∧
    IsExactMACCAchievable 2 #(BlockDesign.lexSliceBlocks 3 2 2) 6 6
      (Subtype.val : BlockDesign.lexSliceBlocks 3 2 2 → Finset (Fin 3 × Fin 2)) 3 1 := by
  have hB : (BlockDesign.lexSliceBlocks 3 2 2).IsTGDD 1 3 2 2 1 Prod.fst :=
    BlockDesign.isTGDD_lexSliceBlocks (by decide) (by decide) (by decide)
  have hA := Matrix.isOrthogonalArray_oaFourThreeTwo
  exact ⟨hB, hA, (theorem_tGDD_macc_scheme hB hA (by decide) (by decide)
    (by decide : 0 < 6)).mono (M' := 3) (R' := 1) (by norm_num) (by norm_num)⟩

/-- Concrete `2-(3, 2, 3, 1)` GDD (`t = 2 < L = 3 = s = m = 3`) with `fullCartesianOA`, witnessing
`#(usedLabels ...) < (2 - 1) ^ 2 * 2 ^ 3 = 8`. -/
theorem example3GDD_strict_lt_S :
    let B₃ := Finset.univ.image (BlockDesign.dualBlocks (BlockDesign.oaToBlocks
      Matrix.oaFourThreeTwo))
    ∃ (hB : B₃.IsTGDD 2 3 2 3 1 Prod.fst)
      (hA : (Matrix.fullCartesianOA (Fin 3) (Fin 2)).IsOrthogonalArray 1 3 2 3),
      #(usedLabels (tGDDCandidatePDA hB hA)) < 8 := by
  let B₃ := Finset.univ.image (BlockDesign.dualBlocks
    (BlockDesign.oaToBlocks Matrix.oaFourThreeTwo))
  have hB : B₃.IsTGDD 2 3 2 3 1 Prod.fst :=
    BlockDesign.isTGDD_dualBlocks_oaFourThreeTwo.isTGDD_image_of_lam_eq_one
  have hA : (Matrix.fullCartesianOA (Fin 3) (Fin 2)).IsOrthogonalArray 1 3 2 3 := by
    simpa using Matrix.isOrthogonalArray_fullCartesianOA (col := Fin 3) (α := Fin 2) (by decide)
  exact ⟨hB, hA, by simpa using strict_lt_S_two_three_three_one hB hA⟩

end Papers.arxiv_2310_20239
