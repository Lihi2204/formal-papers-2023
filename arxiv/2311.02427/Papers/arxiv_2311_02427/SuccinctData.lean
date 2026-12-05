module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.Defs
public import Papers.arxiv_2311_02427.RankSelectDS
public import Papers.arxiv_2311_02427.IntervalRMQCode

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Succinct Representation Layout & Combinatorial Decoding (Theorem 3)

This module constructs the concrete succinct Word-RAM representation of Section 4.2
(`main.tex:357-420`) for any normalized integer $t,d$-intersection representation
`R : IntTDRep n t d`:

1. For each axis `j : Fin d`, the endpoint-type sequence `tdString R j` of length `2 * t * n` over
   alphabet `{0, ..., 2 * t - 1}` stored via `RankSelectAt` (Lemma 8).
2. The `2 * d * t - 1` permutations `tdLeftPerm R p j` (`(p, j) ≠ (0, 0)`) and
   `tdRightPerm R p j` on `Fin n` stored via `PermAt` (Lemma 9) with inverse parameter `f`.
3. For `d = 1`, the `t` right-endpoint arrays `tdRMQArr R q` of length `n` stored via `RMQAt`
   (Lemma 10), together with exact RMQ-based interval reporting (`tdRMQ_intervalReport_spec`).
4. A single disjoint Word-RAM memory layout `SuccinctGraphAt` / `packSuccinctGraphMem` occupying
   `succinctGraphWords w f R` words of `w` bits.

## Main definitions

* `Papers.arxiv_2311_02427.tdString`, `tdLeftPerm`, `tdRightPerm`, `tdRMQArr`: combinatorial
  components of the Section 4.2 representation.
* `Papers.arxiv_2311_02427.succinctGraphWords`, `SuccinctGraphAt`, `packSuccinctGraphMem`:
  disjoint Word-RAM memory layout and packer.

## Main results

* `Papers.arxiv_2311_02427.strSelect_tdLeftPerm`, `strSelect_tdRightPerm`,
  `strSelect_tdString_zero_zero`: exact endpoint decoding identities.
* `Papers.arxiv_2311_02427.tdRMQ_intervalReport_spec`: exact duplicate-free 1D interval
  intersection reporting in `≤ 2 * deg(u) + 3` RMQ calls.
* `Papers.arxiv_2311_02427.packSuccinctGraphMem_spec`,
  `Papers.arxiv_2311_02427.packSuccinctGraphMem_eq_of_outside`: disjoint memory layout soundness.
-/

public section

namespace Papers.arxiv_2311_02427

/-! ### Endpoint-Type Strings `tdString` and Permutations `tdLeftPerm` / `tdRightPerm` -/

/-- Bijection between tagged endpoints `(v, p)` (left / right) and `Fin (2 * t * n)` on axis `j`. -/
noncomputable def tdEndpointEquiv {n t d : ℕ} (R : IntTDRep n t d) (j : Fin d) :
    (Fin n × Fin t) ⊕ (Fin n × Fin t) ≃ Fin (2 * t * n) :=
  Equiv.ofBijective
    (Sum.elim (fun vp ↦ R.left vp.1 vp.2 j) (fun vp ↦ R.right vp.1 vp.2 j))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨R.endpoints_distinct j, by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring⟩)

/-- Symbol at coordinate `i` on axis `j`: `2 * p` for left endpoint of box `p`, `2 * p + 1` for
right endpoint of box `p`. -/
noncomputable def tdEndpointSym {n t d : ℕ} (R : IntTDRep n t d) (j : Fin d)
    (i : Fin (2 * t * n)) : ℕ :=
  match (tdEndpointEquiv R j).symm i with
  | Sum.inl (_, p) => 2 * p.val
  | Sum.inr (_, p) => 2 * p.val + 1

/-- Axis-`j` endpoint-type string `S_j` of length `2 * t * n` over `{0, ..., 2 * t - 1}`. -/
noncomputable def tdString {n t d : ℕ} (R : IntTDRep n t d) (j : Fin d) : List ℕ :=
  List.ofFn (tdEndpointSym R j)

theorem tdString_length {n t d : ℕ} (R : IntTDRep n t d) (j : Fin d) :
    (tdString R j).length = 2 * t * n := by
  simp [tdString]

theorem tdString_lt {n t d : ℕ} (R : IntTDRep n t d) (j : Fin d) :
    ∀ v ∈ tdString R j, v < 2 * t := by
  intro v hv
  simp only [tdString, List.mem_ofFn] at hv
  rcases hv with ⟨i, rfl⟩
  dsimp only [tdEndpointSym]
  cases hq : (tdEndpointEquiv R j).symm i with
  | inl vp => simp only; omega
  | inr vp => simp only; omega

theorem tdString_get_left {n t d : ℕ} (R : IntTDRep n t d) (v : Fin n) (p : Fin t) (j : Fin d) :
    (tdString R j)[(R.left v p j).val]'(by rw [tdString_length]; exact (R.left v p j).isLt) =
      2 * p.val := by
  simp only [tdString, List.getElem_ofFn, Fin.eta, tdEndpointSym]
  have hsymm : (tdEndpointEquiv R j).symm (R.left v p j) = Sum.inl (v, p) := by
    apply (tdEndpointEquiv R j).injective
    rw [Equiv.apply_symm_apply]; rfl
  rw [hsymm]

theorem tdString_get_right {n t d : ℕ} (R : IntTDRep n t d) (v : Fin n) (p : Fin t) (j : Fin d) :
    (tdString R j)[(R.right v p j).val]'(by rw [tdString_length]; exact (R.right v p j).isLt) =
      2 * p.val + 1 := by
  simp only [tdString, List.getElem_ofFn, Fin.eta, tdEndpointSym]
  have hsymm : (tdEndpointEquiv R j).symm (R.right v p j) = Sum.inr (v, p) := by
    apply (tdEndpointEquiv R j).injective
    rw [Equiv.apply_symm_apply]; rfl
  rw [hsymm]

private lemma list_count_ofFn {m : ℕ} (f : Fin m → ℕ) (c : ℕ) :
    (List.ofFn f).count c = (Finset.univ.filter fun i : Fin m ↦ f i = c).card := by
  rw [List.count_eq_length_filter]
  have h1 : ((List.ofFn f).filter (· == c)).length =
      ((List.finRange m).filter fun i : Fin m ↦ f i == c).length := by
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]; rfl
  rw [h1]
  have h2 : (Finset.univ.filter fun i : Fin m ↦ f i = c).val =
      ((List.finRange m).filter fun i : Fin m ↦ f i == c : List (Fin m)) := by
    change Multiset.filter _ (List.finRange m : Multiset (Fin m)) = _
    rw [Multiset.filter_coe]
    rfl
  rw [Finset.card, h2, Multiset.coe_card]

theorem tdString_count_even {n t d : ℕ} (R : IntTDRep n t d) (p : Fin t) (j : Fin d) :
    (tdString R j).count (2 * p.val) = n := by
  dsimp only [tdString]
  rw [list_count_ofFn]
  have hset : (Finset.univ.filter fun i : Fin (2 * t * n) ↦ tdEndpointSym R j i = 2 * p.val) =
      Finset.univ.image (fun v : Fin n ↦ R.left v p j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      dsimp only [tdEndpointSym] at h
      cases hq : (tdEndpointEquiv R j).symm i with
      | inl vp =>
        simp only [hq] at h
        have hpq : vp.2 = p := Fin.ext (by omega)
        refine ⟨vp.1, ?_⟩
        have happ := congrArg (tdEndpointEquiv R j) hq
        rw [Equiv.apply_symm_apply] at happ
        simpa [tdEndpointEquiv, hpq] using happ.symm
      | inr vp => simp only [hq] at h; omega
    · rintro ⟨v, rfl⟩
      have hsymm : (tdEndpointEquiv R j).symm (R.left v p j) = Sum.inl (v, p) := by
        apply (tdEndpointEquiv R j).injective; rw [Equiv.apply_symm_apply]; rfl
      simp [tdEndpointSym, hsymm]
  rw [hset, Finset.card_image_of_injective _ (fun u v huv ↦ by
    have h := R.endpoints_distinct j (a₁ := Sum.inl (u, p)) (a₂ := Sum.inl (v, p)) huv
    exact congrArg Prod.fst (Sum.inl.inj h)), Finset.card_fin]

theorem tdString_count_odd {n t d : ℕ} (R : IntTDRep n t d) (p : Fin t) (j : Fin d) :
    (tdString R j).count (2 * p.val + 1) = n := by
  dsimp only [tdString]
  rw [list_count_ofFn]
  have hset : (Finset.univ.filter fun i : Fin (2 * t * n) ↦
        tdEndpointSym R j i = 2 * p.val + 1) =
      Finset.univ.image (fun v : Fin n ↦ R.right v p j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      dsimp only [tdEndpointSym] at h
      cases hq : (tdEndpointEquiv R j).symm i with
      | inl vp => simp only [hq] at h; omega
      | inr vp =>
        simp only [hq] at h
        have hpq : vp.2 = p := Fin.ext (by omega)
        refine ⟨vp.1, ?_⟩
        have happ := congrArg (tdEndpointEquiv R j) hq
        rw [Equiv.apply_symm_apply] at happ
        simpa [tdEndpointEquiv, hpq] using happ.symm
    · rintro ⟨v, rfl⟩
      have hsymm : (tdEndpointEquiv R j).symm (R.right v p j) = Sum.inr (v, p) := by
        apply (tdEndpointEquiv R j).injective; rw [Equiv.apply_symm_apply]; rfl
      simp [tdEndpointSym, hsymm]
  rw [hset, Finset.card_image_of_injective _ (fun u v huv ↦ by
    have h := R.endpoints_distinct j (a₁ := Sum.inr (u, p)) (a₂ := Sum.inr (v, p)) huv
    exact congrArg Prod.fst (Sum.inr.inj h)), Finset.card_fin]

private lemma strRank_lt_of_getElem {S : List ℕ} {c a b : ℕ}
    (ha : a < S.length) (hab : a < b) (hget : S[a]'ha = c) :
    strRank S c a < strRank S c b := by
  rw [strRank_eq, strRank_eq]
  have hsplit : S.take b = S.take a ++ (S.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_cancel' (le_of_lt hab)]
  rw [hsplit, List.count_append]
  have hpos : 0 < ((S.drop a).take (b - a)).count c := by
    have hlen : 0 < ((S.drop a).take (b - a)).length := by simp; omega
    have h0 : ((S.drop a).take (b - a))[0]'hlen = c := by
      simp [List.getElem_take, List.getElem_drop, hget]
    exact List.count_pos_iff.mpr (h0 ▸ List.getElem_mem hlen)
  omega

private lemma strRank_le_mono {S : List ℕ} {c a b : ℕ} (hab : a ≤ b) :
    strRank S c a ≤ strRank S c b := by
  rw [strRank_eq, strRank_eq]
  have hsplit : S.take b = S.take a ++ (S.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_cancel' hab]
  rw [hsplit, List.count_append]; omega

theorem strRank_tdString_left_lt {n t d : ℕ} (R : IntTDRep n t d)
    (v : Fin n) (p : Fin t) (j : Fin d) :
    strRank (tdString R j) (2 * p.val) (R.left v p j).val < n := by
  have h1 := strRank_lt_of_getElem (S := tdString R j) (c := 2 * p.val)
    (a := (R.left v p j).val) (b := (tdString R j).length)
    (by rw [tdString_length]; exact (R.left v p j).isLt)
    (by rw [tdString_length]; exact (R.left v p j).isLt)
    (tdString_get_left R v p j)
  have h2 : strRank (tdString R j) (2 * p.val) (tdString R j).length = n := by
    rw [strRank_eq, List.take_length, tdString_count_even]
  omega

theorem strRank_tdString_right_lt {n t d : ℕ} (R : IntTDRep n t d)
    (v : Fin n) (p : Fin t) (j : Fin d) :
    strRank (tdString R j) (2 * p.val + 1) (R.right v p j).val < n := by
  have h1 := strRank_lt_of_getElem (S := tdString R j) (c := 2 * p.val + 1)
    (a := (R.right v p j).val) (b := (tdString R j).length)
    (by rw [tdString_length]; exact (R.right v p j).isLt)
    (by rw [tdString_length]; exact (R.right v p j).isLt)
    (tdString_get_right R v p j)
  have h2 : strRank (tdString R j) (2 * p.val + 1) (tdString R j).length = n := by
    rw [strRank_eq, List.take_length, tdString_count_odd]
  omega

/-- Left-endpoint rank permutation `π_{(p, j)}` on `Fin n`. -/
noncomputable def tdLeftPerm {n t d : ℕ} (R : IntTDRep n t d) (p : Fin t) (j : Fin d) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun v : Fin n ↦
      ⟨strRank (tdString R j) (2 * p.val) (R.left v p j).val, strRank_tdString_left_lt R v p j⟩)
    (Finite.injective_iff_bijective.mp fun u v huv ↦ by
      have hval : strRank (tdString R j) (2 * p.val) (R.left u p j).val =
          strRank (tdString R j) (2 * p.val) (R.left v p j).val := congrArg Fin.val huv
      rcases lt_trichotomy (R.left u p j).val (R.left v p j).val with hlt | heq | hgt
      · have := strRank_lt_of_getElem (S := tdString R j) (c := 2 * p.val)
          (by rw [tdString_length]; exact (R.left u p j).isLt) hlt (tdString_get_left R u p j)
        omega
      · have h := R.endpoints_distinct j (a₁ := Sum.inl (u, p)) (a₂ := Sum.inl (v, p)) (Fin.ext heq)
        exact congrArg Prod.fst (Sum.inl.inj h)
      · have := strRank_lt_of_getElem (S := tdString R j) (c := 2 * p.val)
          (by rw [tdString_length]; exact (R.left v p j).isLt) hgt (tdString_get_left R v p j)
        omega)

/-- Right-endpoint rank permutation `ρ_{(p, j)}` on `Fin n`. -/
noncomputable def tdRightPerm {n t d : ℕ} (R : IntTDRep n t d) (p : Fin t) (j : Fin d) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun v : Fin n ↦
      ⟨strRank (tdString R j) (2 * p.val + 1) (R.right v p j).val,
        strRank_tdString_right_lt R v p j⟩)
    (Finite.injective_iff_bijective.mp fun u v huv ↦ by
      have hval : strRank (tdString R j) (2 * p.val + 1) (R.right u p j).val =
          strRank (tdString R j) (2 * p.val + 1) (R.right v p j).val := congrArg Fin.val huv
      rcases lt_trichotomy (R.right u p j).val (R.right v p j).val with hlt | heq | hgt
      · have := strRank_lt_of_getElem (S := tdString R j) (c := 2 * p.val + 1)
          (by rw [tdString_length]; exact (R.right u p j).isLt) hlt (tdString_get_right R u p j)
        omega
      · have h := R.endpoints_distinct j (a₁ := Sum.inr (u, p)) (a₂ := Sum.inr (v, p)) (Fin.ext heq)
        exact congrArg Prod.fst (Sum.inr.inj h)
      · have := strRank_lt_of_getElem (S := tdString R j) (c := 2 * p.val + 1)
          (by rw [tdString_length]; exact (R.right v p j).isLt) hgt (tdString_get_right R v p j)
        omega)

theorem tdLeftPerm_val {n t d : ℕ} (R : IntTDRep n t d) (p : Fin t) (j : Fin d) (v : Fin n) :
    (tdLeftPerm R p j v).val = strRank (tdString R j) (2 * p.val) (R.left v p j).val := by
  rfl

theorem tdRightPerm_val {n t d : ℕ} (R : IntTDRep n t d) (p : Fin t) (j : Fin d) (v : Fin n) :
    (tdRightPerm R p j v).val = strRank (tdString R j) (2 * p.val + 1) (R.right v p j).val := by
  rfl

/-- Exact left-endpoint decoding via `select_{2p}(π_{(p,j)}(v), S_j) = l^v_{p,j}`. -/
theorem strSelect_tdLeftPerm {n t d : ℕ} (R : IntTDRep n t d)
    (v : Fin n) (p : Fin t) (j : Fin d) :
    strSelect (tdString R j) (2 * p.val) (tdLeftPerm R p j v).val = (R.left v p j).val := by
  have hlt : (R.left v p j).val < (tdString R j).length := by
    rw [tdString_length]; exact (R.left v p j).isLt
  exact strSelect_eq_of_rank_and_get hlt (tdString_get_left R v p j) rfl

/-- Exact right-endpoint decoding via `select_{2p+1}(ρ_{(p,j)}(v), S_j) = r^v_{p,j}`. -/
theorem strSelect_tdRightPerm {n t d : ℕ} (R : IntTDRep n t d)
    (v : Fin n) (p : Fin t) (j : Fin d) :
    strSelect (tdString R j) (2 * p.val + 1) (tdRightPerm R p j v).val = (R.right v p j).val := by
  have hlt : (R.right v p j).val < (tdString R j).length := by
    rw [tdString_length]; exact (R.right v p j).isLt
  exact strSelect_eq_of_rank_and_get hlt (tdString_get_right R v p j) rfl

/-- By WLOG condition (i) (`first_left_strictMono`), `π_{(0,0)}` is the identity permutation, so it
need not be stored explicitly (reducing the permutation count from `2 d t` to `2 d t - 1`). -/
theorem tdLeftPerm_zero_zero {n t d : ℕ} (R : IntTDRep n t d) (hd : 0 < d) (ht : 0 < t) :
    tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ = Equiv.refl (Fin n) := by
  have hmono : StrictMono (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩) := by
    intro u v huv
    change strRank (tdString R ⟨0, hd⟩) 0 (R.left u ⟨0, ht⟩ ⟨0, hd⟩).val <
      strRank (tdString R ⟨0, hd⟩) 0 (R.left v ⟨0, ht⟩ ⟨0, hd⟩).val
    exact strRank_lt_of_getElem
      (by rw [tdString_length]; exact (R.left u ⟨0, ht⟩ ⟨0, hd⟩).isLt)
      (R.first_left_strictMono hd ht huv)
      (tdString_get_left R u ⟨0, ht⟩ ⟨0, hd⟩)
  ext v
  -- Any strictly monotone function `f : Fin n → Fin n` is the identity.
  have hge : ∀ k (hk : k < n), k ≤ (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ ⟨k, hk⟩).val := by
    intro k; induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ ⟨k, by omega⟩).val <
          (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ ⟨k + 1, hk⟩).val :=
        hmono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by simp)
      omega
  have hle : ∀ k (hk : k < n), (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ ⟨n - 1 - k, by omega⟩).val ≤
      n - 1 - k := by
    intro k; induction k with
    | zero => intro hk; have := (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ ⟨n - 1 - 0, by omega⟩).isLt; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ ⟨n - 1 - (k + 1), by omega⟩).val <
          (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ ⟨n - 1 - k, by omega⟩).val :=
        hmono (show (⟨n - 1 - (k + 1), by omega⟩ : Fin n) < ⟨n - 1 - k, by omega⟩ by
          simp; omega)
      omega
  have hv := v.isLt
  have h1 : v.val ≤ (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ v).val := by
    simpa [Fin.eta] using hge v.val hv
  have h2 := hle (n - 1 - v.val) (by omega)
  have hidx : (⟨n - 1 - (n - 1 - v.val), by omega⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
  have h2' : (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ v).val ≤ v.val := by
    rw [hidx] at h2; omega
  change (tdLeftPerm R ⟨0, ht⟩ ⟨0, hd⟩ v).val = v.val
  omega

/-- Direct decoding of `l^v_{0,0}` from `S_0` alone (`select_0(v, S_0) = l^v_{0,0}`). -/
theorem strSelect_tdString_zero_zero {n t d : ℕ} (R : IntTDRep n t d)
    (hd : 0 < d) (ht : 0 < t) (v : Fin n) :
    strSelect (tdString R ⟨0, hd⟩) 0 v.val = (R.left v ⟨0, ht⟩ ⟨0, hd⟩).val := by
  have h := strSelect_tdLeftPerm R v ⟨0, ht⟩ ⟨0, hd⟩
  rw [tdLeftPerm_zero_zero R hd ht] at h
  simpa using h

/-! ### 1D (`d = 1`) RMQ Right-Endpoint Arrays and Exact Reporting (Lemma 10) -/

/-- For `d = 1` and box index `q : Fin t`, the length-`n` array of right endpoints of the `q`-th
intervals `{[l^v_q, r^v_q] | v ∈ Fin n}` ordered by increasing left endpoint `l^v_q`. -/
noncomputable def tdRMQArr {n t : ℕ} (R : IntTDRep n t 1) (q : Fin t) : List ℕ :=
  List.ofFn fun k : Fin n ↦ (R.right ((tdLeftPerm R q 0).symm k) q 0).val

theorem tdRMQArr_length {n t : ℕ} (R : IntTDRep n t 1) (q : Fin t) :
    (tdRMQArr R q).length = n := by
  simp [tdRMQArr]

/-- Exact 1D interval intersection reporting via `intervalReport` (`IntervalRMQCode`):
for any `u : Fin n`, `p, q : Fin t`, letting `c = strRank (tdString R 0) (2 * q) (R.right u p 0)`
and `s = (R.left u p 0).val`, `intervalReport (tdRMQArr R q) c s` reports duplicate-free ALL
left-endpoint ranks `k < n` whose interval `[l^v_q, r^v_q]` intersects `[l^u_p, r^u_p]`,
in at most `2 * (R.toGraph.degree u) + 3` RMQ calls. -/
theorem tdRMQ_intervalReport_spec {n t : ℕ} (R : IntTDRep n t 1)
    (u : Fin n) [Fintype (R.toGraph.neighborSet u)] (p q : Fin t) :
    let c := strRank (tdString R 0) (2 * q.val) (R.right u p 0).val
    let s := (R.left u p 0).val
    let res := intervalReport (tdRMQArr R q) c s
    res.1.Nodup ∧
    (∀ k, k ∈ res.1 ↔
      ∃ hk : k < n, R.axisIntersects u p ((tdLeftPerm R q 0).symm ⟨k, hk⟩) q 0) ∧
    res.2 ≤ 2 * R.toGraph.degree u + 3 := by
  dsimp only
  set c := strRank (tdString R 0) (2 * q.val) (R.right u p 0).val
  set s := (R.left u p 0).val
  have hc_le_n : c ≤ n := by
    have h1 := strRank_le_mono (S := tdString R 0) (c := 2 * q.val)
      (a := (R.right u p 0).val) (b := (tdString R 0).length)
      (by rw [tdString_length]; exact le_of_lt (R.right u p 0).isLt)
    have h2 : strRank (tdString R 0) (2 * q.val) (tdString R 0).length = n := by
      rw [strRank_eq, List.take_length, tdString_count_even]
    omega
  have hlt_c_iff : ∀ (k : ℕ) (hk : k < n),
      k < c ↔ (R.left ((tdLeftPerm R q 0).symm ⟨k, hk⟩) q 0).val ≤ (R.right u p 0).val := by
    intro k hk
    set v := (tdLeftPerm R q 0).symm ⟨k, hk⟩
    have hk_eq : k = strRank (tdString R 0) (2 * q.val) (R.left v q 0).val := by
      have := congrArg Fin.val ((tdLeftPerm R q 0).apply_symm_apply ⟨k, hk⟩)
      exact this.symm
    have hne : (R.left v q 0).val ≠ (R.right u p 0).val := by
      intro heq
      have h := R.endpoints_distinct 0 (a₁ := Sum.inl (v, q)) (a₂ := Sum.inr (u, p)) (Fin.ext heq)
      simp at h
    constructor
    · intro hkc
      by_contra hnot
      have hgt : (R.right u p 0).val < (R.left v q 0).val := by omega
      have hle := strRank_le_mono (S := tdString R 0) (c := 2 * q.val) (le_of_lt hgt)
      omega
    · intro hle
      have hlt : (R.left v q 0).val < (R.right u p 0).val := by omega
      have hstr := strRank_lt_of_getElem (S := tdString R 0) (c := 2 * q.val)
        (by rw [tdString_length]; exact (R.left v q 0).isLt) hlt (tdString_get_left R v q 0)
      omega
  have hgetD : ∀ (k : ℕ) (hk : k < n),
      (tdRMQArr R q).getD k 0 = (R.right ((tdLeftPerm R q 0).symm ⟨k, hk⟩) q 0).val := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [tdRMQArr_length]; exact hk)]
    simp [tdRMQArr]
  obtain ⟨hnodup, hmem, hcalls⟩ := intervalReport_spec (tdRMQArr R q) c s
  refine ⟨hnodup, ?_, ?_⟩
  · intro k
    rw [hmem]
    constructor
    · rintro ⟨hkc, hs_le⟩
      have hk : k < n := lt_of_lt_of_le hkc hc_le_n
      refine ⟨hk, R.axisIntersects_iff.mpr ⟨?_, (hlt_c_iff k hk).mp hkc⟩⟩
      rw [hgetD k hk] at hs_le; exact hs_le
    · rintro ⟨hk, hint⟩
      obtain ⟨h1, h2⟩ := R.axisIntersects_iff.mp hint
      refine ⟨(hlt_c_iff k hk).mpr h2, ?_⟩
      rw [hgetD k hk]; exact h1
  · -- Cardinality of `{k < c | s ≤ R[k]}` is at most `degree u + 1`.
    set Q := (Finset.range c).filter fun k ↦ s ≤ (tdRMQArr R q).getD k 0
    have hcard : Q.card ≤ R.toGraph.degree u + 1 := by
      have hinj : Set.InjOn (fun k ↦ if hk : k < n then (tdLeftPerm R q 0).symm ⟨k, hk⟩ else u)
          (Q : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        have h1 : k₁ < n :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1) hc_le_n
        have h2 : k₂ < n :=
          lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1) hc_le_n
        simp only [h1, h2, ↓reduceDIte] at heq
        exact congrArg Fin.val ((tdLeftPerm R q 0).symm.injective heq)
      have hsub : Q.image (fun k ↦ if hk : k < n then (tdLeftPerm R q 0).symm ⟨k, hk⟩ else u) ⊆
          insert u (R.toGraph.neighborFinset u) := by
        intro v hv
        simp only [Q, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hv
        rcases hv with ⟨k, ⟨hkc, hs_le⟩, rfl⟩
        have hk : k < n := lt_of_lt_of_le hkc hc_le_n
        simp only [hk, ↓reduceDIte]
        set wv := (tdLeftPerm R q 0).symm ⟨k, hk⟩
        by_cases hwu : wv = u
        · rw [hwu]; exact Finset.mem_insert_self u _
        · apply Finset.mem_insert_of_mem
          rw [SimpleGraph.mem_neighborFinset, IntTDRep.toGraph_adj]
          refine ⟨Ne.symm hwu, p, q, R.boxIntersects_iff.mpr fun j ↦ ?_⟩
          have hj : j = 0 := Subsingleton.elim j 0
          rw [hj, R.axisIntersects_iff]
          rw [hgetD k hk] at hs_le
          exact ⟨hs_le, (hlt_c_iff k hk).mp hkc⟩
      have h1 := Finset.card_image_of_injOn hinj
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_insert_le u (R.toGraph.neighborFinset u)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
      omega
    omega

/-! ### Disjoint Word-RAM Memory Layout `SuccinctGraphAt` -/

/-- Helper: word count of left permutation `(p, j)` (0 for `(0, 0)`, else `permWords`). -/
@[expose] noncomputable def tdPiSlotWords {n t d : ℕ} (w f : ℕ) (R : IntTDRep n t d)
    (idx : ℕ) : ℕ :=
  if idx = 0 then 0
  else if h : idx / t < d ∧ idx % t < t then
    permWords w (tdLeftPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f
  else 0

/-- Helper: word count of right permutation `(p, j)` at linear slot `idx = j * t + p`. -/
@[expose] noncomputable def tdRhoSlotWords {n t d : ℕ} (w f : ℕ) (R : IntTDRep n t d)
    (idx : ℕ) : ℕ :=
  if h : idx / t < d ∧ idx % t < t then
    permWords w (tdRightPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f
  else 0

/-- Helper: word count of axis-`j` `RankSelectAt`. -/
@[expose] noncomputable def tdSSlotWords {n t d : ℕ} (w : ℕ) (R : IntTDRep n t d) (j : ℕ) : ℕ :=
  if h : j < d then rsWords w (2 * t) (tdString R ⟨j, h⟩) (tdString_lt R ⟨j, h⟩) else 0

/-- Helper: word count of `d = 1` RMQ slot `q`. -/
@[expose] noncomputable def tdRMQSlotWords {n t d : ℕ} (w : ℕ) (R : IntTDRep n t d) (q : ℕ) : ℕ :=
  if hd : d = 1 then
    if hq : q < t then rmqWords w (tdRMQArr (hd ▸ R) ⟨q, hq⟩) else 0
  else 0

/-- Base word address of the `d`-entry `S` pointer table. -/
@[expose] def sgSPTAddr (addr : ℕ) : ℕ := addr + 7

/-- Base word address of the `d * t`-entry `π` pointer table. -/
@[expose] def sgPiPTAddr (addr d : ℕ) : ℕ := sgSPTAddr addr + d

/-- Base word address of the `d * t`-entry `ρ` pointer table. -/
@[expose] def sgRhoPTAddr (addr t d : ℕ) : ℕ := sgPiPTAddr addr d + d * t

/-- Base word address of the `d = 1` RMQ pointer table. -/
@[expose] def sgRMQPTAddr (addr t d : ℕ) : ℕ := sgRhoPTAddr addr t d + d * t

/-- Start word address of the payload region (right after header + pointer tables). -/
@[expose] def sgPayloadAddr (addr t d : ℕ) : ℕ :=
  sgRMQPTAddr addr t d + if d = 1 then t else 0

/-- Word address of axis-`j` `RankSelectAt` (`j ≤ d`). -/
@[expose] noncomputable def sgSAddr {n t d : ℕ} (addr w : ℕ) (R : IntTDRep n t d) (j : ℕ) : ℕ :=
  sgPayloadAddr addr t d + ((List.range j).map (tdSSlotWords w R)).sum

/-- Word address of left-permutation slot `idx` (`idx ≤ d * t`). -/
@[expose] noncomputable def sgPiAddr {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d)
    (idx : ℕ) : ℕ :=
  sgSAddr addr w R d + ((List.range idx).map (tdPiSlotWords w f R)).sum

/-- Word address of right-permutation slot `idx` (`idx ≤ d * t`). -/
@[expose] noncomputable def sgRhoAddr {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d)
    (idx : ℕ) : ℕ :=
  sgPiAddr addr w f R (d * t) + ((List.range idx).map (tdRhoSlotWords w f R)).sum

/-- Word address of `d = 1` RMQ slot `q` (`q ≤ t`). -/
@[expose] noncomputable def sgRMQAddr {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d)
    (q : ℕ) : ℕ :=
  sgRhoAddr addr w f R (d * t) + ((List.range q).map (tdRMQSlotWords w R)).sum

/-- Total `w`-bit words occupied by `SuccinctGraphAt addr w f R`. -/
@[expose] noncomputable def succinctGraphWords {n t d : ℕ} (w f : ℕ) (R : IntTDRep n t d) : ℕ :=
  sgRMQAddr 0 w f R (if d = 1 then t else 0)

theorem sgSAddr_eq_add {n t d : ℕ} (addr w : ℕ) (R : IntTDRep n t d) (j : ℕ) :
    sgSAddr addr w R j = addr + sgSAddr 0 w R j := by
  dsimp only [sgSAddr, sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; omega

theorem sgPiAddr_eq_add {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d) (idx : ℕ) :
    sgPiAddr addr w f R idx = addr + sgPiAddr 0 w f R idx := by
  dsimp only [sgPiAddr]; rw [sgSAddr_eq_add]; omega

theorem sgRhoAddr_eq_add {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d) (idx : ℕ) :
    sgRhoAddr addr w f R idx = addr + sgRhoAddr 0 w f R idx := by
  dsimp only [sgRhoAddr]; rw [sgPiAddr_eq_add]; omega

theorem sgRMQAddr_eq_add {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d) (q : ℕ) :
    sgRMQAddr addr w f R q = addr + sgRMQAddr 0 w f R q := by
  dsimp only [sgRMQAddr]; rw [sgRhoAddr_eq_add]; omega

/-- Unified Word-RAM memory layout predicate for Theorem 3 (`thm:tdintervalub`):
7-word header, pointer tables for `S_j`, `π_{(p,j)}`, `ρ_{(p,j)}`, and (for `d = 1`) `RMQ_q`,
followed by disjointly packed `RankSelectAt`, `PermAt`, and `RMQAt` payloads. -/
@[expose] def SuccinctGraphAt {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d)
    (mem : ℕ → ℕ) : Prop :=
  mem (addr + 0) = n ∧
  mem (addr + 1) = t ∧
  mem (addr + 2) = d ∧
  mem (addr + 3) = sgSPTAddr addr ∧
  mem (addr + 4) = sgPiPTAddr addr d ∧
  mem (addr + 5) = sgRhoPTAddr addr t d ∧
  mem (addr + 6) = sgRMQPTAddr addr t d ∧
  (∀ j : Fin d, mem (sgSPTAddr addr + j.val) = sgSAddr addr w R j.val ∧
    RankSelectAt (sgSAddr addr w R j.val) w (2 * t) (tdString R j) (tdString_lt R j) mem) ∧
  (∀ (j : Fin d) (p : Fin t),
    let idx := j.val * t + p.val
    mem (sgPiPTAddr addr d + idx) = sgPiAddr addr w f R idx ∧
    (idx ≠ 0 → PermAt (sgPiAddr addr w f R idx) w (tdLeftPerm R p j) f mem)) ∧
  (∀ (j : Fin d) (p : Fin t),
    let idx := j.val * t + p.val
    mem (sgRhoPTAddr addr t d + idx) = sgRhoAddr addr w f R idx ∧
    PermAt (sgRhoAddr addr w f R idx) w (tdRightPerm R p j) f mem) ∧
  (∀ (hd : d = 1) (q : Fin t),
    mem (sgRMQPTAddr addr t d + q.val) = sgRMQAddr addr w f R q.val ∧
    RMQAt (sgRMQAddr addr w f R q.val) w (tdRMQArr (hd ▸ R) q) mem)

private lemma idx_div_mod {t d : ℕ} (j : Fin d) (p : Fin t) :
    (j.val * t + p.val) / t = j.val ∧ (j.val * t + p.val) % t = p.val := by
  have ht : 0 < t := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 p)
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt p.isLt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]

private lemma idx_lt_dt {t d : ℕ} (j : Fin d) (p : Fin t) : j.val * t + p.val < d * t := by
  have h1 : (j.val + 1) * t ≤ d * t := Nat.mul_le_mul_right t j.isLt
  have h2 : (j.val + 1) * t = j.val * t + t := by ring
  omega

private lemma range_sum_split {m k : ℕ} (f : ℕ → ℕ) (hk : k < m) :
    ((List.range k).map f).sum + f k ≤ ((List.range m).map f).sum := by
  have h1 : ((List.range (k + 1)).map f).sum = ((List.range k).map f).sum + f k := by
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  rw [← h1]
  have h2 : List.range m = List.range (k + 1) ++ (List.range (m - (k + 1))).map (· + (k + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases hi : i < k + 1
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
  rw [h2, List.map_append, List.sum_append]; omega

private lemma range_sum_mono {k₁ k₂ : ℕ} (f : ℕ → ℕ) (h : k₁ ≤ k₂) :
    ((List.range k₁).map f).sum ≤ ((List.range k₂).map f).sum := by
  have h2 : List.range k₂ = List.range k₁ ++ (List.range (k₂ - k₁)).map (· + k₁) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases hi : i < k₁
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
  rw [h2, List.map_append, List.sum_append]; omega

/-- Sequential folding helper for packing a range of disjoint blocks into memory. -/
private noncomputable def packSeq (k : ℕ) (step : ℕ → (ℕ → ℕ) → (ℕ → ℕ)) (mem : ℕ → ℕ) : ℕ → ℕ :=
  match k with
  | 0 => mem
  | k + 1 => step k (packSeq k step mem)

private lemma packSeq_eq_outside (k : ℕ) (base : ℕ) (sz : ℕ → ℕ)
    (step : ℕ → (ℕ → ℕ) → (ℕ → ℕ))
    (hout : ∀ i mem a,
      (a < base + ((List.range i).map sz).sum ∨
        base + ((List.range i).map sz).sum + sz i ≤ a) → step i mem a = mem a)
    (mem : ℕ → ℕ) (a : ℕ)
    (ha : a < base ∨ base + ((List.range k).map sz).sum ≤ a) :
    packSeq k step mem a = mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsum : ((List.range (k + 1)).map sz).sum = ((List.range k).map sz).sum + sz k := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    rw [hsum] at ha
    dsimp only [packSeq]
    rw [hout k _ a (by omega), ih (by omega)]

private lemma packSeq_preserves_slot (k i : ℕ) (hi : i < k) (base : ℕ) (sz : ℕ → ℕ)
    (step : ℕ → (ℕ → ℕ) → (ℕ → ℕ))
    (hout : ∀ j mem a,
      (a < base + ((List.range j).map sz).sum ∨
        base + ((List.range j).map sz).sum + sz j ≤ a) → step j mem a = mem a)
    (mem : ℕ → ℕ) (a : ℕ)
    (_ha1 : base + ((List.range i).map sz).sum ≤ a)
    (ha2 : a < base + ((List.range i).map sz).sum + sz i) :
    packSeq k step mem a = step i (packSeq i step mem) a := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k
    · subst hik; rfl
    · dsimp only [packSeq]
      have hle : ((List.range i).map sz).sum + sz i ≤ ((List.range k).map sz).sum :=
        range_sum_split sz (by omega)
      rw [hout k _ a (Or.inl (by omega)), ih (by omega)]

/-- Explicit memory packer placing `SuccinctGraphAt addr w f R` inside
`[addr, addr + succinctGraphWords w f R)` without modifying any word outside that interval. -/
noncomputable def packSuccinctGraphMem {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d)
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let memS := packSeq d
    (fun j m ↦ if h : j < d then
      packRankSelectMem (sgSAddr addr w R j) w (2 * t) (tdString R ⟨j, h⟩) (tdString_lt R ⟨j, h⟩) m
    else m) mem
  let memPi := packSeq (d * t)
    (fun idx m ↦ if idx = 0 then m
    else if h : idx / t < d ∧ idx % t < t then
      packPermMem (sgPiAddr addr w f R idx) w (tdLeftPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f m
    else m) memS
  let memRho := packSeq (d * t)
    (fun idx m ↦ if h : idx / t < d ∧ idx % t < t then
      packPermMem (sgRhoAddr addr w f R idx) w (tdRightPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f m
    else m) memPi
  let memRMQ := packSeq (if d = 1 then t else 0)
    (fun q m ↦ if hd : d = 1 then
      if hq : q < t then packRMQMem (sgRMQAddr addr w f R q) w (tdRMQArr (hd ▸ R) ⟨q, hq⟩) m
      else m
    else m) memRho
  fun a ↦
    if a = addr + 0 then n
    else if a = addr + 1 then t
    else if a = addr + 2 then d
    else if a = addr + 3 then sgSPTAddr addr
    else if a = addr + 4 then sgPiPTAddr addr d
    else if a = addr + 5 then sgRhoPTAddr addr t d
    else if a = addr + 6 then sgRMQPTAddr addr t d
    else if sgSPTAddr addr ≤ a ∧ a < sgSPTAddr addr + d then
      sgSAddr addr w R (a - sgSPTAddr addr)
    else if sgPiPTAddr addr d ≤ a ∧ a < sgPiPTAddr addr d + d * t then
      sgPiAddr addr w f R (a - sgPiPTAddr addr d)
    else if sgRhoPTAddr addr t d ≤ a ∧ a < sgRhoPTAddr addr t d + d * t then
      sgRhoAddr addr w f R (a - sgRhoPTAddr addr t d)
    else if sgRMQPTAddr addr t d ≤ a ∧ a < sgPayloadAddr addr t d then
      sgRMQAddr addr w f R (a - sgRMQPTAddr addr t d)
    else memRMQ a

private lemma sg_header_lt_payload {addr t d a : ℕ} (ha : sgPayloadAddr addr t d ≤ a) :
    a ≠ addr + 0 ∧ a ≠ addr + 1 ∧ a ≠ addr + 2 ∧ a ≠ addr + 3 ∧ a ≠ addr + 4 ∧
    a ≠ addr + 5 ∧ a ≠ addr + 6 ∧
    ¬ (sgSPTAddr addr ≤ a ∧ a < sgSPTAddr addr + d) ∧
    ¬ (sgPiPTAddr addr d ≤ a ∧ a < sgPiPTAddr addr d + d * t) ∧
    ¬ (sgRhoPTAddr addr t d ≤ a ∧ a < sgRhoPTAddr addr t d + d * t) ∧
    ¬ (sgRMQPTAddr addr t d ≤ a ∧ a < sgPayloadAddr addr t d) := by
  dsimp only [sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr] at ha ⊢
  omega

private lemma packSuccinctGraphMem_eq_payload {n t d addr w f a : ℕ} (R : IntTDRep n t d)
    (mem : ℕ → ℕ) (ha : sgPayloadAddr addr t d ≤ a) :
    packSuccinctGraphMem addr w f R mem a =
      packSeq (if d = 1 then t else 0)
        (fun q m ↦ if hd : d = 1 then
          if hq : q < t then packRMQMem (sgRMQAddr addr w f R q) w (tdRMQArr (hd ▸ R) ⟨q, hq⟩) m
          else m else m)
        (packSeq (d * t)
          (fun idx m ↦ if h : idx / t < d ∧ idx % t < t then
            packPermMem (sgRhoAddr addr w f R idx) w
              (tdRightPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f m
          else m)
          (packSeq (d * t)
            (fun idx m ↦ if idx = 0 then m
            else if h : idx / t < d ∧ idx % t < t then
              packPermMem (sgPiAddr addr w f R idx) w
                (tdLeftPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f m
            else m)
            (packSeq d
              (fun j m ↦ if h : j < d then
                packRankSelectMem (sgSAddr addr w R j) w (2 * t) (tdString R ⟨j, h⟩)
                  (tdString_lt R ⟨j, h⟩) m else m) mem))) a := by
  have hhdr := sg_header_lt_payload ha
  dsimp only [packSuccinctGraphMem]
  simp only [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1,
    hhdr.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.1,
    hhdr.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]

/-- `packSuccinctGraphMem` leaves every word outside `[addr, addr + succinctGraphWords w f R)`
untouched. -/
theorem packSuccinctGraphMem_eq_of_outside {n t d addr w f a : ℕ} (R : IntTDRep n t d)
    (mem : ℕ → ℕ) (hout : a < addr ∨ addr + succinctGraphWords w f R ≤ a) :
    packSuccinctGraphMem addr w f R mem a = mem a := by
  have htot : addr + succinctGraphWords w f R = sgRMQAddr addr w f R (if d = 1 then t else 0) :=
    (sgRMQAddr_eq_add addr w f R _).symm
  rw [htot] at hout
  have hle_S : sgPayloadAddr addr t d ≤ sgSAddr addr w R d := by dsimp only [sgSAddr]; omega
  have hle_Pi : sgSAddr addr w R d ≤ sgPiAddr addr w f R (d * t) := by dsimp only [sgPiAddr]; omega
  have hle_Rho : sgPiAddr addr w f R (d * t) ≤ sgRhoAddr addr w f R (d * t) := by
    dsimp only [sgRhoAddr]; omega
  have hle_RMQ : sgRhoAddr addr w f R (d * t) ≤ sgRMQAddr addr w f R (if d = 1 then t else 0) := by
    dsimp only [sgRMQAddr]; omega
  have hge_p : addr + 7 ≤ sgPayloadAddr addr t d := by
    dsimp only [sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; omega
  have ha_out : a < addr ∨ sgPayloadAddr addr t d ≤ a := by omega
  have hneq_hdr : a ≠ addr + 0 ∧ a ≠ addr + 1 ∧ a ≠ addr + 2 ∧ a ≠ addr + 3 ∧ a ≠ addr + 4 ∧
      a ≠ addr + 5 ∧ a ≠ addr + 6 ∧
      ¬ (sgSPTAddr addr ≤ a ∧ a < sgSPTAddr addr + d) ∧
      ¬ (sgPiPTAddr addr d ≤ a ∧ a < sgPiPTAddr addr d + d * t) ∧
      ¬ (sgRhoPTAddr addr t d ≤ a ∧ a < sgRhoPTAddr addr t d + d * t) ∧
      ¬ (sgRMQPTAddr addr t d ≤ a ∧ a < sgPayloadAddr addr t d) := by
    dsimp only [sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr] at ha_out ⊢
    omega
  dsimp only [packSuccinctGraphMem]
  simp only [hneq_hdr.1, hneq_hdr.2.1, hneq_hdr.2.2.1, hneq_hdr.2.2.2.1, hneq_hdr.2.2.2.2.1,
    hneq_hdr.2.2.2.2.2.1, hneq_hdr.2.2.2.2.2.2.1, hneq_hdr.2.2.2.2.2.2.2.1,
    hneq_hdr.2.2.2.2.2.2.2.2.1, hneq_hdr.2.2.2.2.2.2.2.2.2.1, hneq_hdr.2.2.2.2.2.2.2.2.2.2,
    ↓reduceIte]
  have hRMQ_out : ∀ q m b,
      (b < sgRhoAddr addr w f R (d * t) + ((List.range q).map (tdRMQSlotWords w R)).sum ∨
        sgRhoAddr addr w f R (d * t) + ((List.range q).map (tdRMQSlotWords w R)).sum +
          tdRMQSlotWords w R q ≤ b) →
      (if hd : d = 1 then
        if hq : q < t then packRMQMem (sgRMQAddr addr w f R q) w (tdRMQArr (hd ▸ R) ⟨q, hq⟩) m
        else m else m) b = m b := by
    intro q m b hb; split_ifs with hd hq
    · subst hd
      apply packRMQMem_eq_of_outside; dsimp only [sgRMQAddr, tdRMQSlotWords] at hb ⊢
      split_ifs at hb <;> first | exact hb | contradiction
    · rfl
    · rfl
  have hRho_out : ∀ idx m b,
      (b < sgPiAddr addr w f R (d * t) + ((List.range idx).map (tdRhoSlotWords w f R)).sum ∨
        sgPiAddr addr w f R (d * t) + ((List.range idx).map (tdRhoSlotWords w f R)).sum +
          tdRhoSlotWords w f R idx ≤ b) →
      (if h : idx / t < d ∧ idx % t < t then
        packPermMem (sgRhoAddr addr w f R idx) w (tdRightPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f m
      else m) b = m b := by
    intro idx m b hb; split_ifs with h
    · apply packPermMem_eq_of_outside; dsimp only [sgRhoAddr, tdRhoSlotWords] at hb ⊢
      split_ifs at hb; exact hb
    · rfl
  have hPi_out : ∀ idx m b,
      (b < sgSAddr addr w R d + ((List.range idx).map (tdPiSlotWords w f R)).sum ∨
        sgSAddr addr w R d + ((List.range idx).map (tdPiSlotWords w f R)).sum +
          tdPiSlotWords w f R idx ≤ b) →
      (if idx = 0 then m
      else if h : idx / t < d ∧ idx % t < t then
        packPermMem (sgPiAddr addr w f R idx) w (tdLeftPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f m
      else m) b = m b := by
    intro idx m b hb; split_ifs with h0 h
    · rfl
    · apply packPermMem_eq_of_outside; dsimp only [sgPiAddr, tdPiSlotWords] at hb ⊢
      split_ifs at hb; exact hb
    · rfl
  have hS_out : ∀ j m b,
      (b < sgPayloadAddr addr t d + ((List.range j).map (tdSSlotWords w R)).sum ∨
        sgPayloadAddr addr t d + ((List.range j).map (tdSSlotWords w R)).sum +
          tdSSlotWords w R j ≤ b) →
      (if h : j < d then
        packRankSelectMem (sgSAddr addr w R j) w (2 * t) (tdString R ⟨j, h⟩)
          (tdString_lt R ⟨j, h⟩) m else m) b = m b := by
    intro j m b hb; split_ifs with h
    · apply packRankSelectMem_eq_of_outside; dsimp only [sgSAddr, tdSSlotWords] at hb ⊢
      split_ifs at hb; exact hb
    · rfl
  rw [packSeq_eq_outside _ (sgRhoAddr addr w f R (d * t)) (tdRMQSlotWords w R) _ hRMQ_out _ a
      (by dsimp only [sgRMQAddr] at hout; omega)]
  rw [packSeq_eq_outside _ (sgPiAddr addr w f R (d * t)) (tdRhoSlotWords w f R) _ hRho_out _ a
      (by dsimp only [sgRhoAddr] at hle_RMQ; omega)]
  rw [packSeq_eq_outside _ (sgSAddr addr w R d) (tdPiSlotWords w f R) _ hPi_out _ a
      (by dsimp only [sgPiAddr] at hle_Rho; omega)]
  rw [packSeq_eq_outside _ (sgPayloadAddr addr t d) (tdSSlotWords w R) _ hS_out _ a
      (by dsimp only [sgSAddr] at hle_Pi; omega)]

/-- `packSuccinctGraphMem` establishes `SuccinctGraphAt`. -/
theorem packSuccinctGraphMem_spec {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d)
    (mem : ℕ → ℕ) : SuccinctGraphAt addr w f R (packSuccinctGraphMem addr w f R mem) := by
  have hRMQ_out : ∀ q m b,
      (b < sgRhoAddr addr w f R (d * t) + ((List.range q).map (tdRMQSlotWords w R)).sum ∨
        sgRhoAddr addr w f R (d * t) + ((List.range q).map (tdRMQSlotWords w R)).sum +
          tdRMQSlotWords w R q ≤ b) →
      (if hd : d = 1 then
        if hq : q < t then packRMQMem (sgRMQAddr addr w f R q) w (tdRMQArr (hd ▸ R) ⟨q, hq⟩) m
        else m else m) b = m b := by
    intro q m b hb; split_ifs with hd hq
    · subst hd
      apply packRMQMem_eq_of_outside; dsimp only [sgRMQAddr, tdRMQSlotWords] at hb ⊢
      split_ifs at hb <;> first | exact hb | contradiction
    · rfl
    · rfl
  have hRho_out : ∀ idx m b,
      (b < sgPiAddr addr w f R (d * t) + ((List.range idx).map (tdRhoSlotWords w f R)).sum ∨
        sgPiAddr addr w f R (d * t) + ((List.range idx).map (tdRhoSlotWords w f R)).sum +
          tdRhoSlotWords w f R idx ≤ b) →
      (if h : idx / t < d ∧ idx % t < t then
        packPermMem (sgRhoAddr addr w f R idx) w (tdRightPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f m
      else m) b = m b := by
    intro idx m b hb; split_ifs with h
    · apply packPermMem_eq_of_outside; dsimp only [sgRhoAddr, tdRhoSlotWords] at hb ⊢
      split_ifs at hb; exact hb
    · rfl
  have hPi_out : ∀ idx m b,
      (b < sgSAddr addr w R d + ((List.range idx).map (tdPiSlotWords w f R)).sum ∨
        sgSAddr addr w R d + ((List.range idx).map (tdPiSlotWords w f R)).sum +
          tdPiSlotWords w f R idx ≤ b) →
      (if idx = 0 then m
      else if h : idx / t < d ∧ idx % t < t then
        packPermMem (sgPiAddr addr w f R idx) w (tdLeftPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f m
      else m) b = m b := by
    intro idx m b hb; split_ifs with h0 h
    · rfl
    · apply packPermMem_eq_of_outside; dsimp only [sgPiAddr, tdPiSlotWords] at hb ⊢
      split_ifs at hb; exact hb
    · rfl
  have hS_out : ∀ j m b,
      (b < sgPayloadAddr addr t d + ((List.range j).map (tdSSlotWords w R)).sum ∨
        sgPayloadAddr addr t d + ((List.range j).map (tdSSlotWords w R)).sum +
          tdSSlotWords w R j ≤ b) →
      (if h : j < d then
        packRankSelectMem (sgSAddr addr w R j) w (2 * t) (tdString R ⟨j, h⟩)
          (tdString_lt R ⟨j, h⟩) m else m) b = m b := by
    intro j m b hb; split_ifs with h
    · apply packRankSelectMem_eq_of_outside; dsimp only [sgSAddr, tdSSlotWords] at hb ⊢
      split_ifs at hb; exact hb
    · rfl
  dsimp only [SuccinctGraphAt]
  refine ⟨by simp [packSuccinctGraphMem], by simp [packSuccinctGraphMem],
    by simp [packSuccinctGraphMem], by simp [packSuccinctGraphMem],
    by simp [packSuccinctGraphMem], by simp [packSuccinctGraphMem],
    by simp [packSuccinctGraphMem], ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · dsimp only [packSuccinctGraphMem, sgSPTAddr]
      have hj := j.isLt
      simp only [show addr + 7 + j.val ≠ addr + 0 by omega,
        show addr + 7 + j.val ≠ addr + 1 by omega, show addr + 7 + j.val ≠ addr + 2 by omega,
        show addr + 7 + j.val ≠ addr + 3 by omega, show addr + 7 + j.val ≠ addr + 4 by omega,
        show addr + 7 + j.val ≠ addr + 5 by omega, show addr + 7 + j.val ≠ addr + 6 by omega,
        show addr + 7 ≤ addr + 7 + j.val ∧ addr + 7 + j.val < addr + 7 + d by omega,
        and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · set memS_j := packSeq j.val (fun j' m ↦ if h : j' < d then
        packRankSelectMem (sgSAddr addr w R j') w (2 * t) (tdString R ⟨j', h⟩)
          (tdString_lt R ⟨j', h⟩) m else m) mem
      refine rankSelectAt_of_eq_on (packRankSelectMem_spec (sgSAddr addr w R j.val) w (2 * t)
        (tdString R j) (tdString_lt R j) memS_j) fun a ha1 ha2 ↦ ?_
      have ha_p : sgPayloadAddr addr t d ≤ a := by dsimp only [sgSAddr] at ha1; omega
      have hsz : tdSSlotWords w R j.val = rsWords w (2 * t) (tdString R j) (tdString_lt R j) := by
        dsimp only [tdSSlotWords]; split_ifs <;> first | rfl | exact absurd j.isLt ‹_›
      have hle_S : a < sgSAddr addr w R d := by
        have := range_sum_split (tdSSlotWords w R) j.isLt
        dsimp only [sgSAddr] at ha2 ⊢; rw [hsz] at this; omega
      have hle_Pi : a < sgPiAddr addr w f R (d * t) := by dsimp only [sgPiAddr]; omega
      have hle_Rho : a < sgRhoAddr addr w f R (d * t) := by dsimp only [sgRhoAddr]; omega
      rw [packSuccinctGraphMem_eq_payload R mem ha_p]
      rw [packSeq_eq_outside _ _ _ _ hRMQ_out _ a (Or.inl hle_Rho)]
      rw [packSeq_eq_outside _ _ _ _ hRho_out _ a (Or.inl hle_Pi)]
      rw [packSeq_eq_outside _ _ _ _ hPi_out _ a (Or.inl hle_S)]
      rw [packSeq_preserves_slot d j.val j.isLt (sgPayloadAddr addr t d) (tdSSlotWords w R) _
          hS_out mem a ha1 (by dsimp only [sgSAddr] at ha2; rw [hsz]; exact ha2)]
      split_ifs <;> first | rfl | exact absurd j.isLt ‹_›
  · intro j p
    set idx := j.val * t + p.val
    have hidx_lt : idx < d * t := idx_lt_dt j p
    obtain ⟨hdiv, hmod⟩ := idx_div_mod j p
    refine ⟨?_, ?_⟩
    · dsimp only [packSuccinctGraphMem, sgPiPTAddr, sgSPTAddr]
      simp only [show addr + 7 + d + idx ≠ addr + 0 by omega,
        show addr + 7 + d + idx ≠ addr + 1 by omega, show addr + 7 + d + idx ≠ addr + 2 by omega,
        show addr + 7 + d + idx ≠ addr + 3 by omega, show addr + 7 + d + idx ≠ addr + 4 by omega,
        show addr + 7 + d + idx ≠ addr + 5 by omega, show addr + 7 + d + idx ≠ addr + 6 by omega,
        show ¬ (addr + 7 ≤ addr + 7 + d + idx ∧ addr + 7 + d + idx < addr + 7 + d) by omega,
        show addr + 7 + d ≤ addr + 7 + d + idx ∧ addr + 7 + d + idx < addr + 7 + d + d * t by omega,
        and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro hne0
      set memS := packSeq d (fun j' m ↦ if h : j' < d then
        packRankSelectMem (sgSAddr addr w R j') w (2 * t) (tdString R ⟨j', h⟩)
          (tdString_lt R ⟨j', h⟩) m else m) mem
      set memPi_i := packSeq idx (fun i' m ↦ if i' = 0 then m
        else if h : i' / t < d ∧ i' % t < t then
          packPermMem (sgPiAddr addr w f R i') w (tdLeftPerm R ⟨i' % t, h.2⟩ ⟨i' / t, h.1⟩) f m
        else m) memS
      refine permAt_of_eq_on (permAt_packPermMem (sgPiAddr addr w f R idx) w (tdLeftPerm R p j) f
        memPi_i) fun a ha1 ha2 ↦ ?_
      have ha_p : sgPayloadAddr addr t d ≤ a := by
        dsimp only [sgPiAddr, sgSAddr] at ha1; omega
      have hcond : idx / t < d ∧ idx % t < t :=
        ⟨by rw [hdiv]; exact j.isLt, by rw [hmod]; exact p.isLt⟩
      have hp' : (⟨idx % t, hcond.2⟩ : Fin t) = p := Fin.ext hmod
      have hj' : (⟨idx / t, hcond.1⟩ : Fin d) = j := Fin.ext hdiv
      have hsz : tdPiSlotWords w f R idx = permWords w (tdLeftPerm R p j) f := by
        dsimp only [tdPiSlotWords]
        split_ifs
        · exact absurd ‹_› hne0
        · rw [hp', hj']
      have hle_Pi : a < sgPiAddr addr w f R (d * t) := by
        have := range_sum_split (tdPiSlotWords w f R) hidx_lt
        dsimp only [sgPiAddr] at ha2 ⊢; rw [hsz] at this; omega
      have hle_Rho : a < sgRhoAddr addr w f R (d * t) := by dsimp only [sgRhoAddr]; omega
      rw [packSuccinctGraphMem_eq_payload R mem ha_p]
      rw [packSeq_eq_outside _ _ _ _ hRMQ_out _ a (Or.inl hle_Rho)]
      rw [packSeq_eq_outside _ _ _ _ hRho_out _ a (Or.inl hle_Pi)]
      rw [packSeq_preserves_slot (d * t) idx hidx_lt (sgSAddr addr w R d) (tdPiSlotWords w f R) _
          hPi_out memS a ha1 (by dsimp only [sgPiAddr] at ha2; rw [hsz]; exact ha2)]
      split_ifs
      · exact absurd ‹_› hne0
      · rw [hp', hj']
  · intro j p
    set idx := j.val * t + p.val
    have hidx_lt : idx < d * t := idx_lt_dt j p
    obtain ⟨hdiv, hmod⟩ := idx_div_mod j p
    refine ⟨?_, ?_⟩
    · dsimp only [packSuccinctGraphMem, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]
      simp only [show addr + 7 + d + d * t + idx ≠ addr + 0 by omega,
        show addr + 7 + d + d * t + idx ≠ addr + 1 by omega,
        show addr + 7 + d + d * t + idx ≠ addr + 2 by omega,
        show addr + 7 + d + d * t + idx ≠ addr + 3 by omega,
        show addr + 7 + d + d * t + idx ≠ addr + 4 by omega,
        show addr + 7 + d + d * t + idx ≠ addr + 5 by omega,
        show addr + 7 + d + d * t + idx ≠ addr + 6 by omega,
        show ¬ (addr + 7 ≤ addr + 7 + d + d * t + idx ∧
          addr + 7 + d + d * t + idx < addr + 7 + d) by omega,
        show ¬ (addr + 7 + d ≤ addr + 7 + d + d * t + idx ∧
          addr + 7 + d + d * t + idx < addr + 7 + d + d * t) by omega,
        show addr + 7 + d + d * t ≤ addr + 7 + d + d * t + idx ∧
          addr + 7 + d + d * t + idx < addr + 7 + d + d * t + d * t by omega,
        and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · set memS := packSeq d (fun j' m ↦ if h : j' < d then
        packRankSelectMem (sgSAddr addr w R j') w (2 * t) (tdString R ⟨j', h⟩)
          (tdString_lt R ⟨j', h⟩) m else m) mem
      set memPi := packSeq (d * t) (fun i' m ↦ if i' = 0 then m
        else if h : i' / t < d ∧ i' % t < t then
          packPermMem (sgPiAddr addr w f R i') w (tdLeftPerm R ⟨i' % t, h.2⟩ ⟨i' / t, h.1⟩) f m
        else m) memS
      set memRho_i := packSeq idx (fun i' m ↦ if h : i' / t < d ∧ i' % t < t then
        packPermMem (sgRhoAddr addr w f R i') w (tdRightPerm R ⟨i' % t, h.2⟩ ⟨i' / t, h.1⟩) f m
        else m) memPi
      refine permAt_of_eq_on (permAt_packPermMem (sgRhoAddr addr w f R idx) w (tdRightPerm R p j) f
        memRho_i) fun a ha1 ha2 ↦ ?_
      have ha_p : sgPayloadAddr addr t d ≤ a := by
        dsimp only [sgRhoAddr, sgPiAddr, sgSAddr] at ha1; omega
      have hcond : idx / t < d ∧ idx % t < t :=
        ⟨by rw [hdiv]; exact j.isLt, by rw [hmod]; exact p.isLt⟩
      have hp' : (⟨idx % t, hcond.2⟩ : Fin t) = p := Fin.ext hmod
      have hj' : (⟨idx / t, hcond.1⟩ : Fin d) = j := Fin.ext hdiv
      have hsz : tdRhoSlotWords w f R idx = permWords w (tdRightPerm R p j) f := by
        dsimp only [tdRhoSlotWords]
        split_ifs
        rw [hp', hj']
      have hle_Rho : a < sgRhoAddr addr w f R (d * t) := by
        have := range_sum_split (tdRhoSlotWords w f R) hidx_lt
        dsimp only [sgRhoAddr] at ha2 ⊢; rw [hsz] at this; omega
      rw [packSuccinctGraphMem_eq_payload R mem ha_p]
      rw [packSeq_eq_outside _ _ _ _ hRMQ_out _ a (Or.inl hle_Rho)]
      rw [packSeq_preserves_slot (d * t) idx hidx_lt (sgPiAddr addr w f R (d * t))
          (tdRhoSlotWords w f R) _ hRho_out memPi a ha1
          (by dsimp only [sgRhoAddr] at ha2; rw [hsz]; exact ha2)]
      split_ifs
      rw [hp', hj']
  · intro hd q
    subst hd
    refine ⟨?_, ?_⟩
    · dsimp only [packSuccinctGraphMem, sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr,
        sgSPTAddr]
      have hq := q.isLt
      simp only [↓reduceIte,
        show addr + 7 + 1 + 1 * t + 1 * t + q.val ≠ addr + 0 by omega,
        show addr + 7 + 1 + 1 * t + 1 * t + q.val ≠ addr + 1 by omega,
        show addr + 7 + 1 + 1 * t + 1 * t + q.val ≠ addr + 2 by omega,
        show addr + 7 + 1 + 1 * t + 1 * t + q.val ≠ addr + 3 by omega,
        show addr + 7 + 1 + 1 * t + 1 * t + q.val ≠ addr + 4 by omega,
        show addr + 7 + 1 + 1 * t + 1 * t + q.val ≠ addr + 5 by omega,
        show addr + 7 + 1 + 1 * t + 1 * t + q.val ≠ addr + 6 by omega,
        show ¬ (addr + 7 ≤ addr + 7 + 1 + 1 * t + 1 * t + q.val ∧
          addr + 7 + 1 + 1 * t + 1 * t + q.val < addr + 7 + 1) by omega,
        show ¬ (addr + 7 + 1 ≤ addr + 7 + 1 + 1 * t + 1 * t + q.val ∧
          addr + 7 + 1 + 1 * t + 1 * t + q.val < addr + 7 + 1 + 1 * t) by omega,
        show ¬ (addr + 7 + 1 + 1 * t ≤ addr + 7 + 1 + 1 * t + 1 * t + q.val ∧
          addr + 7 + 1 + 1 * t + 1 * t + q.val < addr + 7 + 1 + 1 * t + 1 * t) by omega,
        show addr + 7 + 1 + 1 * t + 1 * t ≤ addr + 7 + 1 + 1 * t + 1 * t + q.val ∧
          addr + 7 + 1 + 1 * t + 1 * t + q.val < addr + 7 + 1 + 1 * t + 1 * t + t by omega,
        and_self, Nat.add_sub_cancel_left]
    · set memS := packSeq 1 (fun j' m ↦ if h : j' < 1 then
        packRankSelectMem (sgSAddr addr w R j') w (2 * t) (tdString R ⟨j', h⟩)
          (tdString_lt R ⟨j', h⟩) m else m) mem
      set memPi := packSeq (1 * t) (fun i' m ↦ if i' = 0 then m
        else if h : i' / t < 1 ∧ i' % t < t then
          packPermMem (sgPiAddr addr w f R i') w (tdLeftPerm R ⟨i' % t, h.2⟩ ⟨i' / t, h.1⟩) f m
        else m) memS
      set memRho := packSeq (1 * t) (fun i' m ↦ if h : i' / t < 1 ∧ i' % t < t then
        packPermMem (sgRhoAddr addr w f R i') w (tdRightPerm R ⟨i' % t, h.2⟩ ⟨i' / t, h.1⟩) f m
        else m) memPi
      set memRMQ_q := packSeq q.val (fun q' m ↦ if hd' : (1 : ℕ) = 1 then
        if hq' : q' < t then packRMQMem (sgRMQAddr addr w f R q') w (tdRMQArr (hd' ▸ R) ⟨q', hq'⟩) m
        else m else m) memRho
      refine rmqAt_of_eq_on (packRMQMem_spec (addr := sgRMQAddr addr w f R q.val) (w := w)
        (tdRMQArr R q) memRMQ_q) fun a ha1 ha2 ↦ ?_
      have ha_p : sgPayloadAddr addr t 1 ≤ a := by
        dsimp only [sgRMQAddr, sgRhoAddr, sgPiAddr, sgSAddr] at ha1; omega
      have hsz : tdRMQSlotWords w R q.val = rmqWords w (tdRMQArr R q) := by
        dsimp only [tdRMQSlotWords]
        split_ifs
        · rfl
        · exact absurd q.isLt ‹_›
        · exact absurd rfl ‹_›
      rw [packSuccinctGraphMem_eq_payload R mem ha_p]
      rw [packSeq_preserves_slot (if (1 : ℕ) = 1 then t else 0) q.val (by simp [q.isLt])
          (sgRhoAddr addr w f R (1 * t)) (tdRMQSlotWords w R) _ hRMQ_out memRho a ha1
          (by dsimp only [sgRMQAddr] at ha2; rw [hsz]; exact ha2)]
      split_ifs
      · rfl
      · exact absurd q.isLt ‹_›
      · exact absurd rfl ‹_›

/-- Locality for `SuccinctGraphAt`: depends only on words in
`[addr, addr + succinctGraphWords w f R)`. -/
theorem succinctGraphAt_of_eq_on {n t d addr w f : ℕ} {R : IntTDRep n t d} {mem₁ mem₂ : ℕ → ℕ}
    (h : SuccinctGraphAt addr w f R mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + succinctGraphWords w f R → mem₂ a = mem₁ a) :
    SuccinctGraphAt addr w f R mem₂ := by
  have htot : addr + succinctGraphWords w f R = sgRMQAddr addr w f R (if d = 1 then t else 0) :=
    (sgRMQAddr_eq_add addr w f R _).symm
  rw [htot] at heq
  have hle_S : sgPayloadAddr addr t d ≤ sgSAddr addr w R d := by dsimp only [sgSAddr]; omega
  have hle_Pi : sgSAddr addr w R d ≤ sgPiAddr addr w f R (d * t) := by dsimp only [sgPiAddr]; omega
  have hle_Rho : sgPiAddr addr w f R (d * t) ≤ sgRhoAddr addr w f R (d * t) := by
    dsimp only [sgRhoAddr]; omega
  have hle_RMQ : sgRhoAddr addr w f R (d * t) ≤ sgRMQAddr addr w f R (if d = 1 then t else 0) := by
    dsimp only [sgRMQAddr]; omega
  have hge_p : addr + 7 ≤ sgPayloadAddr addr t d := by
    dsimp only [sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; omega
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, hS, hPi, hRho, hRMQ⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact m0
  · rw [heq _ (by omega) (by omega)]; exact m1
  · rw [heq _ (by omega) (by omega)]; exact m2
  · rw [heq _ (by omega) (by omega)]; exact m3
  · rw [heq _ (by omega) (by omega)]; exact m4
  · rw [heq _ (by omega) (by omega)]; exact m5
  · rw [heq _ (by omega) (by omega)]; exact m6
  · intro j
    obtain ⟨hp, hr⟩ := hS j
    have hlt_pt : sgSPTAddr addr + j.val < sgPayloadAddr addr t d := by
      have := j.isLt
      dsimp only [sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; omega
    have hge_pt : addr ≤ sgSPTAddr addr + j.val := by dsimp only [sgSPTAddr]; omega
    have hsz : tdSSlotWords w R j.val = rsWords w (2 * t) (tdString R j) (tdString_lt R j) := by
      dsimp only [tdSSlotWords]; split_ifs <;> first | rfl | exact absurd j.isLt ‹_›
    have hbd := range_sum_split (tdSSlotWords w R) j.isLt
    rw [hsz] at hbd
    refine ⟨by rw [heq _ hge_pt (by omega)]; exact hp,
      rankSelectAt_of_eq_on hr fun a ha1 ha2 ↦ heq a (by dsimp only [sgSAddr] at ha1; omega)
        (by dsimp only [sgSAddr] at ha2 hle_Pi ⊢; omega)⟩
  · intro j p
    set idx := j.val * t + p.val
    obtain ⟨hp, hr⟩ := hPi j p
    have hidx_lt : idx < d * t := idx_lt_dt j p
    obtain ⟨hdiv, hmod⟩ := idx_div_mod j p
    have hlt_pt : sgPiPTAddr addr d + idx < sgPayloadAddr addr t d := by
      dsimp only [sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; omega
    have hge_pt : addr ≤ sgPiPTAddr addr d + idx := by dsimp only [sgPiPTAddr, sgSPTAddr]; omega
    refine ⟨by rw [heq _ hge_pt (by omega)]; exact hp, fun hne0 ↦ ?_⟩
    have hcond : idx / t < d ∧ idx % t < t :=
      ⟨by rw [hdiv]; exact j.isLt, by rw [hmod]; exact p.isLt⟩
    have hp' : (⟨idx % t, hcond.2⟩ : Fin t) = p := Fin.ext hmod
    have hj' : (⟨idx / t, hcond.1⟩ : Fin d) = j := Fin.ext hdiv
    have hsz : tdPiSlotWords w f R idx = permWords w (tdLeftPerm R p j) f := by
      dsimp only [tdPiSlotWords]; split_ifs
      · exact absurd ‹_› hne0
      · rw [hp', hj']
    have hbd := range_sum_split (tdPiSlotWords w f R) hidx_lt
    rw [hsz] at hbd
    exact permAt_of_eq_on (hr hne0) fun a ha1 ha2 ↦
      heq a (by dsimp only [sgPiAddr, sgSAddr] at ha1; omega)
        (by dsimp only [sgPiAddr] at ha2 hle_Rho ⊢; omega)
  · intro j p
    set idx := j.val * t + p.val
    obtain ⟨hp, hr⟩ := hRho j p
    have hidx_lt : idx < d * t := idx_lt_dt j p
    obtain ⟨hdiv, hmod⟩ := idx_div_mod j p
    have hlt_pt : sgRhoPTAddr addr t d + idx < sgPayloadAddr addr t d := by
      dsimp only [sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; omega
    have hge_pt : addr ≤ sgRhoPTAddr addr t d + idx := by
      dsimp only [sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; omega
    have hcond : idx / t < d ∧ idx % t < t :=
      ⟨by rw [hdiv]; exact j.isLt, by rw [hmod]; exact p.isLt⟩
    have hp' : (⟨idx % t, hcond.2⟩ : Fin t) = p := Fin.ext hmod
    have hj' : (⟨idx / t, hcond.1⟩ : Fin d) = j := Fin.ext hdiv
    have hsz : tdRhoSlotWords w f R idx = permWords w (tdRightPerm R p j) f := by
      dsimp only [tdRhoSlotWords]; split_ifs; rw [hp', hj']
    have hbd := range_sum_split (tdRhoSlotWords w f R) hidx_lt
    rw [hsz] at hbd
    refine ⟨by rw [heq _ hge_pt (by omega)]; exact hp,
      permAt_of_eq_on hr fun a ha1 ha2 ↦
        heq a (by dsimp only [sgRhoAddr, sgPiAddr, sgSAddr] at ha1; omega)
          (by dsimp only [sgRhoAddr] at ha2 hle_RMQ ⊢; omega)⟩
  · intro hd q
    subst hd
    obtain ⟨hp, hr⟩ := hRMQ rfl q
    have hlt_pt : sgRMQPTAddr addr t 1 + q.val < sgPayloadAddr addr t 1 := by
      have := q.isLt
      dsimp only [sgPayloadAddr, sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; simp [this]
    have hge_pt : addr ≤ sgRMQPTAddr addr t 1 + q.val := by
      dsimp only [sgRMQPTAddr, sgRhoPTAddr, sgPiPTAddr, sgSPTAddr]; omega
    have hsz : tdRMQSlotWords w R q.val = rmqWords w (tdRMQArr R q) := by
      dsimp only [tdRMQSlotWords]; split_ifs
      · rfl
      · exact absurd q.isLt ‹_›
      · exact absurd rfl ‹_›
    have hbd := range_sum_split (tdRMQSlotWords w R)
      (by simp [q.isLt] : q.val < if (1 : ℕ) = 1 then t else 0)
    rw [hsz] at hbd
    refine ⟨by rw [heq _ hge_pt (by omega)]; exact hp,
      rmqAt_of_eq_on hr fun a ha1 ha2 ↦
        heq a (by dsimp only [sgRMQAddr, sgRhoAddr, sgPiAddr, sgSAddr] at ha1; omega)
          (by dsimp only [sgRMQAddr] at ha2 ⊢; omega)⟩

/-! ### Semantic Characterization Equations for `SuccinctGraphAt` Layout Addresses -/

theorem tdPiSlotWords_eq {n t d : ℕ} (w f : ℕ) (R : IntTDRep n t d) (idx : ℕ) :
    tdPiSlotWords w f R idx =
      if idx = 0 then 0
      else if h : idx / t < d ∧ idx % t < t then
        permWords w (tdLeftPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f
      else 0 := rfl

theorem tdRhoSlotWords_eq {n t d : ℕ} (w f : ℕ) (R : IntTDRep n t d) (idx : ℕ) :
    tdRhoSlotWords w f R idx =
      if h : idx / t < d ∧ idx % t < t then
        permWords w (tdRightPerm R ⟨idx % t, h.2⟩ ⟨idx / t, h.1⟩) f
      else 0 := rfl

theorem tdSSlotWords_eq {n t d : ℕ} (w : ℕ) (R : IntTDRep n t d) (j : ℕ) :
    tdSSlotWords w R j =
      if h : j < d then rsWords w (2 * t) (tdString R ⟨j, h⟩) (tdString_lt R ⟨j, h⟩) else 0 := rfl

theorem tdRMQSlotWords_eq {n t d : ℕ} (w : ℕ) (R : IntTDRep n t d) (q : ℕ) :
    tdRMQSlotWords w R q =
      if hd : d = 1 then
        if hq : q < t then rmqWords w (tdRMQArr (hd ▸ R) ⟨q, hq⟩) else 0
      else 0 := rfl

theorem sgSPTAddr_eq (addr : ℕ) : sgSPTAddr addr = addr + 7 := rfl

theorem sgPiPTAddr_eq (addr d : ℕ) : sgPiPTAddr addr d = sgSPTAddr addr + d := rfl

theorem sgRhoPTAddr_eq (addr t d : ℕ) : sgRhoPTAddr addr t d = sgPiPTAddr addr d + d * t := rfl

theorem sgRMQPTAddr_eq (addr t d : ℕ) : sgRMQPTAddr addr t d = sgRhoPTAddr addr t d + d * t := rfl

theorem sgPayloadAddr_eq (addr t d : ℕ) :
    sgPayloadAddr addr t d = sgRMQPTAddr addr t d + if d = 1 then t else 0 := rfl

theorem sgSAddr_eq {n t d : ℕ} (addr w : ℕ) (R : IntTDRep n t d) (j : ℕ) :
    sgSAddr addr w R j = sgPayloadAddr addr t d + ((List.range j).map (tdSSlotWords w R)).sum := rfl

theorem sgPiAddr_eq {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d) (idx : ℕ) :
    sgPiAddr addr w f R idx =
      sgSAddr addr w R d + ((List.range idx).map (tdPiSlotWords w f R)).sum := rfl

theorem sgRhoAddr_eq {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d) (idx : ℕ) :
    sgRhoAddr addr w f R idx =
      sgPiAddr addr w f R (d * t) + ((List.range idx).map (tdRhoSlotWords w f R)).sum := rfl

theorem sgRMQAddr_eq {n t d : ℕ} (addr w f : ℕ) (R : IntTDRep n t d) (q : ℕ) :
    sgRMQAddr addr w f R q =
      sgRhoAddr addr w f R (d * t) + ((List.range q).map (tdRMQSlotWords w R)).sum := rfl

theorem succinctGraphWords_eq {n t d : ℕ} (w f : ℕ) (R : IntTDRep n t d) :
    succinctGraphWords w f R = sgRMQAddr 0 w f R (if d = 1 then t else 0) := rfl

end Papers.arxiv_2311_02427
