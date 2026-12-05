module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Santos, "Bounds on Binary
   Niederreiter-Rosenbloom-Tsfasman LCD codes", arXiv:2302.02037 (v1),
   https://arxiv.org/abs/2302.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02037.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plotkin Bound and Two-Column Binary NRT-LCD Bounds

This module formalizes Section 4.1 of Welington Santos,
*Bounds on Binary Niederreiter-Rosenbloom-Tsfasman LCD codes* (`arXiv:2302.02037v1`), establishing
the Rosenbloom–Tsfasman Plotkin bound for linear NRT codes, the Plotkin upper bound on
`maxNRTLCDDist n 2 k` (`LCD[n × 2, k]`), non-existence of two-column NRT-MDS NRT-LCD codes for
large `n`, exact values `LCD[2 × 2, 2] = 2` and `LCD[3 × 2, 2] = 5`, classification of
two-dimensional NRT-MDS binary NRT-LCD codes (`n = 1` or `n = 3`), and the general bounds
`n ≤ LCD[n × 2, 2] ≤ 2n - 1` for `n ≠ 3`.

## Main declarations

* `nrtPlotkinDeltaCrit`, `nrt_plotkin_bound`: Theorem 8 (`\label{Plotkin}`, Rosenbloom–Tsfasman
  1997 Plotkin bound for NRT metric codes).
* `maxNRTLCDDist_two_col_le_plotkin`, `maxNRTLCDDist_two_col_lt_singleton`,
  `not_exists_nrtMDS_nrtLCD_two_col`, `lemma3_counterexample_k4_n4`: Lemma 3, Corollary 4, and
  Corollary 5 (with the corrected `2^(k - 2)` factor and a counterexample for `(k, n) = (4, 4)`).
* `maxNRTLCDDist_two_two_two`, `maxNRTLCDDist_three_two_two`: Theorem 9 (`LCD[2 × 2, 2] = 2`
  and `LCD[3 × 2, 2] = 5`).
* `exists_nrtMDS_nrtLCD_two_col_dim_two_iff`, `erratum2_counterexample_n1`,
  `n_le_maxNRTLCDDist_two_col_dim_two`: Corollary 6 (`\label{ndif3}`, including the `n = 1`
  boundary case) and Theorem 10 (`n ≤ LCD[n × 2, 2] ≤ 2n - 1` for `1 ≤ n`, `n ≠ 3`).

## Source correspondence

* `main.tex`:
  * Theorem 8: `nrtPlotkinDeltaCrit`, `nrt_plotkin_bound`.
  * Lemma 3, Corollary 4, Corollary 5: `maxNRTLCDDist_two_col_le_plotkin`,
    `maxNRTLCDDist_two_col_lt_singleton`, `not_exists_nrtMDS_nrtLCD_two_col`,
    `lemma3_counterexample_k4_n4`.
  * Theorem 9: `maxNRTLCDDist_two_two_two`, `maxNRTLCDDist_three_two_two`.
  * Corollary 6: `exists_nrtMDS_nrtLCD_two_col_dim_two_iff`,
    `erratum2_counterexample_n1`.
  * Theorem 10: `n_le_maxNRTLCDDist_two_col_dim_two`.

## Formalization Notes

* Erratum 2a (Lemma 3): solving `2^k ≤ d_N / (d_N - 5n/4)` omits `2^(k - 2)`, printing
  `5n / (2^k - 1)` instead of `5 * 2^(k - 2) * n / (2^k - 1)`; `lemma3_counterexample_k4_n4`
  constructs a binary `[4 × 2, 4]` NRT-LCD code with `d_N ≥ 2 > 4/3 = 5 * 4 / (2^4 - 1)`.
* Erratum 2b (Corollary 6): omits `n = 1`, where
  `⊤ ≤ Matrix (Fin 1) (Fin 2) (ZMod 2)` is a binary `[1 × 2, 2, 1]` NRT-MDS NRT-LCD code
  (`erratum2_counterexample_n1`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2302_02037

/-! ### 1. Rosenbloom–Tsfasman Plotkin bound (Theorem 8) -/

section PlotkinBound

/-- Critical normalized distance `δ_crit = 1 - (1 / (s * q^s)) * ((q^s - 1) / (q - 1))` of
Theorem 8. -/
def nrtPlotkinDeltaCrit (q s : ℕ) : ℚ :=
  1 - (1 / ((s : ℚ) * (q : ℚ) ^ s)) * (((q : ℚ) ^ s - 1) / ((q : ℚ) - 1))

private lemma geom_inv_sum {q : ℚ} (hq0 : q ≠ 0) (s : ℕ) :
    (q - 1) * (∑ m ∈ Finset.range s, (q ^ (m + 1))⁻¹) = 1 - (q ^ s)⁻¹ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hqs : q ^ s ≠ 0 := pow_ne_zero s hq0
    rw [pow_succ, mul_inv]
    field_simp
    ring

private lemma rowNrtWeight_eq_sum_lt {F : Type*} [Zero F] {s : ℕ} (w : Fin s → F) :
    rowNrtWeight w = ∑ j : Fin s, if j.val < rowNrtWeight w then 1 else 0 := by
  have hle : rowNrtWeight w ≤ s := rowNrtWeight_le w
  have heq : (Finset.univ.filter fun j : Fin s ↦ j.val < rowNrtWeight w) =
      Finset.univ.image (fun m : Fin (rowNrtWeight w) ↦ (⟨m.val, by omega⟩ : Fin s)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨m, rfl⟩
      exact m.isLt
  simp only [Finset.sum_boole, Nat.cast_id]
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
    Finset.card_univ, Fintype.card_fin]

private lemma sum_rowNrtWeight_subspace_le {F : Type*} [Field F] [Fintype F] {s : ℕ}
    (W : Submodule F (Fin s → F)) [Fintype W] :
    (∑ w : W, (rowNrtWeight w.1 : ℚ)) ≤
      (Fintype.card W : ℚ) *
        ((s : ℚ) - ∑ m ∈ Finset.range s, ((Fintype.card F : ℚ) ^ (m + 1))⁻¹) := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card.nat_succ_le
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hstep : ∀ j : Fin s,
      (∑ w : W, (if j.val < rowNrtWeight w.1 then (1 : ℚ) else 0)) ≤
        (Fintype.card W : ℚ) * (1 - ((q : ℚ) ^ (s - j.val))⁻¹) := by
    intro j
    let Wj : Submodule F W :=
      { carrier := { w : W | rowNrtWeight w.1 ≤ j.val }
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ le_trans (rowNrtWeight_add_le _ _) (max_le ha hb)
        smul_mem' := fun c _ ha ↦ by
          by_cases hc : c = 0
          · simp [hc]
          · simpa [rowNrtWeight_smul hc] using ha }
    let tail : W →ₗ[F] ({ c : Fin s // j.val ≤ c.val } → F) :=
      { toFun := fun w c ↦ w.1 c.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker : LinearMap.ker tail = Wj := by
      ext w
      simp only [LinearMap.mem_ker, tail, LinearMap.coe_mk, AddHom.coe_mk, Wj,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      rw [rowNrtWeight_le_iff]
      constructor
      · intro h c hc
        exact congrFun h ⟨c, hc⟩
      · intro h
        ext ⟨c, hc⟩
        exact h c hc
    have hrk := LinearMap.finrank_range_add_finrank_ker tail
    rw [hker] at hrk
    have hrange_le : Module.finrank F (LinearMap.range tail) ≤ s - j.val := by
      have h1 := Submodule.finrank_le (LinearMap.range tail)
      rw [Module.finrank_fintype_fun_eq_card] at h1
      have hcard_tail : Fintype.card { c : Fin s // j.val ≤ c.val } = s - j.val := by
        have hbi : (Finset.univ.filter fun c : Fin s ↦ j.val ≤ c.val) =
            Finset.univ.image
              (fun m : Fin (s - j.val) ↦ (⟨j.val + m.val, by omega⟩ : Fin s)) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hc ↦ ⟨⟨c.val - j.val, by omega⟩, Fin.ext (by simp; omega)⟩,
            by rintro ⟨m, rfl⟩; simp⟩
        rw [Fintype.card_subtype, hbi,
          Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
            have := congrArg Fin.val h; dsimp only at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hdim_le : Module.finrank F W ≤ Module.finrank F Wj + (s - j.val) := by omega
    have hcardW : Fintype.card W = q ^ Module.finrank F W :=
      Module.card_eq_pow_finrank (K := F) (V := W)
    have hcardWj : Fintype.card Wj = q ^ Module.finrank F Wj :=
      Module.card_eq_pow_finrank (K := F) (V := Wj)
    have hcard_le : (Fintype.card W : ℚ) ≤ (Fintype.card Wj : ℚ) * (q : ℚ) ^ (s - j.val) := by
      have hnat : Fintype.card W ≤ Fintype.card Wj * q ^ (s - j.val) := by
        rw [hcardW, hcardWj, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) hdim_le
      exact_mod_cast hnat
    have hsum_gt : (∑ w : W, (if j.val < rowNrtWeight w.1 then (1 : ℚ) else 0)) =
        (Fintype.card W : ℚ) - (Fintype.card Wj : ℚ) := by
      have hpart : (Finset.univ.filter fun w : W ↦ j.val < rowNrtWeight w.1).card +
          (Finset.univ.filter fun w : W ↦ ¬(j.val < rowNrtWeight w.1)).card = Fintype.card W :=
        Finset.card_filter_add_card_filter_not _
      have hWj_card : (Finset.univ.filter fun w : W ↦ ¬(j.val < rowNrtWeight w.1)).card =
          Fintype.card Wj := by
        rw [Fintype.card_subtype]
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Wj, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
        omega
      simp only [Finset.sum_boole]
      have hcast : ((Finset.univ.filter fun w : W ↦ j.val < rowNrtWeight w.1).card : ℚ) +
          (Fintype.card Wj : ℚ) = (Fintype.card W : ℚ) := by
        exact_mod_cast (hWj_card ▸ hpart)
      linarith
    rw [hsum_gt]
    have hpow_pos : (0 : ℚ) < (q : ℚ) ^ (s - j.val) := pow_pos hq_pos _
    have hdiv : (Fintype.card W : ℚ) * ((q : ℚ) ^ (s - j.val))⁻¹ ≤ (Fintype.card Wj : ℚ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpow_pos]
      exact hcard_le
    linarith
  calc (∑ w : W, (rowNrtWeight w.1 : ℚ))
      = ∑ w : W, ∑ j : Fin s, (if j.val < rowNrtWeight w.1 then (1 : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have h1 := rowNrtWeight_eq_sum_lt w.1
          exact_mod_cast h1
    _ = ∑ j : Fin s, ∑ w : W, (if j.val < rowNrtWeight w.1 then (1 : ℚ) else 0) :=
          Finset.sum_comm
    _ ≤ ∑ j : Fin s, (Fintype.card W : ℚ) * (1 - ((q : ℚ) ^ (s - j.val))⁻¹) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (Fintype.card W : ℚ) * ∑ j : Fin s, (1 - ((q : ℚ) ^ (s - j.val))⁻¹) := by
          rw [← Finset.mul_sum]
    _ = (Fintype.card W : ℚ) * ((s : ℚ) - ∑ m ∈ Finset.range s, ((q : ℚ) ^ (m + 1))⁻¹) := by
          congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          congr 1
          refine Finset.sum_nbij (fun j : Fin s ↦ s - j.val - 1)
            (fun j _ ↦ Finset.mem_range.mpr (by omega))
            (fun a _ha b _hb h ↦ Fin.ext (by
              have ha := a.isLt; have hb := b.isLt; dsimp only at h; omega))
            (fun m hm ↦ by
              rw [Finset.mem_coe, Finset.mem_range] at hm
              refine ⟨⟨s - 1 - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
              dsimp only; omega)
            (fun j _ ↦ by congr 2; omega)

/-- **Theorem 8** (`\label{Plotkin}`, Rosenbloom–Tsfasman 1997 Plotkin bound): if
`C ≤ Matrix (Fin n) (Fin s) F` is a nonzero `[n × s, k, d_N]` NRT metric code over a finite field
`F` of cardinality `q` with `d_N > n * s * δ_crit`, then `q^k ≤ d_N / (d_N - n * s * δ_crit)`. -/
theorem nrt_plotkin_bound {F : Type*} [Field F] [Fintype F] {n s : ℕ}
    {C : Submodule F (Matrix (Fin n) (Fin s) F)} (hC : C ≠ ⊥)
    (hcrit : (n : ℚ) * (s : ℚ) * nrtPlotkinDeltaCrit (Fintype.card F) s < (nrtMinDist C : ℚ)) :
    ((Fintype.card F : ℚ) ^ Module.finrank F C) ≤
      (nrtMinDist C : ℚ) /
        ((nrtMinDist C : ℚ) - (n : ℚ) * (s : ℚ) * nrtPlotkinDeltaCrit (Fintype.card F) s) := by
  classical
  set q : ℕ := Fintype.card F
  set k : ℕ := Module.finrank F C
  set d : ℕ := nrtMinDist C
  have hq2 : 2 ≤ q := Fintype.one_lt_card.nat_succ_le
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne1 : (q : ℚ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
  have hcardC : Fintype.card C = q ^ k := Module.card_eq_pow_finrank (K := F) (V := C)
  have hqk_pos : (0 : ℚ) < (q : ℚ) ^ k := pow_pos hq_pos k
  have hn0 : 0 < n := by
    by_contra hn
    have hn_eq : n = 0 := by omega
    subst hn_eq
    exact hC (Subsingleton.elim C ⊥)
  have hs0 : 0 < s := by
    by_contra hs
    have hs_eq : s = 0 := by omega
    subst hs_eq
    exact hC (Subsingleton.elim C ⊥)
  have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs0
  have hqs_pos : (0 : ℚ) < (q : ℚ) ^ s := pow_pos hq_pos s
  have hlow : (q : ℚ) ^ k * ((q : ℚ) ^ k - 1) * (d : ℚ) ≤
      ∑ u : C, ∑ v : C, (nrtDist u.1 v.1 : ℚ) := by
    have hrow_low : ∀ u : C, ((q : ℚ) ^ k - 1) * (d : ℚ) ≤ ∑ v : C, (nrtDist u.1 v.1 : ℚ) := by
      intro u
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : C ↦ v = u)]
      have hsing : (Finset.univ.filter fun v : C ↦ v = u) = {u} := by ext v; simp
      rw [hsing, Finset.sum_singleton, nrtDist_self, Nat.cast_zero, zero_add]
      have hge : ∀ v ∈ Finset.univ.filter (fun v : C ↦ ¬v = u),
          (d : ℚ) ≤ (nrtDist u.1 v.1 : ℚ) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hne : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hv (Subtype.ext h.symm))
        have hnat : d ≤ nrtDist u.1 v.1 := nrtMinDist_le_of_mem_ne_zero (C.sub_mem u.2 v.2) hne
        exact_mod_cast hnat
      have hcard_rest : ((Finset.univ.filter fun v : C ↦ ¬v = u).card : ℚ) = (q : ℚ) ^ k - 1 := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v : C ↦ v = u)
        rw [hsing, Finset.card_singleton, Finset.card_univ, hcardC] at h1
        have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
        have hcast :
            (1 : ℚ) + ((Finset.univ.filter fun v : C ↦ ¬v = u).card : ℚ) = (q : ℚ) ^ k := by
          exact_mod_cast h1
        linarith
      calc ((q : ℚ) ^ k - 1) * (d : ℚ)
          = ∑ _v ∈ Finset.univ.filter (fun v : C ↦ ¬v = u), (d : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_rest]
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v : C ↦ ¬v = u), (nrtDist u.1 v.1 : ℚ) :=
              Finset.sum_le_sum hge
    calc (q : ℚ) ^ k * ((q : ℚ) ^ k - 1) * (d : ℚ)
        = ∑ _u : C, ((q : ℚ) ^ k - 1) * (d : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, hcardC, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
      _ ≤ ∑ u : C, ∑ v : C, (nrtDist u.1 v.1 : ℚ) := Finset.sum_le_sum fun u _ ↦ hrow_low u
  have hdelta_eq : (s : ℚ) * nrtPlotkinDeltaCrit q s =
      (s : ℚ) - ∑ m ∈ Finset.range s, ((q : ℚ) ^ (m + 1))⁻¹ := by
    unfold nrtPlotkinDeltaCrit
    have hgeom := geom_inv_sum hq_pos.ne' s
    have hsub1 : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr hq_ne1
    have hgeom' : ∑ m ∈ Finset.range s, ((q : ℚ) ^ (m + 1))⁻¹ =
        (1 - ((q : ℚ) ^ s)⁻¹) / ((q : ℚ) - 1) := by
      rw [eq_div_iff hsub1, mul_comm]
      exact hgeom
    rw [hgeom']
    field_simp
  have hup : (∑ u : C, ∑ v : C, (nrtDist u.1 v.1 : ℚ)) ≤
      (q : ℚ) ^ k * (q : ℚ) ^ k * (n : ℚ) * (s : ℚ) * nrtPlotkinDeltaCrit q s := by
    have hsplit : (∑ u : C, ∑ v : C, (nrtDist u.1 v.1 : ℚ)) =
        ∑ i : Fin n, ∑ u : C, ∑ v : C, (rowNrtWeight (u.1 i - v.1 i) : ℚ) := by
      simp_rw [nrtDist_def, nrtWeight_def, Nat.cast_sum]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      rfl
    rw [hsplit]
    have hrow_up : ∀ i : Fin n,
        (∑ u : C, ∑ v : C, (rowNrtWeight (u.1 i - v.1 i) : ℚ)) ≤
          (q : ℚ) ^ k * (q : ℚ) ^ k * (s : ℚ) * nrtPlotkinDeltaCrit q s := by
      intro i
      have hshift : ∀ u : C,
          (∑ v : C, (rowNrtWeight (u.1 i - v.1 i) : ℚ)) =
            ∑ z : C, (rowNrtWeight (z.1 i) : ℚ) := by
        intro u
        refine Finset.sum_bij (fun v _ ↦ u - v) (fun _ _ ↦ Finset.mem_univ _)
          (fun v₁ _ v₂ _ h ↦ sub_right_injective h)
          (fun z _ ↦ ⟨u - z, Finset.mem_univ _, sub_sub_cancel u z⟩)
          (fun _ _ ↦ rfl)
      simp_rw [hshift, Finset.sum_const, Finset.card_univ, hcardC, nsmul_eq_mul, Nat.cast_pow]
      obtain ⟨π, hπ_apply⟩ : ∃ π : C →ₗ[F] (Fin s → F), ∀ u, π u = u.1 i :=
        ⟨{ toFun := fun u ↦ u.1 i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
          fun _ ↦ rfl⟩
      obtain ⟨W, hW_eq⟩ : ∃ W : Submodule F (Fin s → F), W = LinearMap.range π :=
        ⟨LinearMap.range π, rfl⟩
      have hfib : (∑ z : C, (rowNrtWeight (z.1 i) : ℚ)) =
          (Fintype.card (LinearMap.ker π) : ℚ) * ∑ w : W, (rowNrtWeight w.1 : ℚ) := by
        have hpart : (Finset.univ : Finset C) =
            (Finset.univ : Finset W).biUnion fun w ↦
              Finset.univ.filter fun z : C ↦ π z = w.1 := by
          ext z
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          have hmem : π z ∈ W := hW_eq ▸ LinearMap.mem_range_self π z
          exact ⟨⟨π z, hmem⟩, rfl⟩
        rw [hpart, Finset.sum_biUnion]
        · have hterm : ∀ w : W,
              (∑ z ∈ Finset.univ.filter (fun z : C ↦ π z = w.1), (rowNrtWeight (z.1 i) : ℚ)) =
                (Fintype.card (LinearMap.ker π) : ℚ) * (rowNrtWeight w.1 : ℚ) := by
            intro w
            have hw_range : w.1 ∈ LinearMap.range π := hW_eq ▸ w.2
            obtain ⟨z₀, hz₀⟩ := hw_range
            have hconst : ∀ z ∈ Finset.univ.filter (fun z : C ↦ π z = w.1),
                (rowNrtWeight (z.1 i) : ℚ) = (rowNrtWeight w.1 : ℚ) := by
              intro z hz
              have hpi : π z = w.1 := (Finset.mem_filter.mp hz).2
              rw [← hπ_apply z, hpi]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hcard_f : (Finset.univ.filter fun z : C ↦ π z = w.1).card =
                Fintype.card (LinearMap.ker π) := by
              rw [Fintype.card_subtype]
              refine Finset.card_bij (fun z _ ↦ z - z₀) ?_ ?_ ?_
              · intro z hz
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker,
                  map_sub] at hz ⊢
                rw [hz, hz₀, sub_self]
              · intro z₁ _ z₂ _ h
                exact sub_left_injective h
              · intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker] at hy ⊢
                refine ⟨y + z₀, ?_, add_sub_cancel_right y z₀⟩
                rw [map_add, hy, zero_add, hz₀]
            exact_mod_cast hcard_f
          simp_rw [hterm, ← Finset.mul_sum]
        · intro w₁ _ w₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
          intro z hz1 hz2
          exact hne (Subtype.ext (hz1.2.symm.trans hz2.2))
      have hcard_prod : (Fintype.card (LinearMap.ker π) : ℚ) * (Fintype.card W : ℚ) =
          (q : ℚ) ^ k := by
        have hrk := LinearMap.finrank_range_add_finrank_ker π
        have hdimW : Module.finrank F W = Module.finrank F (LinearMap.range π) := by rw [hW_eq]
        have hnat : Fintype.card (LinearMap.ker π) * Fintype.card W = q ^ k := by
          rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker π),
            Module.card_eq_pow_finrank (K := F) (V := W), hdimW, ← pow_add, add_comm, hrk]
        exact_mod_cast hnat
      have hW_le := sum_rowNrtWeight_subspace_le W
      rw [hfib]
      have hker_nonneg : (0 : ℚ) ≤ (Fintype.card (LinearMap.ker π) : ℚ) := Nat.cast_nonneg _
      have hmul1 : (q : ℚ) ^ k * ((Fintype.card (LinearMap.ker π) : ℚ) *
            ∑ w : W, (rowNrtWeight w.1 : ℚ)) ≤
          (q : ℚ) ^ k * ((Fintype.card (LinearMap.ker π) : ℚ) *
            ((Fintype.card W : ℚ) * ((s : ℚ) - ∑ m ∈ Finset.range s, ((q : ℚ) ^ (m + 1))⁻¹))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_le hker_nonneg) (le_of_lt hqk_pos)
      calc (q : ℚ) ^ k * ((Fintype.card (LinearMap.ker π) : ℚ) * ∑ w : W, (rowNrtWeight w.1 : ℚ))
          ≤ (q : ℚ) ^ k * ((Fintype.card (LinearMap.ker π) : ℚ) *
              ((Fintype.card W : ℚ) * ((s : ℚ) - ∑ m ∈ Finset.range s, ((q : ℚ) ^ (m + 1))⁻¹))) :=
            hmul1
        _ = (q : ℚ) ^ k * ((Fintype.card (LinearMap.ker π) : ℚ) * (Fintype.card W : ℚ)) *
              ((s : ℚ) - ∑ m ∈ Finset.range s, ((q : ℚ) ^ (m + 1))⁻¹) := by ring
        _ = (q : ℚ) ^ k * (q : ℚ) ^ k * ((s : ℚ) * nrtPlotkinDeltaCrit q s) := by
              rw [hcard_prod, hdelta_eq]
        _ = (q : ℚ) ^ k * (q : ℚ) ^ k * (s : ℚ) * nrtPlotkinDeltaCrit q s := by ring
    calc (∑ i : Fin n, ∑ u : C, ∑ v : C, (rowNrtWeight (u.1 i - v.1 i) : ℚ))
        ≤ ∑ _i : Fin n, (q : ℚ) ^ k * (q : ℚ) ^ k * (s : ℚ) * nrtPlotkinDeltaCrit q s :=
          Finset.sum_le_sum fun i _ ↦ hrow_up i
      _ = (q : ℚ) ^ k * (q : ℚ) ^ k * (n : ℚ) * (s : ℚ) * nrtPlotkinDeltaCrit q s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hcomb : ((q : ℚ) ^ k - 1) * (d : ℚ) ≤
      (q : ℚ) ^ k * (n : ℚ) * (s : ℚ) * nrtPlotkinDeltaCrit q s := by
    have h1 := le_trans hlow hup
    nlinarith
  have hdenom : 0 < (d : ℚ) - (n : ℚ) * (s : ℚ) * nrtPlotkinDeltaCrit q s := sub_pos.mpr hcrit
  rw [le_div_iff₀ hdenom]
  linarith

end PlotkinBound

/-! ### 2. Plotkin upper bound for `M_{n,2}(𝔽₂)` (Lemma 3, Corollaries 4–5, Erratum 2a) -/

section Lemma3AndCorollaries

/-- **Lemma 3** (part 1, corrected with `2^(k - 2)`): for `k ≥ 2`,
`LCD[n × 2, k] ≤ (5 * 2^(k - 2) / (2^k - 1)) * n`. -/
theorem maxNRTLCDDist_two_col_le_plotkin {n k : ℕ} (hk : 2 ≤ k) :
    (maxNRTLCDDist n 2 k : ℚ) ≤
      (5 * (2 : ℚ) ^ (k - 2) / ((2 : ℚ) ^ k - 1)) * (n : ℚ) := by
  have hk_pow : (2 : ℚ) ^ k = (2 : ℚ) ^ (k - 2) * 4 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hsub : 2 + m - 2 = m := by omega
    rw [hsub, pow_add]
    norm_num
    ring
  have h2k_gt1 : (1 : ℚ) < (2 : ℚ) ^ k := by
    have hnat : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    exact_mod_cast hnat
  have hdenom_pos : (0 : ℚ) < (2 : ℚ) ^ k - 1 := sub_pos.mpr h2k_gt1
  by_cases hle : (maxNRTLCDDist n 2 k : ℚ) ≤ (5 / 4 : ℚ) * (n : ℚ)
  · refine le_trans hle ?_
    have hn_nonneg : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    refine mul_le_mul_of_nonneg_right ?_ hn_nonneg
    rw [div_le_div_iff₀ (by norm_num) hdenom_pos, hk_pow]
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (k - 2) := by positivity
    linarith
  · push Not at hle
    have hd_pos : 0 < maxNRTLCDDist n 2 k := by
      by_contra hd0
      have hd_eq : maxNRTLCDDist n 2 k = 0 := by omega
      rw [hd_eq] at hle
      have hn_nonneg : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      linarith
    have hex : ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2)),
        Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C := by
      by_contra hnot
      rw [maxNRTLCDDist_eq_zero_of_not_exists hnot] at hd_pos
      omega
    obtain ⟨C, hdim, hlcd, hdC⟩ := exists_code_attaining_maxNRTLCDDist hex
    have hCne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    have hdelta : nrtPlotkinDeltaCrit (Fintype.card (ZMod 2)) 2 = 5 / 8 := by
      rw [ZMod.card]
      unfold nrtPlotkinDeltaCrit
      norm_num
    have hcrit : (n : ℚ) * (2 : ℚ) * nrtPlotkinDeltaCrit (Fintype.card (ZMod 2)) 2 <
        (nrtMinDist C : ℚ) := by
      rw [hdelta, hdC]
      linarith
    have hplot := nrt_plotkin_bound hCne hcrit
    rw [ZMod.card, hdim, hdC] at hplot
    rw [ZMod.card] at hdelta
    rw [hdelta] at hplot
    have hsub_pos : (0 : ℚ) < (maxNRTLCDDist n 2 k : ℚ) - (n : ℚ) * 2 * (5 / 8) :=
      sub_pos.mpr (by linarith)
    norm_num only [Nat.cast_ofNat] at hplot
    rw [le_div_iff₀ hsub_pos] at hplot
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
    have hmul4 : ((2 : ℚ) ^ k - 1) * (maxNRTLCDDist n 2 k : ℚ) ≤
        (2 : ℚ) ^ k * (5 / 4) * (n : ℚ) := by linarith
    rw [hk_pow] at hmul4 ⊢
    linarith

/-- **Lemma 3** (part 2) and **Corollary 5**: for `k ≥ 2` and
`n > ((2^k - 1) / (3 * 2^(k - 2) - 2)) * (k - 1)`, `LCD[n × 2, k] < 2n - k + 1`. -/
theorem maxNRTLCDDist_two_col_lt_singleton {n k : ℕ} (hk : 2 ≤ k)
    (hn : (((2 : ℚ) ^ k - 1) / (3 * (2 : ℚ) ^ (k - 2) - 2)) * ((k : ℚ) - 1) < (n : ℚ)) :
    maxNRTLCDDist n 2 k < 2 * n - k + 1 := by
  have hk_pow : (2 : ℚ) ^ k = (2 : ℚ) ^ (k - 2) * 4 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hsub : 2 + m - 2 = m := by omega
    rw [hsub, pow_add]
    norm_num
    ring
  have hpow_ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ (k - 2) := by
    have hnat : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
    exact_mod_cast hnat
  have h2k_gt1 : (1 : ℚ) < (2 : ℚ) ^ k := by linarith
  have hdenom1 : (0 : ℚ) < (2 : ℚ) ^ k - 1 := sub_pos.mpr h2k_gt1
  have hdenom2 : (0 : ℚ) < 3 * (2 : ℚ) ^ (k - 2) - 2 := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom2] at hn
  have hnk : k ≤ 2 * n := by
    have hk_cast : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hnk_q : (k : ℚ) < (n : ℚ) + 1 := by nlinarith
    have hnk_nat : k < n + 1 := by exact_mod_cast hnk_q
    omega
  have hstrict : (5 * (2 : ℚ) ^ (k - 2) / ((2 : ℚ) ^ k - 1)) * (n : ℚ) <
      (2 * n - k + 1 : ℕ) := by
    have hcast : ((2 * n - k + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - (k : ℚ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hnk, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, div_mul_eq_mul_div, div_lt_iff₀ hdenom1, hk_pow]
    nlinarith
  have hle := maxNRTLCDDist_two_col_le_plotkin (n := n) hk
  have hlt_q : (maxNRTLCDDist n 2 k : ℚ) < (2 * n - k + 1 : ℕ) := lt_of_le_of_lt hle hstrict
  exact_mod_cast hlt_q

/-- **Corollary 4**: for `k ≥ 2` and `n > ((2^k - 1) / (3 * 2^(k - 2) - 2)) * (k - 1)`, there is
no binary NRT-MDS `[n × 2, k]` NRT-LCD code. -/
theorem not_exists_nrtMDS_nrtLCD_two_col {n k : ℕ} (hk : 2 ≤ k)
    (hn : (((2 : ℚ) ^ k - 1) / (3 * (2 : ℚ) ^ (k - 2) - 2)) * ((k : ℚ) - 1) < (n : ℚ)) :
    ¬ ∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2)),
      Module.finrank (ZMod 2) C = k ∧ IsNRTLCD C ∧ IsNRTMDS C := by
  rintro ⟨C, hdim, hlcd, hCne, hmds⟩
  have hlt := maxNRTLCDDist_two_col_lt_singleton hk hn
  have hle := le_maxNRTLCDDist_of_exists ⟨C, hdim, hlcd, le_rfl⟩
  have h1 := one_le_nrtMinDist hCne
  rw [hdim] at hmds
  omega

private lemma isUnit_of_det_eq_one {k : ℕ} [DecidableEq (Fin k)]
    (M : Matrix (Fin k) (Fin k) (ZMod 2)) (hdet : M.det = 1) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  exact isUnit_one

private lemma le_maxNRTLCDDist_of_unit_dagger {n s k d : ℕ} (hk : 1 ≤ k)
    (G : Matrix (Fin k) (Fin n × Fin s) (ZMod 2))
    (hu : IsUnit (G * daggerMatrix G))
    (hd : ∀ a : Fin k → ZMod 2, a ≠ 0 →
      d ≤ nrtWeight ((matrixFlattenEquiv (ZMod 2) n s).symm (a ᵥ* G))) :
    d ≤ maxNRTLCDDist n s k := by
  obtain ⟨hli, hlcd⟩ := (isUnit_mul_daggerMatrix_iff G).mp hu
  have hdim : Module.finrank (ZMod 2) (blockCode G) = k := by
    simpa using finrank_blockCode hli
  have hCne : blockCode G ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  refine le_maxNRTLCDDist_of_exists ⟨blockCode G, hdim, hlcd, ?_⟩
  rw [le_nrtMinDist_iff hCne]
  intro v hv hv0
  have hv' : (matrixFlattenEquiv (ZMod 2) n s) v ∈ G.generatedBy := hv
  rw [Matrix.mem_generatedBy_iff] at hv'
  obtain ⟨a, ha⟩ := hv'
  have hv_eq : v = (matrixFlattenEquiv (ZMod 2) n s).symm (a ᵥ* G) := by
    rw [ha, LinearEquiv.symm_apply_apply]
  have ha0 : a ≠ 0 := by
    intro h0
    apply hv0
    rw [hv_eq, h0, Matrix.zero_vecMul, map_zero]
  rw [hv_eq]
  exact hd a ha0

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma rowNrtWeight_fin2 {F : Type*} [Zero F] [DecidableEq F] (r : Fin 2 → F) :
    rowNrtWeight r = if r 1 ≠ 0 then 2 else if r 0 ≠ 0 then 1 else 0 := by
  by_cases h1 : r 1 ≠ 0
  · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [rowNrtWeight_eq_iff _ (by decide) le_rfl]
    exact ⟨h1, fun j hj ↦ absurd j.isLt (by omega)⟩
  · push Not at h1
    simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h0 : r 0 ≠ 0
    · simp only [h0, not_false_eq_true, ↓reduceIte]
      rw [rowNrtWeight_eq_iff _ le_rfl (by decide)]
      refine ⟨h0, fun j hj ↦ ?_⟩
      fin_cases j
      · simp at hj
      · exact h1
    · push Not at h0
      simp only [h0, not_true_eq_false, ↓reduceIte]
      rw [rowNrtWeight_eq_zero_iff]
      ext j; fin_cases j <;> simp [h0, h1]

private lemma nrtWeight_fin2 {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (M : Matrix (Fin n) (Fin 2) F) :
    nrtWeight M = ∑ b : Fin n, (if M b 1 ≠ 0 then 2 else if M b 0 ≠ 0 then 1 else 0) := by
  rw [nrtWeight_def]
  exact Finset.sum_congr rfl fun b _ ↦ rowNrtWeight_fin2 (M b)

/-- **Erratum 2a counterexample** at `(k, n) = (4, 4)`: constructs an explicit binary `[4 × 2, 4]`
NRT-LCD code with minimum NRT distance `≥ 2`, showing `2 ≤ LCD[4 × 2, 4]` and refuting the printed
bound `LCD[4 × 2, 4] ≤ (5 / (2^4 - 1)) * 4 = 4/3` in Lemma 3 of `arXiv:2302.02037v1`. -/
theorem lemma3_counterexample_k4_n4 :
    2 ≤ maxNRTLCDDist 4 2 4 ∧ ((5 : ℚ) / ((2 : ℚ) ^ 4 - 1)) * 4 < 2 := by
  refine ⟨?_, by norm_num⟩
  let G : Matrix (Fin 4) (Fin 4 × Fin 2) (ZMod 2) :=
    Matrix.of fun r p ↦
      match p.1.val, r.val, p.2.val with
      | 0, 0, 0 | 0, 1, 1 => 1
      | 1, 2, 0 | 1, 3, 1 => 1
      | 2, 0, _ | 2, 2, _ => 1
      | 3, 1, _ | 3, 3, _ => 1
      | _, _, _ => 0
  refine le_maxNRTLCDDist_of_unit_dagger (by omega) G
    (isUnit_of_det_eq_one _ (by decide)) fun a ha0 ↦ ?_
  rw [nrtWeight_fin2]
  rcases zmod2_cases (a 0) with h0 | h0 <;>
    rcases zmod2_cases (a 1) with h1 | h1 <;>
    rcases zmod2_cases (a 2) with h2 | h2 <;>
    rcases zmod2_cases (a 3) with h3 | h3
  · exfalso
    apply ha0
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  all_goals
    have ha_eq : a = ![a 0, a 1, a 2, a 3] := by ext i; fin_cases i <;> rfl
    rw [ha_eq, h0, h1, h2, h3]
    decide

end Lemma3AndCorollaries

/-! ### 3. Exact values `LCD[2 × 2, 2] = 2` and `LCD[3 × 2, 2] = 5` (Theorem 9) -/

section Theorem9

private lemma two_by_two_not_nrtLCD_of_minDist_ge_three
    {C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))}
    (hdim : Module.finrank (ZMod 2) C = 2) (hlcd : IsNRTLCD C)
    (hd : 3 ≤ nrtMinDist C) : False := by
  classical
  have hcard : Fintype.card C = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := C), ZMod.card, hdim]
    norm_num
  have hCne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨v₀, hv₀C, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
  have hex_v₁ : ∃ v₁ ∈ C, v₁ ≠ 0 ∧ v₁ ≠ v₀ := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset C) ⊆ {⟨0, C.zero_mem⟩, ⟨v₀, hv₀C⟩} := by
      intro ⟨x, hxC⟩ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr (hall x hxC hx0)
    have hcle := Finset.card_le_card hsub
    rw [Finset.card_univ, hcard] at hcle
    have h2 : ({(⟨0, C.zero_mem⟩ : C), ⟨v₀, hv₀C⟩} : Finset C).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨v₁, hv₁C, hv₁ne, hv₁v₀⟩ := hex_v₁
  have hv₂C : v₀ + v₁ ∈ C := C.add_mem hv₀C hv₁C
  have hv₂ne : v₀ + v₁ ≠ 0 := by
    intro hsum
    apply hv₁v₀
    have hadd := congrArg (v₀ + ·) hsum
    simp only [add_zero] at hadd
    have h2 : v₀ + v₀ = 0 := by
      ext i j
      exact CharTwo.add_self_eq_zero (v₀ i j)
    rw [← add_assoc, h2, zero_add] at hadd
    exact hadd
  have hw₀ : 3 ≤ nrtWeight v₀ := le_trans hd (nrtMinDist_le_of_mem_ne_zero hv₀C hv₀ne)
  have hw₁ : 3 ≤ nrtWeight v₁ := le_trans hd (nrtMinDist_le_of_mem_ne_zero hv₁C hv₁ne)
  have hw₂ : 3 ≤ nrtWeight (v₀ + v₁) := le_trans hd (nrtMinDist_le_of_mem_ne_zero hv₂C hv₂ne)
  have hspan_eq : Submodule.span (ZMod 2) {v₀, v₁} = C := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro x (rfl | rfl) <;> assumption
    · have hli : LinearIndependent (ZMod 2) ![v₀, v₁] := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have ha' : a 0 • v₀ + a 1 • v₁ = 0 := by
          simpa [Fin.sum_univ_two] using ha
        rcases zmod2_cases (a 0) with ha0 | ha0 <;> rcases zmod2_cases (a 1) with ha1 | ha1
        · intro i; fin_cases i <;> simp [ha0, ha1]
        · simp only [ha0, ha1, zero_smul, one_smul, zero_add] at ha'; exact absurd ha' hv₁ne
        · simp only [ha0, ha1, zero_smul, one_smul, add_zero] at ha'; exact absurd ha' hv₀ne
        · simp only [ha0, ha1, one_smul] at ha'
          exact absurd ha' hv₂ne
      have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [hi.symm],
          fun h ↦ h.elim (fun hx ↦ ⟨0, hx.symm⟩) (fun hx ↦ ⟨1, hx.symm⟩)⟩
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have hgram : nrtInner v₀ v₀ * nrtInner v₁ v₁ + nrtInner v₀ v₁ * nrtInner v₁ v₀ ≠ 0 := by
    intro hdet
    by_cases hrow1 : nrtInner v₀ v₁ = 0 ∧ nrtInner v₁ v₁ = 0
    · have hv₁_dual : v₁ ∈ nrtDual C := by
        rw [mem_nrtDual]
        intro u huC
        rw [← hspan_eq, Submodule.mem_span_pair] at huC
        obtain ⟨a, b, rfl⟩ := huC
        have hlin : nrtInner v₁ (a • v₀ + b • v₁) = a * nrtInner v₁ v₀ + b * nrtInner v₁ v₁ := by
          rw [nrtInner_def, nrtInner_def, nrtInner_def]
          simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          ring
        rw [hlin, nrtInner_comm v₁ v₀, hrow1.1, hrow1.2, mul_zero, mul_zero, add_zero]
      have hbot : v₁ ∈ (⊥ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
        (isNRTLCD_iff_inf_eq_bot C).mp hlcd ▸ ⟨hv₁C, hv₁_dual⟩
      exact hv₁ne ((Submodule.mem_bot (ZMod 2)).mp hbot)
    · set z := nrtInner v₁ v₁ • v₀ + nrtInner v₀ v₁ • v₁
      have hzC : z ∈ C := C.add_mem (C.smul_mem _ hv₀C) (C.smul_mem _ hv₁C)
      have hzne : z ≠ 0 := by
        intro hz0
        rcases zmod2_cases (nrtInner v₁ v₁) with hc0 | hc0 <;>
          rcases zmod2_cases (nrtInner v₀ v₁) with hc1 | hc1
        · exact hrow1 ⟨hc1, hc0⟩
        · simp only [z, hc0, hc1, zero_smul, one_smul, zero_add] at hz0; exact hv₁ne hz0
        · simp only [z, hc0, hc1, zero_smul, one_smul, add_zero] at hz0; exact hv₀ne hz0
        · simp only [z, hc0, hc1, one_smul] at hz0; exact hv₂ne hz0
      have hz_dual : z ∈ nrtDual C := by
        rw [mem_nrtDual]
        intro u huC
        rw [← hspan_eq, Submodule.mem_span_pair] at huC
        obtain ⟨a, b, rfl⟩ := huC
        have hlin : nrtInner z (a • v₀ + b • v₁) =
            a * (nrtInner v₁ v₁ * nrtInner v₀ v₀ + nrtInner v₀ v₁ * nrtInner v₁ v₀) +
            b * (nrtInner v₁ v₁ * nrtInner v₀ v₁ + nrtInner v₀ v₁ * nrtInner v₁ v₁) := by
          dsimp only [z]
          rw [nrtInner_def, nrtInner_def, nrtInner_def, nrtInner_def, nrtInner_def]
          simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_add,
            Finset.sum_add_distrib]
          ring
        have hsymm_term :
            nrtInner v₁ v₁ * nrtInner v₀ v₁ + nrtInner v₀ v₁ * nrtInner v₁ v₁ = 0 := by
          rw [mul_comm (nrtInner v₀ v₁) (nrtInner v₁ v₁)]
          exact CharTwo.add_self_eq_zero _
        rw [hlin, mul_comm (nrtInner v₁ v₁) (nrtInner v₀ v₀), hdet, hsymm_term, mul_zero,
          mul_zero, add_zero]
      have hbot : z ∈ (⊥ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
        (isNRTLCD_iff_inf_eq_bot C).mp hlcd ▸ ⟨hzC, hz_dual⟩
      exact hzne ((Submodule.mem_bot (ZMod 2)).mp hbot)
  have hdec : ∀ (u w : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      3 ≤ ∑ b : Fin 2, (if u b 1 ≠ 0 then 2 else if u b 0 ≠ 0 then 1 else 0) →
      3 ≤ ∑ b : Fin 2, (if w b 1 ≠ 0 then 2 else if w b 0 ≠ 0 then 1 else 0) →
      3 ≤ ∑ b : Fin 2, (if (u + w) b 1 ≠ 0 then 2 else if (u + w) b 0 ≠ 0 then 1 else 0) →
      nrtInner u u * nrtInner w w + nrtInner u w * nrtInner w u = 0 := by
    decide
  rw [nrtWeight_fin2] at hw₀ hw₁ hw₂
  exact hgram (hdec v₀ v₁ hw₀ hw₁ hw₂)

/-- **Theorem 9(i)**: `LCD[2 × 2, 2] = 2`. -/
theorem maxNRTLCDDist_two_two_two : maxNRTLCDDist 2 2 2 = 2 := by
  apply le_antisymm
  · apply csSup_le'
    rintro d ⟨C, hdim, hlcd, rfl⟩
    by_contra hlt
    push Not at hlt
    exact two_by_two_not_nrtLCD_of_minDist_ge_three hdim hlcd hlt
  · let G : Matrix (Fin 2) (Fin 2 × Fin 2) (ZMod 2) :=
      Matrix.of fun r p ↦
        match r.val, p.1.val, p.2.val with
        | 0, 0, 0 | 0, 1, 0 | 0, 1, 1 => 1
        | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => 1
        | _, _, _ => 0
    refine le_maxNRTLCDDist_of_unit_dagger (by omega) G
      (isUnit_of_det_eq_one _ (by decide)) fun a ha0 ↦ ?_
    rw [nrtWeight_fin2]
    rcases zmod2_cases (a 0) with h0 | h0 <;> rcases zmod2_cases (a 1) with h1 | h1
    · exfalso; apply ha0; ext i; fin_cases i <;> simp [h0, h1]
    all_goals
      have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
      rw [ha_eq, h0, h1]
      decide

/-- **Theorem 9(ii)**: `LCD[3 × 2, 2] = 5`. -/
theorem maxNRTLCDDist_three_two_two : maxNRTLCDDist 3 2 2 = 5 := by
  apply le_antisymm
  · simpa using maxNRTLCDDist_le_singleton (n := 3) (s := 2) (k := 2) (by omega)
  · let G : Matrix (Fin 2) (Fin 3 × Fin 2) (ZMod 2) :=
      Matrix.of fun r p ↦
        match r.val, p.1.val, p.2.val with
        | 0, 0, 0 | 0, 1, 0 | 0, 1, 1 | 0, 2, 0 | 0, 2, 1 => 1
        | 1, 0, 1 | 1, 1, 1 | 1, 2, 0 => 1
        | _, _, _ => 0
    refine le_maxNRTLCDDist_of_unit_dagger (by omega) G
      (isUnit_of_det_eq_one _ (by decide)) fun a ha0 ↦ ?_
    rw [nrtWeight_fin2]
    rcases zmod2_cases (a 0) with h0 | h0 <;> rcases zmod2_cases (a 1) with h1 | h1
    · exfalso; apply ha0; ext i; fin_cases i <;> simp [h0, h1]
    all_goals
      have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
      rw [ha_eq, h0, h1]
      decide

end Theorem9

/-! ### 4. Classification of `[n × 2, 2]` NRT-MDS NRT-LCD codes (Corollary 6, Erratum 2b,
Theorem 10) -/

section Corollary6AndTheorem10

/-- **Corollary 6** (`\label{ndif3}`, including the `n = 1` boundary case): for `1 ≤ n`, there
exists a binary NRT-MDS `[n × 2, 2]` NRT-LCD code if and only if `n = 1` or `n = 3`. -/
theorem exists_nrtMDS_nrtLCD_two_col_dim_two_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ C : Submodule (ZMod 2) (Matrix (Fin n) (Fin 2) (ZMod 2)),
      Module.finrank (ZMod 2) C = 2 ∧ IsNRTLCD C ∧ IsNRTMDS C) ↔
      n = 1 ∨ n = 3 := by
  constructor
  · rintro ⟨C, hdim, hlcd, _, hmds⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hn1, hn3⟩ := hnot
    by_cases hn2 : n = 2
    · subst hn2
      have hle := le_maxNRTLCDDist_of_exists ⟨C, hdim, hlcd, le_rfl⟩
      rw [maxNRTLCDDist_two_two_two] at hle
      omega
    · have hn4 : 4 ≤ n := by omega
      have hplot_cond : (((2 : ℚ) ^ 2 - 1) / (3 * (2 : ℚ) ^ (2 - 2) - 2)) * ((2 : ℚ) - 1) <
          (n : ℚ) := by
        have hn4_q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn4
        norm_num
        linarith
      exact not_exists_nrtMDS_nrtLCD_two_col le_rfl hplot_cond ⟨C, hdim, hlcd, ⟨by
        intro hbot
        rw [hbot, finrank_bot] at hdim
        omega, hmds⟩⟩
  · rintro (rfl | rfl)
    · refine ⟨⊤, ?_, ?_, ?_, ?_⟩
      · rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
          Module.finrank_self]
      · rw [isNRTLCD_iff_inf_eq_bot, top_inf_eq]
        ext v
        simp only [mem_nrtDual, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
        constructor
        · intro hv
          ext i j
          fin_cases i
          fin_cases j
          · have h0 := hv (Matrix.of fun _ l ↦ if l = 1 then 1 else 0)
            simpa [nrtInner_def, Fin.rev] using h0
          · have h1 := hv (Matrix.of fun _ l ↦ if l = 0 then 1 else 0)
            simpa [nrtInner_def, Fin.rev] using h1
        · rintro rfl v; simp [nrtInner_def]
      · intro hbot
        have hdim : Module.finrank (ZMod 2)
            (⊤ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2))) = 2 := by
          rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
            Module.finrank_self]
        rw [hbot, finrank_bot] at hdim
        omega
      · have hdim : Module.finrank (ZMod 2)
            (⊤ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2))) = 2 := by
          rw [finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
            Module.finrank_self]
        have hmin : nrtMinDist (⊤ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2))) = 1 := by
          apply le_antisymm
          · let m₀ : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ l ↦ if l = 0 then 1 else 0
            have hmem : m₀ ∈ (⊤ : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2))) :=
              Submodule.mem_top
            have hne : m₀ ≠ 0 := by decide
            have hw : nrtWeight m₀ = 1 := by rw [nrtWeight_fin2]; decide
            exact le_trans (nrtMinDist_le_of_mem_ne_zero hmem hne) (by rw [hw])
          · exact one_le_nrtMinDist (by
              intro hbot
              rw [hbot, finrank_bot] at hdim
              omega)
        rw [hdim, hmin]
    · obtain ⟨C, hdim, hlcd, hdC⟩ := exists_code_attaining_maxNRTLCDDist (n := 3) (s := 2) (k := 2)
        (by
          by_contra hnot
          have h0 := maxNRTLCDDist_eq_zero_of_not_exists hnot
          rw [maxNRTLCDDist_three_two_two] at h0
          omega)
      rw [maxNRTLCDDist_three_two_two] at hdC
      have hCne : C ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdim
        omega
      exact ⟨C, hdim, hlcd, hCne, by omega⟩

/-- **Erratum 2b counterexample** at `n = 1`: `⊤ ≤ Matrix (Fin 1) (Fin 2) (ZMod 2)` is a binary
NRT-MDS `[1 × 2, 2]` NRT-LCD code, refuting the claim in Corollary 6 that such a
code exists if and only if `n = 3`. -/
theorem erratum2_counterexample_n1 :
    let C : Submodule (ZMod 2) (Matrix (Fin 1) (Fin 2) (ZMod 2)) := ⊤
    Module.finrank (ZMod 2) C = 2 ∧ IsNRTLCD C ∧ IsNRTMDS C := by
  obtain ⟨C, hdim, hlcd, hmds⟩ :=
    (exists_nrtMDS_nrtLCD_two_col_dim_two_iff le_rfl).mpr (Or.inl rfl)
  have htop : C = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  subst htop
  exact ⟨hdim, hlcd, hmds⟩

private lemma card_filter_lt_sub_one (N : ℕ) :
    (Finset.univ.filter fun b : Fin N ↦ b.val < N - 1).card = N - 1 := by
  have hbi : (Finset.univ.filter fun b : Fin N ↦ b.val < N - 1) =
      Finset.univ.image (fun l : Fin (N - 1) ↦ (⟨l.val, by omega⟩ : Fin N)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hb ↦ ⟨⟨b.val, hb⟩, Fin.ext rfl⟩, by rintro ⟨l, rfl⟩; exact l.isLt⟩
  rw [hbi, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
    Finset.card_univ, Fintype.card_fin]

/-- **Theorem 10**: for any positive integer `n ≠ 3`, `n ≤ LCD[n × 2, 2] ≤ 2n - 1`. -/
theorem n_le_maxNRTLCDDist_two_col_dim_two {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≠ 3) :
    n ≤ maxNRTLCDDist n 2 2 ∧ maxNRTLCDDist n 2 2 ≤ 2 * n - 1 := by
  refine ⟨?_, ?_⟩
  · rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨m, rfl⟩ := heven
      have hm1 : 1 ≤ m := by omega
      let G : Matrix (Fin 2) (Fin (m + m) × Fin 2) (ZMod 2) :=
        Matrix.of fun r p ↦
          if r.val = 0 then (if p.2.val = 0 then 1 else 0)
          else (if p.1.val < m + m - 1 ∧ p.2.val = 1 then 1 else 0)
      have hmul : G * daggerMatrix G = !![(0 : ZMod 2), 1; 1, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, daggerMatrix_apply, G, Matrix.of_apply,
            Fintype.sum_prod_type]
        · refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [Fin.sum_univ_two]
          simp [Fin.rev]
        · have hinner : ∀ b : Fin (m + m), (∑ c : Fin 2,
              (if c.val = 0 then (1 : ZMod 2) else 0) *
                (if b.val < m + m - 1 ∧ (Fin.rev c).val = 1 then 1 else 0)) =
              if b.val < m + m - 1 then 1 else 0 := by
            intro b
            by_cases hb : b.val < m + m - 1
            · simp only [hb, true_and, ↓reduceIte]
              decide
            · simp only [hb, false_and, ↓reduceIte]
              decide
          simp only [↓reduceIte, Nat.one_ne_zero]
          rw [Finset.sum_congr rfl fun b _ ↦ hinner b, Finset.sum_boole,
            card_filter_lt_sub_one (m + m)]
          have hsub : m + m - 1 = 2 * (m - 1) + 1 := by omega
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul,
            zero_add]
          rfl
        · have hinner : ∀ b : Fin (m + m), (∑ c : Fin 2,
              (if b.val < m + m - 1 ∧ c.val = 1 then (1 : ZMod 2) else 0) *
                (if (Fin.rev c).val = 0 then 1 else 0)) =
              if b.val < m + m - 1 then 1 else 0 := by
            intro b
            by_cases hb : b.val < m + m - 1
            · simp only [hb, true_and, ↓reduceIte]
              decide
            · simp only [hb, false_and, ↓reduceIte]
              decide
          simp only [↓reduceIte, Nat.one_ne_zero]
          rw [Finset.sum_congr rfl fun b _ ↦ hinner b, Finset.sum_boole,
            card_filter_lt_sub_one (m + m)]
          have hsub : m + m - 1 = 2 * (m - 1) + 1 := by omega
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul,
            zero_add]
          rfl
        · refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [Fin.sum_univ_two]
          simp [Fin.rev]
      have hu : IsUnit (G * daggerMatrix G) := by
        rw [hmul, Matrix.isUnit_iff_isUnit_det]
        have hdet : (!![(0 : ZMod 2), 1; 1, 0]).det = 1 := by decide
        rw [hdet]
        exact isUnit_one
      refine le_maxNRTLCDDist_of_unit_dagger (by omega) G hu fun a ha0 ↦ ?_
      rw [nrtWeight_def]
      rcases zmod2_cases (a 0) with ha0_val | ha0_val <;>
        rcases zmod2_cases (a 1) with ha1_val | ha1_val
      · exfalso; apply ha0; ext i; fin_cases i <;> simp [ha0_val, ha1_val]
      · have hrow : ∀ b : Fin (m + m),
            rowNrtWeight (((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b) =
              if b.val < m + m - 1 then 2 else 0 := by
          intro b
          have hb0 : ((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b 0 = 0 := by
            simp [G, Matrix.vecMul, dotProduct, ha0_val]
          have hb1 : ((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b 1 =
              if b.val < m + m - 1 then 1 else 0 := by
            simp [G, Matrix.vecMul, dotProduct, ha1_val]
          split_ifs with hb
          · rw [rowNrtWeight_eq_iff _ (by decide) le_rfl]
            refine ⟨by simp [hb1, hb], fun j hj ↦ absurd j.isLt (by omega)⟩
          · rw [rowNrtWeight_eq_zero_iff]
            ext j; fin_cases j <;> simp [hb0, hb1, hb]
        have h2eq : (∑ b : Fin (m + m), (if b.val < m + m - 1 then 2 else 0)) =
            2 * ∑ b : Fin (m + m), (if b.val < m + m - 1 then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun b _ ↦ hrow b, h2eq, Finset.sum_boole, Nat.cast_id,
          card_filter_lt_sub_one (m + m)]
        omega
      · have hrow : ∀ b : Fin (m + m),
            rowNrtWeight (((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b) = 1 := by
          intro b
          have hb0 : ((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b 0 = 1 := by
            simp [G, Matrix.vecMul, dotProduct, ha0_val]
          have hb1 : ((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b 1 = 0 := by
            simp [G, Matrix.vecMul, dotProduct, ha1_val]
          rw [rowNrtWeight_eq_iff _ le_rfl (by decide)]
          refine ⟨by simp [hb0], fun j hj ↦ ?_⟩
          fin_cases j
          · simp at hj
          · exact hb1
        simp [hrow]
      · have hrow : ∀ b : Fin (m + m),
            rowNrtWeight (((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b) =
              if b.val < m + m - 1 then 2 else 1 := by
          intro b
          have hb0 : ((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b 0 = 1 := by
            simp [G, Matrix.vecMul, dotProduct, ha0_val]
          have hb1 : ((matrixFlattenEquiv (ZMod 2) (m + m) 2).symm (a ᵥ* G)) b 1 =
              if b.val < m + m - 1 then 1 else 0 := by
            simp [G, Matrix.vecMul, dotProduct, ha1_val]
          split_ifs with hb
          · rw [rowNrtWeight_eq_iff _ (by decide) le_rfl]
            refine ⟨by simp [hb1, hb], fun j hj ↦ absurd j.isLt (by omega)⟩
          · rw [rowNrtWeight_eq_iff _ le_rfl (by decide)]
            refine ⟨by simp [hb0], fun j hj ↦ ?_⟩
            fin_cases j
            · simp at hj
            · simp [hb1, hb]
        simp only [hrow]
        calc m + m ≤ ∑ _b : Fin (m + m), 1 := by simp
          _ ≤ ∑ b : Fin (m + m), (if b.val < m + m - 1 then 2 else 1) :=
              Finset.sum_le_sum fun b _ ↦ by split_ifs <;> omega
    · obtain ⟨m, rfl⟩ := hodd
      let G : Matrix (Fin 2) (Fin (2 * m + 1) × Fin 2) (ZMod 2) :=
        Matrix.of fun r p ↦
          if r.val = 0 then (if p.2.val = 0 then 1 else 0)
          else (if p.2.val = 1 then 1 else 0)
      have hmul : G * daggerMatrix G = !![(0 : ZMod 2), 1; 1, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, daggerMatrix_apply, G, Matrix.of_apply,
            Fintype.sum_prod_type]
        · refine Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [Fin.sum_univ_two]
          simp [Fin.rev]
        · have hinner : ∀ _b : Fin (2 * m + 1), (∑ c : Fin 2,
              (if c.val = 0 then (1 : ZMod 2) else 0) *
                (if (Fin.rev c).val = 1 then 1 else 0)) = 1 := by
            intro _; decide
          simp only [↓reduceIte, Nat.one_ne_zero]
          rw [Finset.sum_congr rfl fun b _ ↦ hinner b, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul, zero_add]
          rfl
        · have hinner : ∀ _b : Fin (2 * m + 1), (∑ c : Fin 2,
              (if c.val = 1 then (1 : ZMod 2) else 0) *
                (if (Fin.rev c).val = 0 then 1 else 0)) = 1 := by
            intro _; decide
          simp only [↓reduceIte, Nat.one_ne_zero]
          rw [Finset.sum_congr rfl fun b _ ↦ hinner b, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2, zero_mul, zero_add]
          rfl
        · refine Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [Fin.sum_univ_two]
          simp [Fin.rev]
      have hu : IsUnit (G * daggerMatrix G) := by
        rw [hmul, Matrix.isUnit_iff_isUnit_det]
        have hdet : (!![(0 : ZMod 2), 1; 1, 0]).det = 1 := by decide
        rw [hdet]
        exact isUnit_one
      refine le_maxNRTLCDDist_of_unit_dagger (by omega) G hu fun a ha0 ↦ ?_
      rw [nrtWeight_def]
      have hrow_ge : ∀ b : Fin (2 * m + 1),
          1 ≤ rowNrtWeight (((matrixFlattenEquiv (ZMod 2) (2 * m + 1) 2).symm (a ᵥ* G)) b) := by
        intro b
        have hb0 : ((matrixFlattenEquiv (ZMod 2) (2 * m + 1) 2).symm (a ᵥ* G)) b 0 = a 0 := by
          simp [G, Matrix.vecMul, dotProduct]
        have hb1 : ((matrixFlattenEquiv (ZMod 2) (2 * m + 1) 2).symm (a ᵥ* G)) b 1 = a 1 := by
          simp [G, Matrix.vecMul, dotProduct]
        have hvb_ne : ((matrixFlattenEquiv (ZMod 2) (2 * m + 1) 2).symm (a ᵥ* G)) b ≠ 0 := by
          intro hzero
          apply ha0
          ext i
          fin_cases i
          · exact hb0.symm.trans (congrFun hzero 0)
          · exact hb1.symm.trans (congrFun hzero 1)
        by_contra hlt
        have hw0 : rowNrtWeight
            (((matrixFlattenEquiv (ZMod 2) (2 * m + 1) 2).symm (a ᵥ* G)) b) = 0 := by omega
        exact hvb_ne ((rowNrtWeight_eq_zero_iff _).mp hw0)
      calc 2 * m + 1 = ∑ _b : Fin (2 * m + 1), 1 := by simp
        _ ≤ ∑ b : Fin (2 * m + 1),
              rowNrtWeight (((matrixFlattenEquiv (ZMod 2) (2 * m + 1) 2).symm (a ᵥ* G)) b) :=
            Finset.sum_le_sum fun b _ ↦ hrow_ge b
  · have hub : maxNRTLCDDist n 2 2 ≤ 2 * n - 1 := by
      have h := maxNRTLCDDist_le_singleton (n := n) (s := 2) (k := 2) (by omega)
      omega
    exact hub

end Corollary6AndTheorem10

end Papers.arxiv_2302_02037
