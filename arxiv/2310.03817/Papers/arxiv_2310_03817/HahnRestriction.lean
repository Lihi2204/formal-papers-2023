module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs

import Papers.arxiv_2310_03817.AjtaiApproxMajority
import Papers.arxiv_2310_03817.DecisionListCollapse
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hahn's Restriction Lemma and Proposition 1 (`UHAT ⊊ AC^0`)

This module proves unconditionally under standard Lean axioms Hahn's restriction lemma (2020) for
unique-hard-attention transformers and deduces Proposition 1 (`\label{notac0}`, `main.tex:302-304`)
of `arXiv:2310.03817`:

- `hahn_uhat_restriction`: for any UHAT `T` and any `ε ∈ (0, 1)`, there is `c : ℕ` such that for
  every input length `n > 0`, embedding `f`, and positional encoding `p`, some partial assignment
  fixing at most `ε n` coordinates makes the output of `T` at position `0` depend on at most `c`
  unfixed coordinates.
- `not_uhat_accepts_approxMajority`: no UHAT accepts any approximate majority language
  (Proposition 1).
- `exists_ac0_not_uhat`: there exists a binary language `L ⊆ {0, 1}^+` in `AC^0` (from
  `AjtaiApproxMajority.lean`) that is not accepted by any UHAT.

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Single-layer induction step for Hahn's restriction lemma: given a partial assignment `ρ₀`
under which every position `j` of `v` depends on a set `D j ⊆ freeDom ρ₀` of size `≤ c`, for
any `ε ∈ (0, 1)` there exists an extension `ρ` fixing at most `ε n` additional coordinates such
that every position `i` after one standard UHAT layer depends on at most `c'` unfixed
coordinates. -/
private theorem hahn_layer_step {d e : ℕ} (c : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c' : ℕ, ∀ (n : ℕ) (hn : 0 < n)
      (L : UHATLayer d e)
      (v : (Fin n → Bool) → Fin n → EuclideanSpace ℝ (Fin d))
      (ρ₀ : Fin n → Option Bool)
      (D : Fin n → Finset (Fin n)),
      (∀ j, (D j).card ≤ c) →
      (∀ j, DependsOn ρ₀ (fun x ↦ v x j) (D j)) →
      ∃ (ρ : Fin n → Option Bool) (D' : Fin n → Finset (Fin n)),
        Refines ρ ρ₀ ∧
        ((fixedDom ρ).card : ℝ) ≤ ((fixedDom ρ₀).card : ℝ) + ε * (n : ℝ) ∧
        (∀ i, (D' i).card ≤ c') ∧
        (∀ i, DependsOn ρ (fun x ↦ L.eval hn (v x) i) (D' i)) := by
  classical
  let ε₁ : ℝ := ε / 2
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ < 1 := by dsimp [ε₁]; linarith
  let δ : ℝ := (ε / 2) / (((c + 1 : ℕ) : ℝ) * (2 : ℝ) ^ c)
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := dl_collapse c hε₁0 hε₁1 hδ
  refine ⟨c + 2 ^ c * K, fun n hn L v ρ₀ D hDcard hDdep ↦ ?_⟩
  cases L with
  | relu k =>
    refine ⟨ρ₀, D, Refines.refl ρ₀, by linarith [show 0 ≤ ε * (n : ℝ) by positivity],
      fun i ↦ (hDcard i).trans (Nat.le_add_right c _), fun i ↦ ?_⟩
    rw [dependsOn_iff]
    refine ⟨(dependsOn_iff.mp (hDdep i)).1, fun x y hx hy hxy ↦ ?_⟩
    simp only [UHATLayer.eval_relu]
    have hv := (dependsOn_iff.mp (hDdep i)).2 x y hx hy hxy
    rw [hv]
  | standard A B C =>
    let U := {u : Fin n // u ∈ freeDom ρ₀}
    let extOf (x : U → Bool) : Fin n → Bool := fun u ↦
      if h : u ∈ freeDom ρ₀ then x ⟨u, h⟩ else (ρ₀ u).getD false
    have hextOf_ext : ∀ x : U → Bool, Extends (extOf x) ρ₀ := by
      intro x u b hb
      have hnf : u ∉ freeDom ρ₀ := by
        rw [mem_freeDom, hb]
        simp
      simp [extOf, hnf, hb]
    have hextOf_free : ∀ (x : U → Bool) (u : U), extOf x u.1 = x u := by
      intro x ⟨u, hu⟩
      simp [extOf, hu]
    let valAt (j : Fin n) (β : {u // u ∈ D j} → Bool) : EuclideanSpace ℝ (Fin d) :=
      v (extOf fun u ↦ if h : u.1 ∈ D j then β ⟨u.1, h⟩ else false) j
    have hvalAt_eq : ∀ (j : Fin n) (x : Fin n → Bool), Extends x ρ₀ →
        v x j = valAt j (fun u ↦ x u.1) := by
      intro j x hx
      have hdep := (dependsOn_iff.mp (hDdep j)).2 x
        (extOf fun u ↦ if h : u.1 ∈ D j then x u.1 else false) hx
        (hextOf_ext fun u ↦ if h : u.1 ∈ D j then x u.1 else false)
      dsimp only [valAt] at hdep ⊢
      refine hdep fun u hu ↦ ?_
      have huFree : u ∈ freeDom ρ₀ := (dependsOn_iff.mp (hDdep j)).1 hu
      simp [extOf, huFree, hu]
    let Pair := Σ i : Fin n, ({u // u ∈ D i} → Bool)
    let Cand := Σ j : Fin n, ({u // u ∈ D j} → Bool)
    let candTermU (cand : Cand) : U → Option Bool := fun u ↦
      if h : u.1 ∈ D cand.1 then some (cand.2 ⟨u.1, h⟩) else none
    have hcandTermU_card : ∀ cand : Cand, (fixedDom (candTermU cand)).card ≤ c := by
      intro cand
      have hle : (fixedDom (candTermU cand)).card ≤ (D cand.1).card := by
        refine Finset.card_le_card_of_injOn Subtype.val (fun u hu ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h)
        rw [Finset.mem_coe, mem_fixedDom] at hu
        dsimp only [candTermU] at hu
        split_ifs at hu with h
        · exact h
        · simp at hu
      exact hle.trans (hDcard cand.1)
    let enumCand : Cand ≃ Fin (Fintype.card Cand) := Fintype.equivFin Cand
    let candKey (p : Pair) (cand : Cand) : ℝ × ℕ :=
      (inner ℝ (A (valAt p.1 p.2)) (B (valAt cand.1 cand.2)), cand.1.val)
    let prefRel (p : Pair) (c₁ c₂ : Cand) : Prop :=
      (candKey p c₁).1 > (candKey p c₂).1 ∨
      ((candKey p c₁).1 = (candKey p c₂).1 ∧
        ((candKey p c₁).2 < (candKey p c₂).2 ∨
          ((candKey p c₁).2 = (candKey p c₂).2 ∧ enumCand c₁ ≤ enumCand c₂)))
    have hpref_trans (p : Pair) : IsTrans Cand (prefRel p) := ⟨fun a b c h1 h2 ↦ by
      rcases h1 with h1 | ⟨e1, l1 | ⟨j1, k1⟩⟩ <;> rcases h2 with h2 | ⟨e2, l2 | ⟨j2, k2⟩⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, Or.inl (lt_trans l1 l2)⟩
      · exact Or.inr ⟨e1.trans e2, Or.inl (j2 ▸ l1)⟩
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, Or.inl (j1.symm ▸ l2)⟩
      · exact Or.inr ⟨e1.trans e2, Or.inr ⟨j1.trans j2, le_trans k1 k2⟩⟩⟩
    have hpref_antisymm (p : Pair) : Std.Antisymm (prefRel p) := ⟨fun a b h1 h2 ↦ by
      rcases h1 with h1 | ⟨e1, l1 | ⟨j1, k1⟩⟩ <;> rcases h2 with h2 | ⟨e2, l2 | ⟨j2, k2⟩⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact absurd e2 (ne_of_lt h1)
      · exact absurd e2 (ne_of_lt h1)
      · exact absurd e1 (ne_of_lt h2)
      · exact absurd (lt_trans l1 l2) (lt_irrefl _)
      · exact absurd j2 (ne_of_gt l1)
      · exact absurd e1 (ne_of_lt h2)
      · exact absurd j1 (ne_of_gt l2)
      · exact enumCand.injective (le_antisymm k1 k2)⟩
    have hpref_total (p : Pair) : Std.Total (prefRel p) := ⟨fun a b ↦ by
      rcases lt_trichotomy (candKey p a).1 (candKey p b).1 with h | h | h
      · exact Or.inr (Or.inl h)
      · rcases lt_trichotomy (candKey p a).2 (candKey p b).2 with hj | hj | hj
        · exact Or.inl (Or.inr ⟨h, Or.inl hj⟩)
        · rcases le_total (enumCand a) (enumCand b) with hk | hk
          · exact Or.inl (Or.inr ⟨h, Or.inr ⟨hj, hk⟩⟩)
          · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨hj.symm, hk⟩⟩)
        · exact Or.inr (Or.inr ⟨h.symm, Or.inl hj⟩)
      · exact Or.inl (Or.inl h)⟩
    let sortedCands (p : Pair) : List Cand :=
      have := hpref_trans p
      have := hpref_antisymm p
      have := hpref_total p
      (Finset.univ : Finset Cand).sort (prefRel p)
    let dlU (p : Pair) : List (U → Option Bool) := (sortedCands p).map candTermU
    have hmem_sorted : ∀ (p : Pair) (c₀ : Cand), c₀ ∈ sortedCands p := fun p c₀ ↦ by
      have := hpref_trans p
      have := hpref_antisymm p
      have := hpref_total p
      exact (Finset.mem_sort (prefRel p)).mpr (Finset.mem_univ c₀)
    have hpw_sorted : ∀ p : Pair, (sortedCands p).Pairwise (prefRel p) := fun p ↦ by
      have := hpref_trans p
      have := hpref_antisymm p
      have := hpref_total p
      exact Finset.pairwise_sort (Finset.univ : Finset Cand) (prefRel p)
    have hdl_determines : ∀ (p : Pair) (x y : Fin n → Bool),
        Extends x ρ₀ → Extends y ρ₀ →
        (∀ u : {u // u ∈ D p.1}, x u.1 = p.2 u) →
        (∀ u : {u // u ∈ D p.1}, y u.1 = p.2 u) →
        dlEval (dlU p) (fun u ↦ x u.1) = dlEval (dlU p) (fun u ↦ y u.1) →
        (UHATLayer.standard A B C).eval hn (v x) p.1 =
          (UHATLayer.standard A B C).eval hn (v y) p.1 := by
      intro p x y hx hy hxp hyp hdl
      have hsat_cand : ∀ (z : Fin n → Bool), Extends z ρ₀ →
          ∀ cand : Cand, Extends (fun u : U ↦ z u.1) (candTermU cand) ↔
            ∀ u : {u // u ∈ D cand.1}, z u.1 = cand.2 u := by
        intro z _ cand
        constructor
        · intro h ⟨u, hu⟩
          exact h ⟨u, (dependsOn_iff.mp (hDdep cand.1)).1 hu⟩ (cand.2 ⟨u, hu⟩)
            (by simp [candTermU, hu])
        · intro h ⟨u, hu⟩ b hb
          dsimp only [candTermU] at hb
          split_ifs at hb with huD
          cases hb; exact h ⟨u, huD⟩
      have hex_x : ∃ t ∈ dlU p, Extends (fun u : U ↦ x u.1) t := by
        let c₀ : Cand := ⟨⟨0, hn⟩, fun u ↦ x u.1⟩
        exact ⟨candTermU c₀, List.mem_map.mpr ⟨c₀, hmem_sorted p c₀, rfl⟩,
          (hsat_cand x hx c₀).mpr fun _ ↦ rfl⟩
      obtain ⟨idx, hidx_x⟩ : ∃ idx, dlEval (dlU p) (fun u ↦ x u.1) = some idx := by
        cases h : dlEval (dlU p) (fun u ↦ x u.1) with
        | none =>
          obtain ⟨t, ht, hxt⟩ := hex_x
          exact absurd hxt ((dlEval_eq_none_iff (dlU p) (fun u ↦ x u.1)).mp h t ht)
        | some idx => exact ⟨idx, rfl⟩
      have hidx_y : dlEval (dlU p) (fun u ↦ y u.1) = some idx := hdl.symm.trans hidx_x
      have hlt : idx < (sortedCands p).length := by
        have := ((dlEval_eq_some_iff (dlU p) (fun u ↦ x u.1) idx).mp hidx_x).1
        simpa [dlU] using this
      let cWin : Cand := (sortedCands p)[idx]
      have hwin_prop : ∀ (z : Fin n → Bool), Extends z ρ₀ →
          (∀ u : {u // u ∈ D p.1}, z u.1 = p.2 u) →
          dlEval (dlU p) (fun u ↦ z u.1) = some idx →
          argmaxMin hn (fun j ↦ inner ℝ (A (v z p.1)) (B (v z j))) = cWin.1 ∧
          v z cWin.1 = valAt cWin.1 cWin.2 := by
        intro z hz hzp hdz
        obtain ⟨_, hget, hbefore⟩ := (dlEval_eq_some_iff (dlU p) (fun u ↦ z u.1) idx).mp hdz
        have hzcWin : ∀ u : {u // u ∈ D cWin.1}, z u.1 = cWin.2 u := by
          have : Extends (fun u : U ↦ z u.1) (candTermU cWin) := by
            simpa [dlU, cWin] using hget
          exact (hsat_cand z hz cWin).mp this
        have hvz_win : v z cWin.1 = valAt cWin.1 cWin.2 :=
          (hvalAt_eq cWin.1 z hz).trans (congrArg (valAt cWin.1) (funext hzcWin))
        have hvz_p : v z p.1 = valAt p.1 p.2 :=
          (hvalAt_eq p.1 z hz).trans (congrArg (valAt p.1) (funext hzp))
        refine ⟨?_, hvz_win⟩
        rw [argmaxMin_eq_iff]
        have hall_pref : ∀ j : Fin n, prefRel p cWin ⟨j, fun u ↦ z u.1⟩ := by
          intro j
          let cj : Cand := ⟨j, fun u ↦ z u.1⟩
          change prefRel p cWin cj
          obtain ⟨idx_j, hlt_j, hget_j⟩ := List.mem_iff_getElem.mp (hmem_sorted p cj)
          have hle_idx : idx ≤ idx_j := by
            by_contra hlt'
            have hlt_j_idx : idx_j < idx := by omega
            have hnot := hbefore idx_j hlt_j_idx
            have hsat_j : Extends (fun u : U ↦ z u.1) (candTermU cj) :=
              (hsat_cand z hz cj).mpr fun _ ↦ rfl
            have hget_dl : (dlU p)[idx_j]'(by simpa [dlU] using hlt_j) = candTermU cj := by
              simp [dlU, hget_j]
            rw [hget_dl] at hnot
            exact hnot hsat_j
          rcases eq_or_lt_of_le hle_idx with rfl | hlt_idx
          · rw [← hget_j]
            exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
          · have hrel := List.pairwise_iff_getElem.mp (hpw_sorted p) idx idx_j hlt hlt_j hlt_idx
            rw [← hget_j]
            exact hrel
        refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
        · have hsc_win : inner ℝ (A (v z p.1)) (B (v z cWin.1)) = (candKey p cWin).1 := by
            rw [hvz_p, hvz_win]
          have hsc_j : inner ℝ (A (v z p.1)) (B (v z j)) =
              (candKey p ⟨j, fun u ↦ z u.1⟩).1 := by
            rw [hvz_p, hvalAt_eq j z hz]
          rw [hsc_win, hsc_j]
          rcases hall_pref j with h | ⟨he, _⟩
          · exact le_of_lt h
          · exact le_of_eq he.symm
        · have hsc_win : inner ℝ (A (v z p.1)) (B (v z cWin.1)) = (candKey p cWin).1 := by
            rw [hvz_p, hvz_win]
          have hsc_j : inner ℝ (A (v z p.1)) (B (v z j)) =
              (candKey p ⟨j, fun u ↦ z u.1⟩).1 := by
            rw [hvz_p, hvalAt_eq j z hz]
          rw [hsc_win, hsc_j] at hj
          rcases hall_pref j with h | ⟨_, hltj | ⟨heqj, _⟩⟩
          · exact absurd hj (ne_of_lt h)
          · exact Fin.le_def.mpr (le_of_lt hltj)
          · exact Fin.le_def.mpr (le_of_eq heqj)
      obtain ⟨harg_x, hval_x⟩ := hwin_prop x hx hxp hidx_x
      obtain ⟨harg_y, hval_y⟩ := hwin_prop y hy hyp hidx_y
      simp only [UHATLayer.eval_standard, harg_x, harg_y, hval_x, hval_y]
      have hvxp : v x p.1 = valAt p.1 p.2 :=
        (hvalAt_eq p.1 x hx).trans (congrArg (valAt p.1) (funext hxp))
      have hvyp : v y p.1 = valAt p.1 p.2 :=
        (hvalAt_eq p.1 y hy).trans (congrArg (valAt p.1) (funext hyp))
      rw [hvxp, hvyp]
    let isBadPair (ρU : U → Option Bool) (p : Pair) : Prop :=
      ¬ ∃ S : Finset U, S.card ≤ K ∧ DependsOn ρU (dlEval (dlU p)) S
    have hpair_card : (Fintype.card Pair : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ c := by
      have hnat : Fintype.card Pair ≤ n * 2 ^ c := by
        calc Fintype.card Pair
          _ = ∑ i : Fin n, Fintype.card ({u // u ∈ D i} → Bool) := Fintype.card_sigma
          _ = ∑ i : Fin n, 2 ^ (D i).card := by simp
          _ ≤ ∑ _i : Fin n, 2 ^ c :=
              Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by norm_num) (hDcard i)
          _ = n * 2 ^ c := by simp
      exact_mod_cast hnat
    have hexp_total :
        ∑ ρU : U → Option Bool, pweight ε₁ ρU *
          (((fixedDom ρU).card : ℝ) + (c : ℝ) * ((Finset.univ.filter (isBadPair ρU)).card : ℝ)) ≤
        ε * (n : ℝ) := by
      have hsplit : ∀ ρU : U → Option Bool,
          pweight ε₁ ρU *
            (((fixedDom ρU).card : ℝ) +
              (c : ℝ) * ((Finset.univ.filter (isBadPair ρU)).card : ℝ)) =
          pweight ε₁ ρU * ((fixedDom ρU).card : ℝ) +
          (c : ℝ) * ∑ p : Pair, pweight ε₁ ρU * (if isBadPair ρU p then (1 : ℝ) else 0) := by
        intro ρU
        have hcf : ((Finset.univ.filter (isBadPair ρU)).card : ℝ) =
            ∑ p : Pair, if isBadPair ρU p then (1 : ℝ) else 0 := by simp
        rw [hcf, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, sum_pweight_fixedCard]
      have hU_le : (Fintype.card U : ℝ) ≤ (n : ℝ) := by
        have : Fintype.card U ≤ n := by
          simp only [U, Fintype.card_coe]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        exact_mod_cast this
      have hterm1 : ε₁ * (Fintype.card U : ℝ) ≤ (ε / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hU_le (le_of_lt hε₁0)
      have hterm2 : (c : ℝ) * (∑ p : Pair,
          ∑ ρU : U → Option Bool, pweight ε₁ ρU * (if isBadPair ρU p then (1 : ℝ) else 0)) ≤
          (ε / 2) * (n : ℝ) := by
        have hsum_le : ∑ p : Pair,
            ∑ ρU : U → Option Bool, pweight ε₁ ρU * (if isBadPair ρU p then (1 : ℝ) else 0) ≤
            (Fintype.card Pair : ℝ) * δ := by
          calc _ ≤ ∑ _p : Pair, δ := Finset.sum_le_sum fun p _ ↦ by
                have hif : ∀ ρU : U → Option Bool,
                    (if isBadPair ρU p then (1 : ℝ) else 0) =
                    indZeroOne (∃ S : Finset U, S.card ≤ K ∧ DependsOn ρU (dlEval (dlU p)) S) := by
                  intro ρU
                  by_cases h : ∃ S : Finset U, S.card ≤ K ∧ DependsOn ρU (dlEval (dlU p)) S
                  · rw [indZeroOne_of_true h]; simp [isBadPair, h]
                  · rw [indZeroOne_of_false h]; simp [isBadPair, h]
                simp_rw [hif]
                exact hK (dlU p) (fun t ht ↦ by
                  obtain ⟨cand, _, rfl⟩ := List.mem_map.mp ht
                  exact hcandTermU_card cand)
            _ = (Fintype.card Pair : ℝ) * δ := by simp
        calc (c : ℝ) * _ ≤ (c : ℝ) * ((Fintype.card Pair : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg c)
          _ ≤ ((c + 1 : ℕ) : ℝ) * (((n : ℝ) * (2 : ℝ) ^ c) * δ) := by
              have hc_le : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ c
              exact mul_le_mul hc_le (mul_le_mul_of_nonneg_right hpair_card (le_of_lt hδ))
                (by positivity) (by positivity)
          _ = (ε / 2) * (n : ℝ) := by
              dsimp only [δ]
              field_simp
      linarith
    have hexists_ρU : ∃ ρU : U → Option Bool,
        ((fixedDom ρU).card : ℝ) + (c : ℝ) * ((Finset.univ.filter (isBadPair ρU)).card : ℝ) ≤
        ε * (n : ℝ) := by
      by_contra hall
      push Not at hall
      have hgt : ε * (n : ℝ) <
          ∑ ρU : U → Option Bool, pweight ε₁ ρU *
            (((fixedDom ρU).card : ℝ) +
              (c : ℝ) * ((Finset.univ.filter (isBadPair ρU)).card : ℝ)) := by
        have hpos_wt : ∃ ρU : U → Option Bool, 0 < pweight ε₁ ρU := by
          refine ⟨fun _ ↦ none, ?_⟩
          rw [pweight_eq]
          refine Finset.prod_pos fun _ _ ↦ ?_
          rw [coordWeight_none]
          linarith
        calc ε * (n : ℝ) = ∑ ρU : U → Option Bool, pweight ε₁ ρU * (ε * (n : ℝ)) := by
              rw [← Finset.sum_mul, sum_pweight_eq_one, one_mul]
          _ < ∑ ρU : U → Option Bool, pweight ε₁ ρU *
                (((fixedDom ρU).card : ℝ) +
                  (c : ℝ) * ((Finset.univ.filter (isBadPair ρU)).card : ℝ)) := by
              refine Finset.sum_lt_sum (fun ρU _ ↦
                mul_le_mul_of_nonneg_left (le_of_lt (hall ρU)) (pweight_nonneg hε₁0 hε₁1 ρU)) ?_
              obtain ⟨ρU₀, hρU₀⟩ := hpos_wt
              exact ⟨ρU₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall ρU₀) hρU₀⟩
      linarith
    obtain ⟨ρU, hρU_bound⟩ := hexists_ρU
    let ρ₁ : Fin n → Option Bool := fun u ↦
      if h : u ∈ freeDom ρ₀ then ρU ⟨u, h⟩ else ρ₀ u
    have href₁ : Refines ρ₁ ρ₀ := by
      intro u b hb
      have hnf : u ∉ freeDom ρ₀ := by rw [mem_freeDom, hb]; simp
      simp [ρ₁, hnf, hb]
    have hcard₁ : (fixedDom ρ₁).card = (fixedDom ρ₀).card + (fixedDom ρU).card := by
      have hdisj : Disjoint (fixedDom ρ₀)
          ((fixedDom ρU).map ⟨Subtype.val, Subtype.val_injective⟩) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu2
        obtain ⟨⟨v, hv⟩, _, rfl⟩ := hu2
        have hnone : ρ₀ v = none := mem_freeDom.mp hv
        have hsome := mem_fixedDom.mp hu1
        simp [hnone] at hsome
      have heq : fixedDom ρ₁ =
          fixedDom ρ₀ ∪ (fixedDom ρU).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext u
        simp only [mem_fixedDom, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, ρ₁]
        by_cases hu : u ∈ freeDom ρ₀
        · have hnone : ρ₀ u = none := mem_freeDom.mp hu
          simp only [hu, ↓reduceDIte, hnone, Option.isSome_none, Bool.false_eq_true, false_or]
          constructor
          · intro h; exact ⟨⟨u, hu⟩, h, rfl⟩
          · rintro ⟨⟨v, hv⟩, hv1, rfl⟩; exact hv1
        · simp only [hu, ↓reduceDIte]
          constructor
          · exact Or.inl
          · rintro (h | ⟨⟨v, hv⟩, _, rfl⟩)
            · exact h
            · exact absurd hv hu
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    let badSet : Finset Pair := Finset.univ.filter (isBadPair ρU)
    let liftTerm (t : U → Option Bool) : Fin n → Option Bool := fun u ↦
      if h : u ∈ freeDom ρ₀ then t ⟨u, h⟩ else none
    let dlN (p : Pair) : List (Fin n → Option Bool) := (dlU p).map liftTerm
    have hdlN_eq : ∀ (p : Pair) (x : Fin n → Bool),
        dlEval (dlN p) x = dlEval (dlU p) (fun u ↦ x u.1) := by
      intro p x
      have hgen : ∀ ls : List (U → Option Bool),
          dlEval (ls.map liftTerm) x = dlEval ls (fun u ↦ x u.1) := by
        intro ls
        induction ls with
        | nil => simp [dlEval_nil]
        | cons t ts ihts =>
          have hext : Extends x (liftTerm t) ↔ Extends (fun u : U ↦ x u.1) t := by
            constructor
            · intro h ⟨u, hu⟩ b hb; exact h u b (by simp [liftTerm, hu, hb])
            · intro h u b hb
              dsimp only [liftTerm] at hb
              split_ifs at hb with hu
              exact h ⟨u, hu⟩ b hb
          rw [List.map_cons]
          by_cases hx : Extends (fun u : U ↦ x u.1) t
          · rw [dlEval_cons_of_extends (hext.mpr hx), dlEval_cons_of_extends hx]
          · rw [dlEval_cons_of_not_extends (hext.not.mpr hx), dlEval_cons_of_not_extends hx]
            exact congrArg (Option.map Nat.succ) ihts
      exact hgen (dlU p)
    have hdlN_width : ∀ p : Pair, ∀ t ∈ dlN p, (fixedDom t).card ≤ c := by
      intro p t ht
      obtain ⟨tU, htU, rfl⟩ := List.mem_map.mp ht
      obtain ⟨cand, _, rfl⟩ := List.mem_map.mp htU
      have hcard_eq : (fixedDom (liftTerm (candTermU cand))).card =
          (fixedDom (candTermU cand)).card := by
        refine Finset.card_bij (fun u hu ↦ ⟨u, ?_⟩) (fun u hu ↦ ?_)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨u, hu⟩ hu' ↦ ⟨u, ?_, rfl⟩)
        · rw [mem_fixedDom] at hu
          dsimp only [liftTerm] at hu
          split_ifs at hu with h
          · exact h
          · simp at hu
        · rw [mem_fixedDom] at hu ⊢
          dsimp only [liftTerm] at hu
          split_ifs at hu with h
          · exact hu
          · simp at hu
        · rw [mem_fixedDom] at hu' ⊢
          simp [liftTerm, hu, hu']
      rw [hcard_eq]
      exact hcandTermU_card cand
    have hdlN_cover : ∀ p : Pair, ∀ x : Fin n → Bool, Extends x ρ₁ →
        (∀ u ∈ D p.1, x u = (if h : u ∈ D p.1 then p.2 ⟨u, h⟩ else false)) →
        ∃ t ∈ dlN p, Extends x t := by
      intro p x _ _
      let c₀ : Cand := ⟨⟨0, hn⟩, fun u ↦ x u.1⟩
      refine ⟨liftTerm (candTermU c₀),
        List.mem_map.mpr ⟨candTermU c₀,
          List.mem_map.mpr ⟨c₀, hmem_sorted p c₀, rfl⟩, rfl⟩,
        fun u b hb ↦ ?_⟩
      dsimp only [liftTerm, candTermU] at hb
      split_ifs at hb with h1 h2
      cases hb; rfl
    obtain ⟨ρ, href₂, hcard₂, hpatched⟩ := patch_bad_pairs ρ₁ (fun p : Pair ↦ D p.1)
      (fun p u ↦ if h : u ∈ D p.1 then p.2 ⟨u, h⟩ else false) dlN hdlN_width hdlN_cover badSet
    have hgood_supp : ∀ (p : Pair), ¬ isBadPair ρU p →
        ∃ S : Finset U, S.card ≤ K ∧ DependsOn ρU (dlEval (dlU p)) S := fun p hp ↦ by
      dsimp only [isBadPair] at hp
      push Not at hp
      exact hp
    let Sgood (p : Pair) : Finset (Fin n) :=
      if hp : isBadPair ρU p then ∅
      else ((hgood_supp p hp).choose.map ⟨Subtype.val, Subtype.val_injective⟩) ∩ freeDom ρ
    let D' (i : Fin n) : Finset (Fin n) :=
      (D i ∩ freeDom ρ) ∪ Finset.univ.biUnion fun α : {u // u ∈ D i} → Bool ↦ Sgood ⟨i, α⟩
    refine ⟨ρ, D', href₂.trans href₁, ?_, ?_, ?_⟩
    · have hnat :
          (fixedDom ρ).card ≤ (fixedDom ρ₀).card + (fixedDom ρU).card + badSet.card * c := by
        omega
      have hcast : ((fixedDom ρ).card : ℝ) ≤
          ((fixedDom ρ₀).card : ℝ) +
          (((fixedDom ρU).card : ℝ) + (c : ℝ) * (badSet.card : ℝ)) := by
        have hR : ((fixedDom ρ).card : ℝ) ≤
            ((fixedDom ρ₀).card : ℝ) + ((fixedDom ρU).card : ℝ) +
              (badSet.card : ℝ) * (c : ℝ) := by
          exact_mod_cast hnat
        linarith
      linarith
    · intro i
      have h1 : (D i ∩ freeDom ρ).card ≤ c :=
        (Finset.card_le_card Finset.inter_subset_left).trans (hDcard i)
      have h2 : (Finset.univ.biUnion fun α : {u // u ∈ D i} → Bool ↦ Sgood ⟨i, α⟩).card ≤
          2 ^ c * K := by
        calc _ ≤ ∑ α : {u // u ∈ D i} → Bool, (Sgood ⟨i, α⟩).card := Finset.card_biUnion_le
          _ ≤ ∑ _α : {u // u ∈ D i} → Bool, K := Finset.sum_le_sum fun α _ ↦ by
                dsimp only [Sgood]
                split_ifs with hp
                · simp
                · exact ((Finset.card_le_card Finset.inter_subset_left).trans
                    (by simpa using (hgood_supp ⟨i, α⟩ hp).choose_spec.1))
          _ = 2 ^ (D i).card * K := by simp
          _ ≤ 2 ^ c * K := Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by norm_num) (hDcard i))
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    · intro i
      rw [dependsOn_iff]
      refine ⟨Finset.union_subset Finset.inter_subset_right ?_, fun x y hx hy hxy ↦ ?_⟩
      · refine Finset.biUnion_subset.mpr fun α _ u hu ↦ ?_
        dsimp only [Sgood] at hu
        split_ifs at hu
        · exact absurd hu (Finset.notMem_empty u)
        · exact (Finset.mem_inter.mp hu).2
      · have hxρ₁ : Extends x ρ₁ := hx.of_refines href₂
        have hyρ₁ : Extends y ρ₁ := hy.of_refines href₂
        have hxρ₀ : Extends x ρ₀ := hxρ₁.of_refines href₁
        have hyρ₀ : Extends y ρ₀ := hyρ₁.of_refines href₁
        have hxyD : ∀ u : {u // u ∈ D i}, x u.1 = y u.1 := by
          intro ⟨u, hu⟩
          cases hρu : ρ u with
          | none =>
            exact hxy u (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hu, mem_freeDom.mpr hρu⟩))
          | some b => rw [hx u b hρu, hy u b hρu]
        let p : Pair := ⟨i, fun u ↦ x u.1⟩
        apply hdl_determines p x y hxρ₀ hyρ₀ (fun _ ↦ rfl) (fun u ↦ (hxyD u).symm)
        by_cases hbad : isBadPair ρU p
        · have hpbad : p ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hbad⟩
          have hpat := hpatched p hpbad x y hx hy
            (fun u hu ↦ by simp [p, hu]) (fun u hu ↦ by simp [p, hu, hxyD ⟨u, hu⟩])
          rwa [hdlN_eq, hdlN_eq] at hpat
        · have hspec := dependsOn_iff.mp (hgood_supp p hbad).choose_spec.2
          apply hspec.2 (fun u ↦ x u.1) (fun u ↦ y u.1)
          · intro ⟨u, hu⟩ b hb
            exact hxρ₁ u b (by simp [ρ₁, hu, hb])
          · intro ⟨u, hu⟩ b hb
            exact hyρ₁ u b (by simp [ρ₁, hu, hb])
          · intro u hu
            cases hρu : ρ u.1 with
            | none =>
              have hmem : u.1 ∈ Sgood p := by
                simp only [Sgood, hbad, ↓reduceDIte, Finset.mem_inter, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                exact ⟨⟨u, hu, rfl⟩, mem_freeDom.mpr hρu⟩
              exact hxy u.1 (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hmem⟩))
            | some b => rw [hx u.1 b hρu, hy u.1 b hρu]

/-- **Hahn's Restriction Lemma (2020, `main.tex:632`)**: for every UHAT `T` and `ε ∈ (0, 1)`,
there exists `c : ℕ` such that for every input length `n > 0` and every embedding `f` and
positional encoding `p`, there is a partial assignment fixing at most `ε n` input bits under which
the output vector of `T` at position `0` depends on at most `c` unfixed bits. -/
theorem hahn_uhat_restriction {d e : ℕ} (T : UHAT d e) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℕ, ∀ (n : ℕ) (hn : 0 < n)
      (f : Bool → EuclideanSpace ℝ (Fin d))
      (p : ℕ → ℕ → EuclideanSpace ℝ (Fin d)),
      ∃ (ρ : Fin n → Option Bool) (S : Finset (Fin n)),
        ((Finset.univ.filter fun u ↦ (ρ u).isSome).card : ℝ) ≤ ε * (n : ℝ) ∧
        S.card ≤ c ∧
        ∀ x y : Fin n → Bool,
          (∀ u b, ρ u = some b → x u = b) →
          (∀ u b, ρ u = some b → y u = b) →
          (∀ u ∈ S, x u = y u) →
          T.eval hn (fun i ↦ f (x i) + p i.val n) ⟨0, hn⟩ =
            T.eval hn (fun i ↦ f (y i) + p i.val n) ⟨0, hn⟩ := by
  suffices hstrong : ∀ {d₁ e₁ : ℕ} (T₁ : UHAT d₁ e₁) {ε₁ : ℝ}, 0 < ε₁ → ε₁ < 1 →
      ∀ (c₀ : ℕ), ∃ c : ℕ, ∀ (n : ℕ) (hn : 0 < n)
        (v : (Fin n → Bool) → Fin n → EuclideanSpace ℝ (Fin d₁))
        (ρ₀ : Fin n → Option Bool) (D₀ : Fin n → Finset (Fin n)),
        (∀ j, (D₀ j).card ≤ c₀) →
        (∀ j, DependsOn ρ₀ (fun x ↦ v x j) (D₀ j)) →
        ∃ (ρ : Fin n → Option Bool) (D : Fin n → Finset (Fin n)),
          Refines ρ ρ₀ ∧
          ((fixedDom ρ).card : ℝ) ≤ ((fixedDom ρ₀).card : ℝ) + ε₁ * (n : ℝ) ∧
          (∀ i, (D i).card ≤ c) ∧
          (∀ i, DependsOn ρ (fun x ↦ T₁.eval hn (v x) i) (D i)) by
    obtain ⟨c, hc⟩ := hstrong T hε0 hε1 1
    refine ⟨c, fun n hn f p ↦ ?_⟩
    let ρ₀ : Fin n → Option Bool := fun _ ↦ none
    let D₀ : Fin n → Finset (Fin n) := fun i ↦ {i}
    have hD₀_card : ∀ j, (D₀ j).card ≤ 1 := fun j ↦ by simp [D₀]
    have hD₀_dep : ∀ j, DependsOn ρ₀ (fun x ↦ f (x j) + p j.val n) (D₀ j) := fun j ↦ by
      rw [dependsOn_iff]
      refine ⟨fun u _ ↦ mem_freeDom.mpr rfl, fun x y _ _ hxy ↦ ?_⟩
      rw [hxy j (Finset.mem_singleton_self j)]
    obtain ⟨ρ, D, _, hcard, hDc, hDdep⟩ :=
      hc n hn (fun x i ↦ f (x i) + p i.val n) ρ₀ D₀ hD₀_card hD₀_dep
    have hρ₀_empty : (fixedDom ρ₀).card = 0 := by
      dsimp only [ρ₀]
      rw [fixedDom_const_none, Finset.card_empty]
    rw [hρ₀_empty, Nat.cast_zero, zero_add] at hcard
    exact ⟨ρ, D ⟨0, hn⟩, hcard, hDc ⟨0, hn⟩,
      fun x y hx hy hxy ↦ (dependsOn_iff.mp (hDdep ⟨0, hn⟩)).2 x y hx hy hxy⟩
  intro d₁ e₁ T₁
  induction T₁ with
  | nil =>
    intro ε₁ hε₁0 _ c₀
    refine ⟨c₀, fun n hn v ρ₀ D₀ hDc hDd ↦ ⟨ρ₀, D₀, Refines.refl ρ₀,
      by linarith [show 0 ≤ ε₁ * (n : ℝ) by positivity], hDc, fun i ↦ ?_⟩⟩
    simpa [UHAT.eval_nil] using hDd i
  | cons L rest ih =>
    intro ε₁ hε₁0 hε₁1 c₀
    have hhalf0 : 0 < ε₁ / 2 := by positivity
    have hhalf1 : ε₁ / 2 < 1 := by linarith
    obtain ⟨c₁, hc₁⟩ := hahn_layer_step (d := _) (e := _) c₀ hhalf0 hhalf1
    obtain ⟨c₂, hc₂⟩ := ih hhalf0 hhalf1 c₁
    refine ⟨c₂, fun n hn v ρ₀ D₀ hD₀c hD₀d ↦ ?_⟩
    obtain ⟨ρ₁, D₁, href₁, hcard₁, hD₁c, hD₁d⟩ := hc₁ n hn L v ρ₀ D₀ hD₀c hD₀d
    obtain ⟨ρ₂, D₂, href₂, hcard₂, hD₂c, hD₂d⟩ :=
      hc₂ n hn (fun x ↦ L.eval hn (v x)) ρ₁ D₁ hD₁c hD₁d
    refine ⟨ρ₂, D₂, href₂.trans href₁, by linarith, hD₂c, fun i ↦ ?_⟩
    simpa [UHAT.eval_cons] using hD₂d i

/-! ### Proposition 1 (`\label{notac0}`, `main.tex:302-304`) -/

/-- **Proposition 1 (`\label{notac0}`, `main.tex:302-304`)**: No UHAT accepts any language
satisfying the approximate majority promise (`IsApproxMajority L`). -/
theorem not_uhat_accepts_approxMajority {L : _root_.Language Bool} (hL : IsApproxMajority L) :
    ¬ IsUHATLanguage L := by
  rw [isApproxMajority_iff] at hL
  rw [isUHATLanguage_iff]
  rintro ⟨d, e, T, hacc⟩
  rw [UHAT.accepts_iff] at hacc
  obtain ⟨f, p, t, hacc⟩ := hacc
  obtain ⟨c, hc⟩ := hahn_uhat_restriction T (ε := 1 / 10) (by norm_num) (by norm_num)
  let n : ℕ := 5 * c + 10
  have hn : 0 < n := by omega
  obtain ⟨ρ, S, hfix_card, hS_card, hdep⟩ := hc n hn f p
  let x₀ : Fin n → Bool := fun u ↦
    match ρ u with
    | some b => b
    | none => false
  let x₁ : Fin n → Bool := fun u ↦
    match ρ u with
    | some b => b
    | none => if u ∈ S then false else true
  have hx₀_ext : ∀ u b, ρ u = some b → x₀ u = b := fun u b hb ↦ by simp [x₀, hb]
  have hx₁_ext : ∀ u b, ρ u = some b → x₁ u = b := fun u b hb ↦ by simp [x₁, hb]
  have hagree : ∀ u ∈ S, x₀ u = x₁ u := by
    intro u hu
    cases h : ρ u <;> simp [x₀, x₁, h, hu]
  have heq_out : T.eval hn (fun i ↦ f (x₀ i) + p i.val n) ⟨0, hn⟩ =
      T.eval hn (fun i ↦ f (x₁ i) + p i.val n) ⟨0, hn⟩ :=
    hdep x₀ x₁ hx₀_ext hx₁_ext hagree
  let w₀ : List Bool := List.ofFn x₀
  let w₁ : List Bool := List.ofFn x₁
  have hw₀_ne : w₀ ≠ [] := by simp [w₀, n]
  have hw₁_ne : w₁ ≠ [] := by simp [w₁, n]
  have hfixed_le_nat : (Finset.univ.filter fun u : Fin n ↦ (ρ u).isSome).card * 10 ≤ n := by
    have : ((Finset.univ.filter fun u : Fin n ↦ (ρ u).isSome).card : ℝ) * 10 ≤ (n : ℝ) := by
      linarith
    exact_mod_cast this
  have hw₀_count : 3 * w₀.count true ≤ w₀.length := by
    have hcnt : w₀.count true ≤ (Finset.univ.filter fun u : Fin n ↦ (ρ u).isSome).card := by
      rw [show w₀ = List.ofFn x₀ from rfl, List.count_ofFn]
      refine Finset.card_le_card fun u hu ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀] at hu ⊢
      cases h : ρ u <;> simp_all
    have hlen : w₀.length = n := List.length_ofFn
    omega
  have hw₁_count : 2 * w₁.length ≤ 3 * w₁.count true := by
    have hcnt_false : (Finset.univ.filter fun u : Fin n ↦ ¬ (x₁ u = true)).card ≤
        (Finset.univ.filter fun u : Fin n ↦ (ρ u).isSome).card + S.card := by
      calc (Finset.univ.filter fun u : Fin n ↦ ¬ (x₁ u = true)).card
        _ ≤ ((Finset.univ.filter fun u : Fin n ↦ (ρ u).isSome) ∪ S).card := by
            refine Finset.card_le_card fun u hu ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              x₁] at hu ⊢
            cases h : ρ u with
            | some b => exact Or.inl (by simp)
            | none =>
              simp only [h] at hu
              by_cases huS : u ∈ S
              · exact Or.inr huS
              · simp [huS] at hu
        _ ≤ _ := Finset.card_union_le _ _
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun u ↦ x₁ u = true)
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    have hcnt : w₁.count true = (Finset.univ.filter fun u : Fin n ↦ x₁ u = true).card := by
      rw [show w₁ = List.ofFn x₁ from rfl, List.count_ofFn]
    have hlen : w₁.length = n := List.length_ofFn
    omega
  have hw₀_notMem : w₀ ∉ L := (hL w₀ hw₀_ne).2 hw₀_count
  have hw₁_mem : w₁ ∈ L := (hL w₁ hw₁_ne).1 hw₁_count
  have hneg : T.evalWord f p t w₀ hw₀_ne < 0 := (hacc w₀ hw₀_ne).2 hw₀_notMem
  have hpos : 0 < T.evalWord f p t w₁ hw₁_ne := (hacc w₁ hw₁_ne).1 hw₁_mem
  have hev_congr : ∀ {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ = m₂)
      (v₁ : Fin m₁ → EuclideanSpace ℝ (Fin d)) (v₂ : Fin m₂ → EuclideanSpace ℝ (Fin d)),
      (∀ (i : ℕ) (h1 : i < m₁) (h2 : i < m₂), v₁ ⟨i, h1⟩ = v₂ ⟨i, h2⟩) →
      T.eval hm₁ v₁ ⟨0, hm₁⟩ = T.eval hm₂ v₂ ⟨0, hm₂⟩ := by
    intro m₁ m₂ hm₁ hm₂ hm v₁ v₂ hv
    subst hm
    congr 1
    funext i
    exact hv i.val i.isLt i.isLt
  have hsame : T.evalWord f p t w₀ hw₀_ne = T.evalWord f p t w₁ hw₁_ne := by
    simp only [UHAT.evalWord_eq]
    have hlen₀ : w₀.length = n := List.length_ofFn
    have hlen₁ : w₁.length = n := List.length_ofFn
    have hev₀ : T.eval (List.length_pos_of_ne_nil hw₀_ne)
        (fun i : Fin w₀.length ↦ f w₀[i] + p i.val w₀.length)
        ⟨0, List.length_pos_of_ne_nil hw₀_ne⟩ =
        T.eval hn (fun i : Fin n ↦ f (x₀ i) + p i.val n) ⟨0, hn⟩ :=
      hev_congr _ hn hlen₀ _ _ fun i h1 h2 ↦
        congrArg₂ (· + ·) (congrArg f (List.getElem_ofFn h1)) (congrArg (p i) hlen₀)
    have hev₁ : T.eval (List.length_pos_of_ne_nil hw₁_ne)
        (fun i : Fin w₁.length ↦ f w₁[i] + p i.val w₁.length)
        ⟨0, List.length_pos_of_ne_nil hw₁_ne⟩ =
        T.eval hn (fun i : Fin n ↦ f (x₁ i) + p i.val n) ⟨0, hn⟩ :=
      hev_congr _ hn hlen₁ _ _ fun i h1 h2 ↦
        congrArg₂ (· + ·) (congrArg f (List.getElem_ofFn h1)) (congrArg (p i) hlen₁)
    rw [hev₀, hev₁, heq_out]
  linarith

/-- **Separation `UHAT ⊊ AC^0` (Section 3.1, Proposition 1, `main.tex:294-304`)**: There exists a
binary language `L ⊆ {0, 1}^+` belonging to `AC^0` (an approximate majority language) that is not
accepted by any UHAT. -/
theorem exists_ac0_not_uhat :
    ∃ L : _root_.Language Bool,
      ([] ∉ L) ∧ L ∈ AC0 ∧ InAC0 L ∧ IsApproxMajority L ∧ ¬ IsUHATLanguage L := by
  obtain ⟨L, hnil, hAC0, hAM⟩ := exists_ac0_approxMajority
  exact ⟨L, hnil, hAC0, inAC0_of_mem_AC0 hAC0, hAM, not_uhat_accepts_approxMajority hAM⟩

end Papers.arxiv_2310_03817
