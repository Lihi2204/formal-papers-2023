module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.RPCTLStarHardnessSem
public import Papers.arxiv_2306_05806.RPCTLStarHardnessPoly
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `PSPACE`-Hardness and `PSPACE`-Completeness of `PCTL*(◇,□)` and `rPCTL*` (Theorem 3)

Combines the path-level reduction semantics (`RPCTLStarHardnessSem`), the polynomial-time
computability certificate (`RPCTLStarHardnessPoly`), and the `PSPACE` upper bounds
(`RPCTLStarPSpace`) to prove `PSPACE`-completeness of `PCTL*(◇,□)` and `rPCTL*` model checking
(**Theorem 3**, `main.tex:632-634`).

## Main results

* `Papers.arxiv_2306_05806.hardDAGNonempty_spec`
* `Papers.arxiv_2306_05806.hwordToPCTLStar_mem_iff`
* `Papers.arxiv_2306_05806.pctlStarModelChecking_pspaceHard`
* `Papers.arxiv_2306_05806.rpctlStarModelChecking_pspaceHard`
* `Papers.arxiv_2306_05806.pctlStarModelChecking_pspaceComplete`
* `Papers.arxiv_2306_05806.rpctlStarModelChecking_pspaceComplete` (**Theorem 3**)
-/

public section

namespace Papers.arxiv_2306_05806

open Cslib.Complexity Cslib.Complexity.NCL
open scoped Papers.arxiv_2306_05806

/-! ### Soundness and Completeness of `hardDAG` against `HWord.language` -/

/-- Main validity, implication-freeness, and semantic equivalence of `hardDAGNonempty`. -/
theorem hardDAGNonempty_spec (q : ℕ) (H : Digraph (Fin q))
    (adj : ℕ → ℕ → Bool)
    (hadj : ∀ a b : Fin q, adj a.1 b.1 = true ↔ H.Adj a b)
    (s t : List (Fin q)) (hm : 0 < s.length) (hlen : s.length = t.length) :
    let D := hardDAGNonempty q adj (s.map Fin.val) (t.map Fin.val)
    let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
    D.Valid (q + 2) ∧ D.toFormula.ImplicationFree ∧
    (D.toFormula.Sat M (⟨q, by omega⟩ : Fin (q + 2)) ↔
      HWord.Instance.mk s t ∈ HWord.language H) := by
  let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
  set m := s.length
  set B := m + 1
  set sN := s.map Fin.val
  set tN := t.map Fin.val
  have hsN_len : sN.length = m := by simp [sN, m]
  have htN_len : tN.length = m := by simp [tN, m, hlen]
  have hsN_lt : ∀ j < sN.length, sN.getD j 0 < q := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]
    simp only [sN, List.getElem_map]
    exact (s[j]'(by omega)).2
  have htN_lt : ∀ j < sN.length, tN.getD j 0 < q := fun j hj => by
    have hj' : j < tN.length := by omega
    rw [List.getD_eq_getElem _ _ hj']
    simp only [tN, List.getElem_map]
    exact (t[j]'(by omega)).2
  obtain ⟨hD_valid, hD_imp, hpath_iff⟩ :=
    hardDAGNonempty_path_iff q adj sN tN (by omega) (by omega) hsN_lt htN_lt
  refine ⟨hD_valid, hD_imp, ?_⟩
  rw [hpath_iff]
  let sVec : Fin m → Fin q := s.get
  let tVec : Fin m → Fin q := fun j => t[j.1]'(by omega)
  have htVec_ofFn : List.ofFn tVec = t := by
    apply List.ext_getElem (by simp [m, hlen])
    intro j hj _
    simp [tVec]
  have hlang_iff : HWord.Instance.mk s t ∈ HWord.language H ↔
      HWord.Legal H sVec ∧ HWord.Reachable H sVec tVec := by
    simp only [HWord.language, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hleg, hreach⟩
      have hveq : v = tVec := List.ofFn_inj.mp (hv.trans htVec_ofFn.symm)
      subst hveq
      exact ⟨hleg, hreach⟩
    · rintro ⟨hleg, hreach⟩
      exact ⟨tVec, htVec_ofFn, hleg, hreach⟩
  rw [hlang_iff]
  have hsN_lt' : ∀ j < m, sN.getD j 0 < q := fun j hj => hsN_lt j (by omega)
  constructor
  · -- Soundness: valid path satisfying the six clauses decodes into a legal HWord reconfiguration.
    rintro ⟨π, hval, ⟨T, hT⟩, ⟨hπ0, hπB, hstart⟩, hC3, hC4, hC5,
      ⟨u₀, hu₀, hu₀B, hu₀B1, htarg⟩⟩
    simp only [hsN_len] at hπB hstart hC3 hC4 hC5 hu₀B hu₀B1 htarg
    have hdone_abs : ∀ t₀ t₁, (π t₀).1 = q + 1 → t₀ ≤ t₁ → (π t₁).1 = q + 1 :=
      fun t₀ t₁ h0 hle =>
        congrArg Fin.val (hardDTMC_valid_done_absorbing q hval (Fin.ext h0) t₁ hle)
    have hex_stop : ∃ r : ℕ, (π (r * B)).1 = q ∧ (π (r * B + 1)).1 = q + 1 := by
      have hblk : ∀ k : ℕ, (∀ j < k, (π (j * B + 1)).1 ≠ q + 1) → (π (k * B)).1 = q := by
        intro k
        induction k with
        | zero => intro _; simpa using hπ0
        | succ k ih =>
          intro hno
          have hk := ih (fun j hj => hno j (by omega))
          have hne := hno k (by omega)
          rcases hC3 (k * B) hk with hdone | ⟨hnext, _⟩
          · exact False.elim (hne hdone)
          · simpa [Nat.succ_mul] using hnext
      by_contra hno
      push Not at hno
      have hall_ne : ∀ k : ℕ, (π (k * B + 1)).1 ≠ q + 1 := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          have hk := hblk k ih
          exact hno k hk
      have hT_hash : (π ((T + 1) * B)).1 = q := hblk (T + 1) (fun j _ => hall_ne j)
      have hT_done : (π ((T + 1) * B)).1 = q + 1 :=
        hdone_abs T _ hT (by dsimp only [B]; nlinarith)
      omega
    classical
    let r := Nat.find hex_stop
    have hr_spec : (π (r * B)).1 = q ∧ (π (r * B + 1)).1 = q + 1 := Nat.find_spec hex_stop
    have hr_min : ∀ k < r, ¬ ((π (k * B)).1 = q ∧ (π (k * B + 1)).1 = q + 1) :=
      fun k hk => Nat.find_min hex_stop hk
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have h1 := hr_spec.2
      rw [hr0, zero_mul, zero_add] at h1
      have h1' := hstart 0 hm
      simp only [zero_add] at h1'
      have hlt := hsN_lt' 0 hm
      omega
    have hblk_ok : ∀ k < r, (π (k * B)).1 = q ∧ (π (k * B + 1)).1 ≠ q + 1 ∧
        (π ((k + 1) * B)).1 = q ∧ ∀ j < m, (π (k * B + j + 1)).1 < q := by
      intro k hk
      induction k with
      | zero =>
        have h01 : (π (0 * B + 1)).1 ≠ q + 1 := by
          have h1' := hstart 0 hm
          have hlt := hsN_lt' 0 hm
          simp only [zero_mul, zero_add] at h1' ⊢
          omega
        refine ⟨by simpa using hπ0, h01, by simpa using hπB, fun j hj => ?_⟩
        have hj' := hstart j hj
        have hlt := hsN_lt' j hj
        simp only [zero_mul, zero_add]
        omega
      | succ k ih =>
        have hprev := ih (by omega)
        have hhash : (π ((k + 1) * B)).1 = q := hprev.2.2.1
        have hne : (π ((k + 1) * B + 1)).1 ≠ q + 1 :=
          fun hd => hr_min (k + 1) hk ⟨hhash, hd⟩
        rcases hC3 ((k + 1) * B) hhash with hd | ⟨hnext, hlet⟩
        · exact False.elim (hne hd)
        · exact ⟨hhash, hne, by simpa [Nat.succ_mul] using hnext, hlet⟩
    let w : ∀ k < r, Fin m → Fin q := fun k hk j =>
      ⟨(π (k * B + j.1 + 1)).1, (hblk_ok k hk).2.2.2 j.1 j.2⟩
    have hw_legal : ∀ k (hk : k < r), HWord.Legal H (w k hk) := by
      intro k hk i j hij
      have hbl := hblk_ok k hk
      rcases hC4 (k * B) hbl.1 with hd | hedge
      · exact False.elim (hbl.2.1 hd)
      · have hi_lt : i.1 < m - 1 := by omega
        obtain ⟨a, ha, b, hb, hadj_ab, h1, h2⟩ := hedge i.1 hi_lt
        have hwa : w k hk i = ⟨a, ha⟩ := Fin.ext h1
        have hwb : w k hk j = ⟨b, hb⟩ := by
          apply Fin.ext
          have hj_eq : k * B + j.1 + 1 = k * B + i.1 + 2 := by omega
          simpa [w, hj_eq] using h2
        rw [hwa, hwb]
        exact (hadj ⟨a, ha⟩ ⟨b, hb⟩).mp hadj_ab
    have hw0_eq : w 0 hr_pos = sVec := by
      funext j
      apply Fin.ext
      have hst := hstart j.1 j.2
      simp only [w, sVec, zero_mul, zero_add]
      rw [hst, List.getD_eq_getElem _ _ (by omega)]
      simp [sN]
    have hw_reach : ∀ k (hk : k < r), HWord.Reachable H sVec (w k hk) := by
      intro k hk
      induction k with
      | zero => rw [hw0_eq]
      | succ k ih =>
        have hk' : k < r := by omega
        have hprev := ih hk'
        have hbk := hblk_ok k hk'
        have hbk1 := hblk_ok (k + 1) hk
        rcases hC5 (k * B) hbk.1 with hd1 | hd2 | ⟨i, him, hsame⟩
        · exact False.elim (hbk.2.1 hd1)
        · have : k * B + (m + 1) + 1 = (k + 1) * B + 1 := by dsimp [B]; ring
          rw [this] at hd2
          exact False.elim (hbk1.2.1 hd2)
        · have hstep := HWord.reachable_of_eq_off (hw_legal k hk') (hw_legal (k + 1) hk)
            ⟨i, him⟩ fun j hji => by
              apply Fin.ext
              have hjne : j.1 ≠ i := fun h => hji (Fin.ext h)
              have hsj := (hsame j.1 j.2 hjne).2
              have hrew : k * B + (m + 1) + j.1 + 1 = (k + 1) * B + j.1 + 1 := by dsimp [B]; ring
              simpa [w, hrew] using hsj
          exact hprev.trans hstep
    have hu₀B_eq : u₀ + B = r * B := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let k := (u₀ + B) / B
        let rem := (u₀ + B) % B
        have hk_lt : k < r := Nat.div_lt_of_lt_mul (mul_comm r B ▸ hlt)
        have hrem_lt : rem < B := Nat.mod_lt _ (by omega)
        have hdm : u₀ + B = k * B + rem := by
          have := Nat.div_add_mod (u₀ + B) B; rw [mul_comm] at this; exact this.symm
        by_cases hrem0 : rem = 0
        · have h1 := (hblk_ok k hk_lt).2.1
          rw [hdm, hrem0, add_zero] at hu₀B1
          exact h1 hu₀B1
        · have hlet := (hblk_ok k hk_lt).2.2.2 (rem - 1) (by omega)
          have hrew : k * B + (rem - 1) + 1 = u₀ + B := by omega
          rw [hrew, hu₀B] at hlet
          omega
      · have hdone_uB : (π (u₀ + B)).1 = q + 1 :=
          hdone_abs (r * B + 1) (u₀ + B) hr_spec.2 (by omega)
        dsimp only [B] at hdone_uB
        omega
    have hu₀_eq : u₀ = (r - 1) * B := by
      have : r * B = (r - 1) * B + B := by
        have : r = (r - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      omega
    have hwt_eq : w (r - 1) (by omega) = tVec := by
      funext j
      apply Fin.ext
      have ht := htarg j.1 j.2
      rw [hu₀_eq] at ht
      simp only [w, tVec]
      rw [ht, List.getD_eq_getElem _ _ (by omega)]
      simp [tN]
    refine ⟨hw0_eq ▸ hw_legal 0 hr_pos, hwt_eq ▸ hw_reach (r - 1) (by omega)⟩
  · -- Completeness: legal HWord reconfiguration lifts to a valid path satisfying all six clauses.
    rintro ⟨hleg, hreach⟩
    have hex_seq : ∃ (L : ℕ) (W : Fin (L + 1) → Fin m → Fin q),
        W 0 = sVec ∧ W (Fin.last L) = tVec ∧
        (∀ k : Fin (L + 1), HWord.Legal H (W k)) ∧
        (∀ k : Fin L, HWord.Step H (W k.castSucc) (W k.succ)) := by
      suffices ∀ v : Fin m → Fin q, HWord.Reachable H sVec v →
          ∃ (L : ℕ) (W : Fin (L + 1) → Fin m → Fin q),
            W 0 = sVec ∧ W (Fin.last L) = v ∧
            (∀ k : Fin (L + 1), HWord.Legal H (W k)) ∧
            (∀ k : Fin L, HWord.Step H (W k.castSucc) (W k.succ)) from this tVec hreach
      intro v hv
      induction hv with
      | refl => exact ⟨0, fun _ => sVec, rfl, rfl, fun _ => hleg, fun k => Fin.elim0 k⟩
      | @tail b c _ hbc ih =>
        obtain ⟨L, W, h0, hL, hlegs, hsteps⟩ := ih
        refine ⟨L + 1, Fin.snoc W c, by simp [h0], by simp, fun k => ?_, fun k => ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) k
          · simpa using hbc.2.1
          · simpa using hlegs j
        · refine Fin.lastCases ?_ (fun j => ?_) k
          · simp [Fin.snoc_castSucc, Fin.snoc_last, hL, hbc]
          · simpa [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hsteps j
    obtain ⟨L, W, hW0, hWL, hWleg, hWstep⟩ := hex_seq
    let π : ℕ → Fin (q + 2) := fun n =>
      if h : n < (L + 1) * B then
        if hr : n % B = 0 then ⟨q, by omega⟩
        else ⟨(W ⟨n / B, Nat.div_lt_of_lt_mul (mul_comm (L + 1) B ▸ h)⟩
          ⟨n % B - 1, by have := Nat.mod_lt n (show 0 < B by omega); omega⟩).1,
          lt_trans (W _ _).2 (by omega)⟩
      else if n = (L + 1) * B then ⟨q, by omega⟩
      else ⟨q + 1, by omega⟩
    have hπ_hash : ∀ k ≤ L + 1, (π (k * B)).1 = q := by
      intro k hk
      by_cases hlt : k < L + 1
      · have hkb : k * B < (L + 1) * B := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        simp [π, hkb]
      · have hkeq : k = L + 1 := by omega
        subst hkeq; simp [π]
    have hπ_let : ∀ k (hk : k ≤ L) (j : ℕ) (hj : j < m),
        (π (k * B + j + 1)).1 = (W ⟨k, by omega⟩ ⟨j, hj⟩).1 := by
      intro k hk j hj
      have hlt : k * B + j + 1 < (L + 1) * B := by dsimp only [B]; nlinarith
      have hmod : (k * B + j + 1) % B = j + 1 := by
        rw [Nat.add_assoc, Nat.mul_comm k B, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (k * B + j + 1) / B = k := by
        rw [Nat.add_assoc, Nat.mul_comm k B, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hne : (k * B + j + 1) % B ≠ 0 := by omega
      simp only [π, hlt, hne, ↓reduceDIte]
      have hk_fin :
          (⟨(k * B + j + 1) / B, Nat.div_lt_of_lt_mul (mul_comm (L + 1) B ▸ hlt)⟩ : Fin (L + 1)) =
            ⟨k, by omega⟩ := Fin.ext hdiv
      have hj_fin :
          (⟨(k * B + j + 1) % B - 1,
            by have := Nat.mod_lt (k * B + j + 1) (show 0 < B by omega); omega⟩ : Fin m) =
            ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
      rw [hk_fin, hj_fin]
    have hπ_done : ∀ n, (L + 1) * B < n → (π n).1 = q + 1 := by
      intro n hn
      have h1 : ¬ n < (L + 1) * B := by omega
      have h2 : n ≠ (L + 1) * B := by omega
      simp [π, h1, h2]
    have hπ_hash_iff : ∀ u, (π u).1 = q → ∃ k ≤ L + 1, u = k * B := by
      intro u hu
      by_cases hlt : u < (L + 1) * B
      · by_cases hmod : u % B = 0
        · refine ⟨u / B, (Nat.div_lt_of_lt_mul (mul_comm (L + 1) B ▸ hlt)).le, ?_⟩
          have := Nat.div_add_mod u B; rw [hmod, add_zero, mul_comm] at this; exact this.symm
        · simp only [π, hlt, hmod, ↓reduceDIte] at hu
          exact False.elim (ne_of_lt (W _ _).2 hu)
      · by_cases heq : u = (L + 1) * B
        · exact ⟨L + 1, le_rfl, heq⟩
        · have := hπ_done u (by omega); omega
    have hval_π : π ∈ M.ValidPaths (⟨q, by omega⟩ : Fin (q + 2)) := by
      refine ⟨Fin.ext (by simpa using hπ_hash 0 (by omega)), fun n => ?_⟩
      by_cases hn : n ≤ (L + 1) * B
      · have hlt : (π n).1 < q + 1 := by
          by_cases hlt1 : n < (L + 1) * B
          · simp only [π, hlt1, ↓reduceDIte]
            split_ifs
            · exact Nat.lt_succ_self q
            · exact lt_trans (W _ _).2 (by omega)
          · have heq : n = (L + 1) * B := by omega
            subst heq; simp [π]
        rw [hardDTMC_trans_of_lt q (π n) (π (n + 1)) hlt]
        positivity
      · have h1 : π n = (⟨q + 1, by omega⟩ : Fin (q + 2)) := Fin.ext (hπ_done n (by omega))
        have h2 : (π (n + 1)).1 = q + 1 := hπ_done (n + 1) (by omega)
        rw [h1, hardDTMC_trans_done, ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        norm_num
    refine ⟨π, hval_π, ?_⟩
    simp only [hsN_len]
    refine ⟨⟨(L + 1) * B + 1, hπ_done _ (by omega)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simpa using hπ_hash 0 (by omega), by simpa using hπ_hash 1 (by omega),
        fun j hj => ?_⟩
      have h := hπ_let 0 (Nat.zero_le L) j hj
      rw [zero_mul, zero_add] at h
      rw [h, show (⟨0, by omega⟩ : Fin (L + 1)) = 0 from rfl, hW0]
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [sVec, sN]
    · intro u hu
      obtain ⟨k, hk, rfl⟩ := hπ_hash_iff u hu
      by_cases hkeq : k = L + 1
      · subst hkeq; exact Or.inl (hπ_done _ (by omega))
      · right
        refine ⟨by simpa [Nat.succ_mul] using hπ_hash (k + 1) (by omega), fun j hj => ?_⟩
        rw [hπ_let k (by omega) j hj]
        exact (W ⟨k, by omega⟩ ⟨j, hj⟩).2
    · intro u hu
      obtain ⟨k, hk, rfl⟩ := hπ_hash_iff u hu
      by_cases hkeq : k = L + 1
      · subst hkeq; exact Or.inl (hπ_done _ (by omega))
      · right
        intro j hj
        have hleg_k := hWleg ⟨k, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, by omega⟩ rfl
        refine ⟨(W ⟨k, by omega⟩ ⟨j, by omega⟩).1, (W _ _).2,
          (W ⟨k, by omega⟩ ⟨j + 1, by omega⟩).1, (W _ _).2,
          (hadj _ _).mpr hleg_k, hπ_let k (by omega) j (by omega), ?_⟩
        have hrew : k * B + j + 2 = k * B + (j + 1) + 1 := by omega
        rw [hrew]
        exact hπ_let k (by omega) (j + 1) (by omega)
    · intro u hu
      obtain ⟨k, hk, rfl⟩ := hπ_hash_iff u hu
      by_cases hkeq : k = L + 1
      · subst hkeq; exact Or.inl (hπ_done _ (by omega))
      · by_cases hkL : k = L
        · subst k; right; left
          have hgt : (L + 1) * B < L * B + (m + 1) + 1 := by dsimp only [B]; nlinarith
          exact hπ_done _ hgt
        · right; right
          obtain ⟨_, _, i, _, heq_off⟩ := hWstep ⟨k, by omega⟩
          refine ⟨i.1, i.2, fun j hjm hji => ?_⟩
          have h1 := hπ_let k (by omega) j hjm
          have h2 := hπ_let (k + 1) (by omega) j hjm
          have hrew : k * B + (m + 1) + j + 1 = (k + 1) * B + j + 1 := by dsimp [B]; ring
          rw [hrew, h1, h2]
          exact ⟨(W _ _).2,
            congrArg Fin.val (heq_off ⟨j, hjm⟩ fun h => hji (congrArg Fin.val h))⟩
    · refine ⟨L * B, hπ_hash L (by omega), by simpa [Nat.succ_mul] using hπ_hash (L + 1) le_rfl,
        hπ_done _ (by dsimp only [B]; nlinarith), fun j hj => ?_⟩
      rw [hπ_let L le_rfl j hj]
      have hlast : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
      rw [hlast, hWL, List.getD_eq_getElem _ _ (by omega)]
      simp [tVec, tN]

/-- Semantic equivalence of the full reductions `hwordToPCTLStar` and `hwordToRPCTLStar`. -/
theorem hwordToPCTLStar_mem_iff (q : ℕ) (H : Digraph (Fin q))
    (adj : ℕ → ℕ → Bool)
    (hadj : ∀ a b : Fin q, adj a.1 b.1 = true ↔ H.Adj a b)
    (x : HWord.Instance q) :
    (x ∈ HWord.language H ↔ hwordToPCTLStar q adj x ∈ pctlStarModelChecking) ∧
    (x ∈ HWord.language H ↔ hwordToRPCTLStar q adj x ∈ rPCTLStarModelChecking) := by
  let M := (hardDTMC q).toNatDTMC (hardDTMC_valid q)
  let s₀ : Fin (hardDTMC q).numStates := ⟨q, by simp⟩
  have hcheck : ∀ D : PCTLStarDAG, D.Valid (q + 2) → D.toFormula.ImplicationFree →
      (D.toFormula.Sat M s₀ ↔ TruthVal.v1111 ≤ D.toFormula.rEval M s₀) := fun D _ himp => by
    rw [TruthVal.v1111_le_iff]
    exact D.toFormula.sat_iff_rEval_eq_top M himp s₀
  have hmain : (hardDAG q adj x).Valid (q + 2) ∧ (hardDAG q adj x).toFormula.ImplicationFree ∧
      ((hardDAG q adj x).toFormula.Sat M s₀ ↔ x ∈ HWord.language H) := by
    by_cases hlen : x.source.length ≠ x.target.length
    · have hdag : hardDAG q adj x = ⟨[.stateAtom 0, .stateNeg 0, .stateAnd 0 1], 2⟩ :=
        hardDAG_of_length_ne q adj x hlen
      rw [hdag]
      have hvalid : PCTLStarDAG.Valid ⟨[.stateAtom 0, .stateNeg 0, .stateAnd 0 1], 2⟩ (q + 2) := by
        refine ⟨by decide, by decide, fun k hk => ?_⟩
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · simp
        · simp [StarDAGNode.validAt_stateNeg]
        · simp [StarDAGNode.validAt_stateAnd]
      have hform : PCTLStarDAG.toFormula ⟨[.stateAtom 0, .stateNeg 0, .stateAnd 0 1], 2⟩ =
          .and (.atom 0) (.neg (.atom 0)) := by
        rw [PCTLStarDAG.toFormula_eq_unfoldState, PCTLStarDAG.unfoldState]
        simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 2 ∧ 1 < 2 by decide]
        rw [PCTLStarDAG.unfoldState, PCTLStarDAG.unfoldState]
        simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 1 by decide,
          ↓reduceDIte]
        rw [PCTLStarDAG.unfoldState]
        rfl
      refine ⟨hvalid, by rw [hform]; trivial, ?_⟩
      rw [hform]
      simp only [PCTLStarState.Sat, and_not_self, false_iff]
      rintro ⟨t, ht, _, _⟩
      have : x.target.length = x.source.length := by rw [← ht]; simp
      exact hlen this.symm
    · push Not at hlen
      by_cases h0 : x.source.length = 0
      · have hdag : hardDAG q adj x = ⟨[.stateAtom 0, .stateNeg 0, .stateOr 0 1], 2⟩ :=
          hardDAG_of_length_zero q adj x hlen h0
        rw [hdag]
        have hvalid :
            PCTLStarDAG.Valid ⟨[.stateAtom 0, .stateNeg 0, .stateOr 0 1], 2⟩ (q + 2) := by
          refine ⟨by decide, by decide, fun k hk => ?_⟩
          simp only [List.length_cons, List.length_nil] at hk
          interval_cases k
          · simp
          · simp [StarDAGNode.validAt_stateNeg]
          · simp [StarDAGNode.validAt_stateOr]
        have hform : PCTLStarDAG.toFormula ⟨[.stateAtom 0, .stateNeg 0, .stateOr 0 1], 2⟩ =
            .or (.atom 0) (.neg (.atom 0)) := by
          rw [PCTLStarDAG.toFormula_eq_unfoldState, PCTLStarDAG.unfoldState]
          simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 2 ∧ 1 < 2 by decide]
          rw [PCTLStarDAG.unfoldState, PCTLStarDAG.unfoldState]
          simp only [List.getD_cons_succ, List.getD_cons_zero, show (0 : ℕ) < 1 by decide,
            ↓reduceDIte]
          rw [PCTLStarDAG.unfoldState]
          rfl
        refine ⟨hvalid, by rw [hform]; trivial, ?_⟩
        rw [hform]
        simp only [PCTLStarState.Sat, em, true_iff, HWord.language, Set.mem_ofPred_eq]
        refine ⟨x.source.get, ?_, fun i j hij => by omega, Relation.ReflTransGen.refl⟩
        have hs0 : x.source = [] := List.length_eq_zero_iff.mp h0
        have ht0 : x.target = [] := List.length_eq_zero_iff.mp (hlen.symm.trans h0)
        simp [hs0, ht0]
      · have hdag : hardDAG q adj x =
            hardDAGNonempty q adj (x.source.map Fin.val) (x.target.map Fin.val) :=
          hardDAG_of_length_pos q adj x hlen h0
        rw [hdag]
        exact hardDAGNonempty_spec q H adj hadj x.source x.target (Nat.pos_of_ne_zero h0) hlen
  obtain ⟨hD_valid, hD_imp, hD_sat⟩ := hmain
  constructor
  · rw [mem_pctlStarModelChecking_iff]
    simp only [hwordToPCTLStar_dtmc, hwordToPCTLStar_dag]
    exact ⟨fun hx => ⟨hardDTMC_valid q, hD_valid, hD_sat.mpr hx⟩,
      fun ⟨_, _, hsat⟩ => hD_sat.mp hsat⟩
  · rw [mem_rPCTLStarModelChecking_iff]
    simp only [hwordToRPCTLStar_dtmc, hwordToRPCTLStar_dag, hwordToRPCTLStar_threshold]
    exact ⟨fun hx => ⟨hardDTMC_valid q, hD_valid, (hcheck _ hD_valid hD_imp).mp (hD_sat.mpr hx)⟩,
      fun ⟨_, _, hsat⟩ => hD_sat.mp ((hcheck _ hD_valid hD_imp).mpr hsat)⟩


/-! ### Theorem 3: `PSPACE`-Completeness of `PCTL*(◇,□)` and `rPCTL*` Model Checking -/

/-- **Theorem 3 (`PSPACE`-Hardness, `PCTL*(◇,□)`)**: `PCTL*(◇,□)` model checking is `PSPACE`-hard.
-/
theorem pctlStarModelChecking_pspaceHard :
    Cslib.Complexity.PSPACEHard encPCTLStarMCInstance pctlStarModelChecking := by
  classical
  obtain ⟨q, H, _, hhard⟩ := Cslib.Complexity.NCL.HWord.exists_language_pspaceHard
  let adj : ℕ → ℕ → Bool := fun a b =>
    if ha : a < q then
      if hb : b < q then decide (H.Adj ⟨a, ha⟩ ⟨b, hb⟩) else false
    else false
  have hadj : ∀ a b : Fin q, adj a.1 b.1 = true ↔ H.Adj a b := fun a b => by
    simp [adj, a.2, b.2]
  exact hhard.trans ⟨hwordToPCTLStar q adj, hwordToPCTLStar_poly q adj,
    fun x => (hwordToPCTLStar_mem_iff q H adj hadj x).1⟩

/-- **Theorem 3 (`PSPACE`-Hardness, `rPCTL*`)**: `rPCTL*` model checking is `PSPACE`-hard. -/
theorem rpctlStarModelChecking_pspaceHard :
    Cslib.Complexity.PSPACEHard encRPCTLStarMCInstance rPCTLStarModelChecking := by
  classical
  obtain ⟨q, H, _, hhard⟩ := Cslib.Complexity.NCL.HWord.exists_language_pspaceHard
  let adj : ℕ → ℕ → Bool := fun a b =>
    if ha : a < q then
      if hb : b < q then decide (H.Adj ⟨a, ha⟩ ⟨b, hb⟩) else false
    else false
  have hadj : ∀ a b : Fin q, adj a.1 b.1 = true ↔ H.Adj a b := fun a b => by
    simp [adj, a.2, b.2]
  exact hhard.trans ⟨hwordToRPCTLStar q adj, hwordToRPCTLStar_poly q adj,
    fun x => (hwordToPCTLStar_mem_iff q H adj hadj x).2⟩

/-- **Theorem 3 (`PCTL*(◇,□)`)**: `PCTL*(◇,□)` model checking is `PSPACE`-complete. -/
theorem pctlStarModelChecking_pspaceComplete :
    Cslib.Complexity.PSPACEComplete encPCTLStarMCInstance pctlStarModelChecking :=
  ⟨pctlStarModelChecking_mem_PSPACE, pctlStarModelChecking_pspaceHard⟩

/-- **Theorem 3 (`rPCTL*`, `main.tex:632-634`)**: `rPCTL*` model checking is `PSPACE`-complete. -/
theorem rpctlStarModelChecking_pspaceComplete :
    Cslib.Complexity.PSPACEComplete encRPCTLStarMCInstance rPCTLStarModelChecking :=
  ⟨rpctlStarModelChecking_mem_PSPACE, rpctlStarModelChecking_pspaceHard⟩

end Papers.arxiv_2306_05806
