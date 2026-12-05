module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2307_16700.Defs
public import Papers.arxiv_2307_16700.Landau
public import Papers.arxiv_2307_16700.MeyerFischer

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Papers.arxiv_2307_16700.CaseOneDisproof
import Papers.arxiv_2307_16700.Fooling
import Papers.arxiv_2307_16700.MarkedSweep

/-!
# Lower Bounds, Optimality, and Unconditional Counterexamples for `L_{n, ℓ}` (Section 4)

This module proves all one-way state lower bounds, asymptotic optimality corollaries, and
unconditional counterexamples to the literal state-reuse bounds in Section 4 of `arXiv:2307.16700`:

- `not_exists_fla_langL_five_six`: unconditional disproof of the literal `max(n, ∑ p_i^{k_i} + o)`
  bound in Theorem 3 Item 2 (`th:Lnl-upperbound2`, line 632) at `n = 5, ℓ = 6`.
- `not_exists_fla_langL_landau_thirteen`: unconditional disproof of the literal `n + 1` bound in
  Corollary 1 (`cor:Lnl-upperbound3`, line 677) at `n = 13` (`landau 13 = 60`).
- `langL_oneWayDFA_lowerbound`: **Theorem 4 (`th:Lnl-lowerbound`)** — `(2^n - 1) * ℓ + 1` state
  lower bound for `1DFA`s accepting `langL n ℓ hn` when `Nat.Coprime n ℓ`.
- `langL_oneWayNFA_lowerbound`: **Theorem 5 (`th:Lnl-lowerboundNFA`)** — `n * ℓ` state lower
  bound for `1NFA`s accepting `langL n ℓ hn` when `Nat.Coprime n ℓ`.
- `langL_landau_lowerbound`: **Theorem 6 (`thÑLnF(n)-lowerbound`)** — simultaneous `1DFA` and
  `1NFA` state lower bounds for `langL n (landau n)` for every prime `n > 4`.
- `corollary_two_fla_optimal`: **Corollary 2 (line 849)** — true as stated: for infinitely many
  `n`, there exists a language accepted by an `(n + 1)`-state `ForgettingLA` whose smallest
  equivalent `1DFA` and `1NFA` require at least `(2^n - 1) * landau n + 1` and `n * landau n`
  states, respectively.
-/

public section

namespace Papers.arxiv_2307_16700

/-! ### 1. Chinese Remainder helper and equal-length fooling family for `L_{n, ℓ}` -/

private lemma exists_crt_nat {n ℓ : ℕ} (hcop : Nat.Coprime n ℓ) (i j : ℕ) :
    ∃ x : ℕ, x % n = i % n ∧ x % ℓ = j % ℓ := by
  let r := Nat.chineseRemainder hcop i j
  exact ⟨r.val, r.property.1, r.property.2⟩

private lemma mf_eqlen_fooling {n ℓ m : ℕ} (hn3 : 3 ≤ n) (hℓ : 0 < ℓ)
    (hcop : Nat.Coprime n ℓ) (hm : n + 1 ≤ m) :
    ∃ f g : Fin n → List BinSym,
      (∀ i, (f i).length = m) ∧
      (∀ i, f i ++ g i ∈ langL n ℓ (by omega)) ∧
      (∀ i j, i ≠ j →
        f i ++ g j ∉ langL n ℓ (by omega) ∨ f j ++ g i ∉ langL n ℓ (by omega)) := by
  have hn : 0 < n := by omega
  have hcrt : ∀ i : Fin n, ∃ t : ℕ, t % n = (n - i.val) % n ∧ t % ℓ = (ℓ - m % ℓ) % ℓ :=
    fun i => exists_crt_nat hcop (n - i.val) (ℓ - m % ℓ)
  choose t ht_n ht_ℓ using hcrt
  let f : Fin n → List BinSym := fun i =>
    [.a] ++ List.replicate (m - 1 - i.val) .b ++ List.replicate i.val .a
  let g : Fin n → List BinSym := fun i => List.replicate (t i) .a
  have hflen : ∀ i : Fin n, (f i).length = m := by
    intro i; have := i.isLt; simp [f]; omega
  have hfeval : ∀ i : Fin n,
      (meyerFischerNFA n hn).eval (f i) = {i, ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩} := by
    intro i
    have hpos_b : 0 < m - 1 - i.val := by have := i.isLt; omega
    have h1 : (meyerFischerNFA n hn).eval [.a] = {⟨1, by omega⟩} := by
      have h := mf_eval_a_pow hn 1
      simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using h
    have hev_app : ∀ (u v : List BinSym),
        (meyerFischerNFA n hn).eval (u ++ v) =
          (meyerFischerNFA n hn).evalFrom ((meyerFischerNFA n hn).eval u) v := by
      intro u v; simp [NFA.eval, NFA.evalFrom, List.foldl_append]
    rw [show f i = ([.a] ++ List.replicate (m - 1 - i.val) .b) ++ List.replicate i.val .a from rfl]
    rw [hev_app, hev_app, h1, mf_evalFrom_b_pow hn _ hpos_b]
    have hstep_b : (meyerFischerNFA n hn).stepSet {⟨1, by omega⟩} .b =
        {⟨0, hn⟩, ⟨1, by omega⟩} := by
      ext q
      rw [mf_stepSet_b]
      simp only [Set.mem_singleton_iff, exists_eq_left, Set.mem_insert_iff]
      simp only [Fin.ext_iff]
      constructor
      · rintro (⟨hq0, -⟩ | ⟨-, hq1⟩)
        · exact Or.inl hq0
        · exact Or.inr hq1
      · rintro (hq0 | hq1)
        · exact Or.inl ⟨hq0, by omega⟩
        · exact Or.inr ⟨by omega, hq1⟩
    rw [hstep_b]
    ext q
    rw [mf_evalFrom_a_pow]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    simp only [Fin.ext_iff]
    rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt, Nat.add_comm 1 i.val]
  have hmem_iff_fg : ∀ i j : Fin n,
      f i ++ g j ∈ langL n ℓ hn ↔ j = i ∨ j.val = (i.val + 1) % n := by
    intro i j
    rw [mem_langL_iff]
    have hlen_dvd : ℓ ∣ (f i ++ g j).length := by
      rw [List.length_append, hflen i, show (g j).length = t j from List.length_replicate,
        Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ht_ℓ j]
      have hm_lt : m % ℓ < ℓ := Nat.mod_lt m hℓ
      by_cases hm0 : m % ℓ = 0
      · simp [hm0]
      · rw [Nat.mod_eq_of_lt (by omega : ℓ - m % ℓ < ℓ), show m % ℓ + (ℓ - m % ℓ) = ℓ by omega,
          Nat.mod_self]
    rw [and_iff_left hlen_dvd]
    have hev_app : (meyerFischerNFA n hn).eval (f i ++ g j) =
        (meyerFischerNFA n hn).evalFrom ((meyerFischerNFA n hn).eval (f i)) (g j) := by
      simp [NFA.eval, NFA.evalFrom, List.foldl_append]
    rw [hev_app, hfeval i, mf_evalFrom_a_pow]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    have hmod_zero : ∀ a : Fin n, 0 = (a.val + t j) % n ↔ a.val = j.val := by
      intro a
      rw [Nat.add_mod, ht_n j]
      have ha := a.isLt; have hj := j.isLt
      constructor
      · intro h
        by_cases hj0 : j.val = 0
        · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
            Nat.mod_eq_of_lt ha] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega : n - j.val < n), Nat.mod_eq_of_lt ha] at h
          by_cases hlt : a.val + (n - j.val) < n
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · have hsub : a.val + (n - j.val) = n + (a.val - j.val) := by omega
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
            omega
      · intro h
        rw [h]
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · rw [Nat.mod_eq_of_lt (by omega : n - j.val < n), Nat.mod_eq_of_lt hj,
            show j.val + (n - j.val) = n by omega, Nat.mod_self]
    have hmod2 := hmod_zero ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
    dsimp only at hmod2
    rw [hmod_zero i, hmod2]
    simp [Fin.ext_iff, eq_comm]
  refine ⟨f, g, hflen, ?_, ?_⟩
  · intro i; exact (hmem_iff_fg i i).mpr (Or.inl rfl)
  · intro i j hij
    by_contra hboth
    push Not at hboth
    have h1 := (hmem_iff_fg i j).mp hboth.1
    have h2 := (hmem_iff_fg j i).mp hboth.2
    have h1' : j.val = (i.val + 1) % n := h1.resolve_left hij.symm
    have h2' : i.val = (j.val + 1) % n := h2.resolve_left hij
    rw [h1', Nat.mod_add_mod, Nat.add_assoc] at h2'
    have hi := i.isLt
    by_cases hlt : i.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at h2'; omega
    · have hsub : i.val + 2 = n + (i.val + 2 - n) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2'
      omega

/-! ### 2. Unconditional disproofs of Theorem 3 Item 2 and Corollary 1 -/

/-- **Unconditional disproof of Theorem 3 Item 2 (`th:Lnl-upperbound2`, line 632)**:
At `n = 5, ℓ = 6`, we have `6 = 2 * 3`, `r = 2`, `o = 0`, `primePowSum 6 = 5`, so the paper's
literal formula `max(n, primePowSum ℓ + o)` evaluates to `5`. Yet no `ForgettingLA` (even
nondeterministic and non-sweeping) with `≤ 5` states accepts `langL 5 6`. -/
theorem not_exists_fla_langL_five_six :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q ≤ 5 ∧ M.accepts = langL 5 6 (by decide) := by
  rintro ⟨Q, _, M, hcard, hacc⟩
  have hnil : ([] : List BinSym) ∈ M.accepts := by
    rw [hacc, mem_langL_iff]
    exact ⟨by simp [NFA.eval, NFA.evalFrom, meyerFischerNFA_start], dvd_zero 6⟩
  obtain ⟨f, g, hflen, hfmem, hffool⟩ :=
    mf_eqlen_fooling (n := 5) (ℓ := 6) (m := 7) (by decide) (by decide) (by decide) (by decide)
  have hgt : 5 < Fintype.card Q :=
    fla_card_gt_of_eqlen_fooling_nonmem M hnil f g hflen
      (fun i => by rw [hacc]; exact hfmem i)
      (fun i j hij => by rw [hacc]; exact hffool i j hij)
      (fun i hmem => by
        rw [hacc, mem_langL_iff, hflen i] at hmem
        exact absurd hmem.2 (by decide))
  omega

/-- **Unconditional disproof of Corollary 1 (`cor:Lnl-upperbound3`, line 677)**:
At `n = 13`, `landau 13 = 60 = 3 * 4 * 5`, so the paper's literal bound `n + 1` evaluates to `14`.
Yet no `ForgettingLA` (even nondeterministic and non-sweeping) with `≤ 14` states accepts
`langL 13 (landau 13)`. -/
theorem not_exists_fla_langL_landau_thirteen :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q ≤ 14 ∧ M.accepts = langL 13 (landau 13) (by decide) := by
  rw [landau_thirteen]
  rintro ⟨Q, _, M, hcard, hacc⟩
  have hrep : List.replicate 780 BinSym.a ∈ M.accepts := by
    rw [hacc, mem_langL_iff, mf_eval_a_pow]
    exact ⟨by simp, by rw [List.length_replicate]; exact ⟨13, rfl⟩⟩
  have hgt : 13 + 1 < Fintype.card Q :=
    fla_card_gt_succ_of_eqlen_fooling_and_period (n := 13) (ℓ := 60) (k := 780) M .a
      (by decide) (by decide) (by decide) (by decide)
      (fun w hw => ((mem_langL_iff (n := 13) (by decide)).mp (by rw [← hacc]; exact hw)).2)
      hrep
      (fun m hm _ => by
        obtain ⟨f, g, hflen, hfmem, hffool⟩ :=
          mf_eqlen_fooling (n := 13) (ℓ := 60) (m := m)
            (by decide) (by decide) (by decide) (by omega)
        exact ⟨f, g, hflen, fun i => by rw [hacc]; exact hfmem i,
          fun i j hij => by rw [hacc]; exact hffool i j hij⟩)
  omega

/-! ### 3. Theorem 4 (`th:Lnl-lowerbound`): `1DFA` lower bound `(2^n - 1) * ℓ + 1` -/

/-- Shallit's reachability lemma (`[Sha08, Thm. 3.9.6]`, eq. `(2)` of `arXiv:2307.16700`):
for every nonempty subset `S ⊆ Fin n` and remainder `j < ℓ` (when `Nat.Coprime n ℓ`), there exists
a word `w` with `(meyerFischerNFA n hn).eval w = S` and `w.length % ℓ = j`. -/
private lemma mf_exists_word_of_nonempty_mod {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (hcop : Nat.Coprime n ℓ) (S : Finset (Fin n)) (hS : S.Nonempty) (j : Fin ℓ) :
    ∃ w : List BinSym,
      (meyerFischerNFA n hn).eval w = (S : Set (Fin n)) ∧ w.length % ℓ = j.val := by
  have hbase : ∀ (k : ℕ) (T : Finset (Fin n)), T.card = k → T.Nonempty →
      ∃ w : List BinSym, (meyerFischerNFA n hn).eval w = (T : Set (Fin n)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T hcard hT
      by_cases hk1 : k = 1
      · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hk1)
        refine ⟨List.replicate q.val .a, ?_⟩
        rw [mf_eval_a_pow, Finset.coe_singleton]
        congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt q.isLt]
      · have hk_gt1 : 1 < T.card := by have := hT.card_pos; omega
        let e₁ : Fin n := T.min' hT
        have he1_mem : e₁ ∈ T := Finset.min'_mem T hT
        have he1_le : ∀ q ∈ T, e₁.val ≤ q.val := fun q hq => Finset.min'_le T q hq
        let Tshift : Finset (Fin n) := T.image (fun q => ⟨q.val - e₁.val, by have := q.isLt; omega⟩)
        let U : Finset (Fin n) := Tshift.erase ⟨0, hn⟩
        have h0_mem : ⟨0, hn⟩ ∈ Tshift := by
          rw [Finset.mem_image]
          exact ⟨e₁, he1_mem, Fin.ext (by simp)⟩
        have hTshift_card : Tshift.card = T.card := by
          apply Finset.card_image_of_injOn
          intro q₁ hq1 q₂ hq2 heq
          have h1 := he1_le q₁ hq1; have h2 := he1_le q₂ hq2
          have hval : q₁.val - e₁.val = q₂.val - e₁.val := congrArg Fin.val heq
          exact Fin.ext (by omega)
        have hU_card : U.card = k - 1 := by
          rw [Finset.card_erase_of_mem h0_mem, hTshift_card, hcard]
        have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨wU, hwU⟩ := ih (k - 1) (by omega) U hU_card hU_ne
        refine ⟨wU ++ [.b] ++ List.replicate e₁.val .a, ?_⟩
        have hev_app : ∀ (u v : List BinSym),
            (meyerFischerNFA n hn).eval (u ++ v) =
              (meyerFischerNFA n hn).evalFrom ((meyerFischerNFA n hn).eval u) v := by
          intro u v; simp [NFA.eval, NFA.evalFrom, List.foldl_append]
        rw [hev_app, hev_app, hwU]
        have hstep_b : (meyerFischerNFA n hn).evalFrom (U : Set (Fin n)) [.b] =
            (Tshift : Set (Fin n)) := by
          rw [show ([.b] : List BinSym) = List.replicate 1 .b from rfl,
            mf_evalFrom_b_pow hn _ Nat.zero_lt_one]
          ext q
          rw [mf_stepSet_b, Finset.mem_coe]
          obtain ⟨u₀, hu0⟩ := hU_ne
          have hu0_ne : u₀.val ≠ 0 := by
            intro h0; exact (Finset.mem_erase.mp hu0).1 (Fin.ext h0)
          constructor
          · rintro (⟨hq0, -⟩ | ⟨-, hqU⟩)
            · exact (Fin.ext hq0 : q = ⟨0, hn⟩) ▸ h0_mem
            · exact (Finset.mem_erase.mp (Finset.mem_coe.mp hqU)).2
          · intro hqT
            by_cases hq0 : q.val = 0
            · exact Or.inl ⟨hq0, u₀, Finset.mem_coe.mpr hu0, hu0_ne⟩
            · exact Or.inr ⟨hq0, Finset.mem_coe.mpr
                (Finset.mem_erase.mpr ⟨fun h => hq0 (congrArg Fin.val h), hqT⟩)⟩
        rw [hstep_b]
        ext q
        rw [mf_evalFrom_a_pow, Finset.mem_coe]
        constructor
        · rintro ⟨p, hp, hq⟩
          rw [Finset.mem_coe, Finset.mem_image] at hp
          obtain ⟨r, hrT, rfl⟩ := hp
          have hle := he1_le r hrT
          have hadd : r.val - e₁.val + e₁.val = r.val := by omega
          have hqr : q = r := Fin.ext (by rw [hq, hadd, Nat.mod_eq_of_lt r.isLt])
          exact hqr ▸ hrT
        · intro hqT
          have hle := he1_le q hqT
          refine ⟨⟨q.val - e₁.val, by have := q.isLt; omega⟩,
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqT, rfl⟩), ?_⟩
          dsimp only
          rw [show q.val - e₁.val + e₁.val = q.val by omega, Nat.mod_eq_of_lt q.isLt]
  by_cases h1 : S.card = 1
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨x, hxn, hxℓ⟩ := exists_crt_nat hcop q.val j.val
    refine ⟨List.replicate x .a, ?_, ?_⟩
    · rw [mf_eval_a_pow, Finset.coe_singleton]
      congr 1; apply Fin.ext; dsimp only; rw [hxn, Nat.mod_eq_of_lt q.isLt]
    · rw [List.length_replicate, hxℓ, Nat.mod_eq_of_lt j.isLt]
  · have hS_gt1 : 1 < S.card := by have := hS.card_pos; omega
    let e₁ : Fin n := S.min' hS
    have he1_mem : e₁ ∈ S := Finset.min'_mem S hS
    have he1_le : ∀ q ∈ S, e₁.val ≤ q.val := fun q hq => Finset.min'_le S q hq
    let Sshift : Finset (Fin n) := S.image (fun q => ⟨q.val - e₁.val, by have := q.isLt; omega⟩)
    let U : Finset (Fin n) := Sshift.erase ⟨0, hn⟩
    have h0_mem : ⟨0, hn⟩ ∈ Sshift :=
      Finset.mem_image.mpr ⟨e₁, he1_mem, Fin.ext (by simp)⟩
    have hSshift_card : Sshift.card = S.card := by
      apply Finset.card_image_of_injOn
      intro q₁ hq1 q₂ hq2 heq
      have h1 := he1_le q₁ hq1; have h2 := he1_le q₂ hq2
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    have hU_ne : U.Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0_mem, hSshift_card]; omega)
    obtain ⟨wU, hwU⟩ := hbase U.card U rfl hU_ne
    let t : ℕ := 1 + (ℓ - (wU.length + 1 + e₁.val) % ℓ + j.val) % ℓ
    have ht_pos : 0 < t := by omega
    refine ⟨wU ++ List.replicate t .b ++ List.replicate e₁.val .a, ?_, ?_⟩
    · have hev_app : ∀ (u v : List BinSym),
          (meyerFischerNFA n hn).eval (u ++ v) =
            (meyerFischerNFA n hn).evalFrom ((meyerFischerNFA n hn).eval u) v := by
        intro u v; simp [NFA.eval, NFA.evalFrom, List.foldl_append]
      rw [hev_app, hev_app, hwU, mf_evalFrom_b_pow hn _ ht_pos]
      have hstep_b : (meyerFischerNFA n hn).stepSet (U : Set (Fin n)) .b =
          (Sshift : Set (Fin n)) := by
        ext q
        rw [mf_stepSet_b, Finset.mem_coe]
        obtain ⟨u₀, hu0⟩ := hU_ne
        have hu0_ne : u₀.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hu0).1 (Fin.ext h0)
        constructor
        · rintro (⟨hq0, -⟩ | ⟨-, hqU⟩)
          · exact (Fin.ext hq0 : q = ⟨0, hn⟩) ▸ h0_mem
          · exact (Finset.mem_erase.mp (Finset.mem_coe.mp hqU)).2
        · intro hqS
          by_cases hq0 : q.val = 0
          · exact Or.inl ⟨hq0, u₀, Finset.mem_coe.mpr hu0, hu0_ne⟩
          · exact Or.inr ⟨hq0, Finset.mem_coe.mpr
              (Finset.mem_erase.mpr ⟨fun h => hq0 (congrArg Fin.val h), hqS⟩)⟩
      rw [hstep_b]
      ext q
      rw [mf_evalFrom_a_pow, Finset.mem_coe]
      constructor
      · rintro ⟨p, hp, hq⟩
        rw [Finset.mem_coe, Finset.mem_image] at hp
        obtain ⟨r, hrS, rfl⟩ := hp
        have hle := he1_le r hrS
        have hqr : q = r := Fin.ext (by
          rw [hq, show r.val - e₁.val + e₁.val = r.val by omega, Nat.mod_eq_of_lt r.isLt])
        exact hqr ▸ hrS
      · intro hqS
        have hle := he1_le q hqS
        refine ⟨⟨q.val - e₁.val, by have := q.isLt; omega⟩,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqS, rfl⟩), ?_⟩
        dsimp only
        rw [show q.val - e₁.val + e₁.val = q.val by omega, Nat.mod_eq_of_lt q.isLt]
    · simp only [List.length_append, List.length_replicate, t]
      set base := wU.length + 1 + e₁.val
      have hrearr : wU.length + (1 + (ℓ - base % ℓ + j.val) % ℓ) + e₁.val =
          base + (ℓ - base % ℓ + j.val) % ℓ := by omega
      rw [hrearr, Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod]
      have hb_lt : base % ℓ < ℓ := Nat.mod_lt base hℓ
      have hsum : base % ℓ + (ℓ - base % ℓ + j.val) = ℓ + j.val := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

/-- Pairwise-distinguishable prefix family of size `(2 ^ n - 1) * ℓ + 1` for `langL n ℓ hn` when
`Nat.Coprime n ℓ` (Theorem 4 of `arXiv:2307.16700`). -/
theorem langL_distinguishable_family {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (hcop : Nat.Coprime n ℓ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → List BinSym),
      Fintype.card ι = (2 ^ n - 1) * ℓ + 1 ∧
      ∀ i j : ι, i ≠ j → ∃ z : List BinSym,
        (f i ++ z ∈ langL n ℓ hn) ↔ ¬ (f j ++ z ∈ langL n ℓ hn) := by
  classical
  let NonEmptySub := { S : Finset (Fin n) // S.Nonempty }
  let ι := Option (NonEmptySub × Fin ℓ)
  have hcard : Fintype.card ι = (2 ^ n - 1) * ℓ + 1 := by
    change Fintype.card (Option (NonEmptySub × Fin ℓ)) = _
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h1 := Fintype.card_subtype_compl (fun S : Finset (Fin n) => S = ∅)
    have h2 : Fintype.card { S : Finset (Fin n) // S = ∅ } = 1 := Fintype.card_unique
    have h3 : Fintype.card (Finset (Fin n)) = 2 ^ n := by simp
    have h4 : Fintype.card NonEmptySub = Fintype.card { S : Finset (Fin n) // ¬ S = ∅ } :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun S => Finset.nonempty_iff_ne_empty)
    have h5 : Fintype.card NonEmptySub = 2 ^ n - 1 := by omega
    rw [h5]
  have hex : ∀ p : NonEmptySub × Fin ℓ,
      ∃ w : List BinSym, (meyerFischerNFA n hn).eval w = (p.1.val : Set (Fin n)) ∧
        w.length % ℓ = p.2.val :=
    fun ⟨S, j⟩ => mf_exists_word_of_nonempty_mod hn hℓ hcop S.val S.property j
  choose wF hwF_eval hwF_len using hex
  let f : ι → List BinSym := fun o => match o with
    | none => [.b]
    | some p => wF p
  have hmem_z : ∀ (p : NonEmptySub × Fin ℓ) (s : Fin n) (x : ℕ),
      x % n = (n - s.val) % n → x % ℓ = (ℓ - p.2.val) % ℓ →
      (wF p ++ List.replicate x .a ∈ langL n ℓ hn ↔ s ∈ p.1.val) := by
    intro p s x hxn hxℓ
    rw [mem_langL_iff]
    have hlen_dvd : ℓ ∣ (wF p ++ List.replicate x BinSym.a).length := by
      rw [List.length_append, List.length_replicate, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
        hwF_len p, hxℓ]
      have hp2 := p.2.isLt
      by_cases h0 : p.2.val = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : ℓ - p.2.val < ℓ),
          show p.2.val + (ℓ - p.2.val) = ℓ by omega, Nat.mod_self]
    rw [and_iff_left hlen_dvd]
    have hev_app : (meyerFischerNFA n hn).eval (wF p ++ List.replicate x .a) =
        (meyerFischerNFA n hn).evalFrom ((meyerFischerNFA n hn).eval (wF p))
          (List.replicate x .a) := by
      simp [NFA.eval, NFA.evalFrom, List.foldl_append]
    rw [hev_app, hwF_eval p, mf_evalFrom_a_pow]
    have hmod_eq : ∀ q : Fin n, 0 = (q.val + x) % n ↔ q = s := by
      intro q
      rw [Nat.add_mod, hxn]
      have hq := q.isLt; have hs := s.isLt
      constructor
      · intro h
        apply Fin.ext
        by_cases hs0 : s.val = 0
        · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
            Nat.mod_eq_of_lt hq] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega : n - s.val < n), Nat.mod_eq_of_lt hq] at h
          by_cases hlt : q.val + (n - s.val) < n
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · have hsub : q.val + (n - s.val) = n + (q.val - s.val) := by omega
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
      · intro h
        rw [h]
        by_cases hs0 : s.val = 0
        · rw [hs0]; simp
        · rw [Nat.mod_eq_of_lt (by omega : n - s.val < n), Nat.mod_eq_of_lt hs,
            show s.val + (n - s.val) = n by omega, Nat.mod_self]
    dsimp only
    simp only [Finset.mem_coe, hmod_eq, exists_eq_right]
  refine ⟨ι, inferInstance, f, hcard, ?_⟩
  intro x y hxy
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some q =>
      obtain ⟨s, hs⟩ := q.1.property
      obtain ⟨m, hmn, hmℓ⟩ := exists_crt_nat hcop (n - s.val) (ℓ - q.2.val)
      refine ⟨List.replicate m .a, ?_⟩
      have h1 : f none ++ List.replicate m .a ∉ langL n ℓ hn := mf_not_mem_b_cons hn _
      have h2 : f (some q) ++ List.replicate m .a ∈ langL n ℓ hn :=
        (hmem_z q s m hmn hmℓ).mpr hs
      tauto
  | some p =>
    cases y with
    | none =>
      obtain ⟨s, hs⟩ := p.1.property
      obtain ⟨m, hmn, hmℓ⟩ := exists_crt_nat hcop (n - s.val) (ℓ - p.2.val)
      refine ⟨List.replicate m .a, ?_⟩
      have h1 : f (some p) ++ List.replicate m .a ∈ langL n ℓ hn :=
        (hmem_z p s m hmn hmℓ).mpr hs
      have h2 : f none ++ List.replicate m .a ∉ langL n ℓ hn := mf_not_mem_b_cons hn _
      tauto
    | some q =>
      have hpq : p ≠ q := fun h => hxy (congrArg some h)
      by_cases hS : p.1 = q.1
      · have hj : p.2 ≠ q.2 := fun h => hpq (Prod.ext hS h)
        obtain ⟨s, hs⟩ := p.1.property
        obtain ⟨m, hmn, hmℓ⟩ := exists_crt_nat hcop (n - s.val) (ℓ - p.2.val)
        refine ⟨List.replicate m .a, ?_⟩
        have h1 : f (some p) ++ List.replicate m .a ∈ langL n ℓ hn :=
          (hmem_z p s m hmn hmℓ).mpr hs
        have h2 : f (some q) ++ List.replicate m .a ∉ langL n ℓ hn := by
          intro hmem
          have hdvd := ((mem_langL_iff hn).mp hmem).2
          dsimp only [f] at hdvd
          rw [List.length_append, List.length_replicate, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
            hwF_len q, hmℓ] at hdvd
          have hp2 := p.2.isLt; have hq2 := q.2.isLt
          have hne : p.2.val ≠ q.2.val := fun h => hj (Fin.ext h)
          by_cases hp0 : p.2.val = 0
          · rw [hp0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hq2] at hdvd
            omega
          · rw [Nat.mod_eq_of_lt (by omega : ℓ - p.2.val < ℓ)] at hdvd
            by_cases hlt : q.2.val + (ℓ - p.2.val) < ℓ
            · rw [Nat.mod_eq_of_lt hlt] at hdvd; omega
            · have hsub : q.2.val + (ℓ - p.2.val) = ℓ + (q.2.val - p.2.val) := by omega
              rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hdvd; omega
        tauto
      · have hne_set : p.1.val ≠ q.1.val := fun h => hS (Subtype.ext h)
        have hdiff : (∃ s ∈ p.1.val, s ∉ q.1.val) ∨ (∃ s ∈ q.1.val, s ∉ p.1.val) := by
          by_contra hnone; push Not at hnone
          exact hne_set (Finset.ext fun s => ⟨hnone.1 s, hnone.2 s⟩)
        rcases hdiff with ⟨s, hsp, hsq⟩ | ⟨s, hsq, hsp⟩
        · obtain ⟨m, hmn, hmℓ⟩ := exists_crt_nat hcop (n - s.val) (ℓ - p.2.val)
          refine ⟨List.replicate m .a, ?_⟩
          have h1 : f (some p) ++ List.replicate m .a ∈ langL n ℓ hn :=
            (hmem_z p s m hmn hmℓ).mpr hsp
          have h2 : f (some q) ++ List.replicate m .a ∉ langL n ℓ hn := by
            intro hmem
            have hev := ((mem_langL_iff hn).mp hmem).1
            dsimp only [f] at hev
            have hev_app : (meyerFischerNFA n hn).eval (wF q ++ List.replicate m .a) =
                (meyerFischerNFA n hn).evalFrom ((meyerFischerNFA n hn).eval (wF q))
                  (List.replicate m .a) := by
              simp [NFA.eval, NFA.evalFrom, List.foldl_append]
            rw [hev_app, hwF_eval q, mf_evalFrom_a_pow] at hev
            obtain ⟨r, hrq, hr0⟩ := hev
            have hrs : r = s := by
              apply Fin.ext
              dsimp only at hr0
              rw [Nat.add_mod, hmn] at hr0
              have hr := r.isLt; have hs := s.isLt
              by_cases hs0 : s.val = 0
              · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
                  Nat.mod_eq_of_lt hr] at hr0; omega
              · rw [Nat.mod_eq_of_lt (by omega : n - s.val < n), Nat.mod_eq_of_lt hr] at hr0
                by_cases hlt : r.val + (n - s.val) < n
                · rw [Nat.mod_eq_of_lt hlt] at hr0; omega
                · have hsub : r.val + (n - s.val) = n + (r.val - s.val) := by omega
                  rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hr0; omega
            exact hsq (hrs ▸ Finset.mem_coe.mp hrq)
          tauto
        · obtain ⟨m, hmn, hmℓ⟩ := exists_crt_nat hcop (n - s.val) (ℓ - q.2.val)
          refine ⟨List.replicate m .a, ?_⟩
          have h2 : f (some q) ++ List.replicate m .a ∈ langL n ℓ hn :=
            (hmem_z q s m hmn hmℓ).mpr hsq
          have h1 : f (some p) ++ List.replicate m .a ∉ langL n ℓ hn := by
            intro hmem
            have hev := ((mem_langL_iff hn).mp hmem).1
            dsimp only [f] at hev
            have hev_app : (meyerFischerNFA n hn).eval (wF p ++ List.replicate m .a) =
                (meyerFischerNFA n hn).evalFrom ((meyerFischerNFA n hn).eval (wF p))
                  (List.replicate m .a) := by
              simp [NFA.eval, NFA.evalFrom, List.foldl_append]
            rw [hev_app, hwF_eval p, mf_evalFrom_a_pow] at hev
            obtain ⟨r, hrp, hr0⟩ := hev
            have hrs : r = s := by
              apply Fin.ext
              dsimp only at hr0
              rw [Nat.add_mod, hmn] at hr0
              have hr := r.isLt; have hs := s.isLt
              by_cases hs0 : s.val = 0
              · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_mod,
                  Nat.mod_eq_of_lt hr] at hr0; omega
              · rw [Nat.mod_eq_of_lt (by omega : n - s.val < n), Nat.mod_eq_of_lt hr] at hr0
                by_cases hlt : r.val + (n - s.val) < n
                · rw [Nat.mod_eq_of_lt hlt] at hr0; omega
                · have hsub : r.val + (n - s.val) = n + (r.val - s.val) := by omega
                  rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hr0; omega
            exact hsp (hrs ▸ Finset.mem_coe.mp hrp)
          tauto

/-- **Theorem 4 (`th:Lnl-lowerbound`, line 690)**: given `n, ℓ > 0` with `Nat.Coprime n ℓ`,
every `1DFA` accepting `langL n ℓ hn` has at least `(2 ^ n - 1) * ℓ + 1` states. -/
theorem langL_oneWayDFA_lowerbound {Q : Type*} [Fintype Q] {n ℓ : ℕ}
    (hn : 0 < n) (hℓ : 0 < ℓ) (hcop : Nat.Coprime n ℓ)
    (D : DFA BinSym Q) (hD : D.accepts = langL n ℓ hn) :
    (2 ^ n - 1) * ℓ + 1 ≤ Fintype.card Q := by
  obtain ⟨ι, _, f, hcard, hdist⟩ := langL_distinguishable_family hn hℓ hcop
  rw [← hcard]
  refine dfa_card_ge_of_distinguishable D hD f ?_
  intro i j hij
  obtain ⟨z, hz⟩ := hdist i j hij
  exact ⟨z, by tauto⟩

/-! ### 4. Theorem 5 (`th:Lnl-lowerboundNFA`), Theorem 6, and Corollary 2 -/

/-- Extended fooling set `X = { (a^i, a^{n*ℓ - i}) | i < n * ℓ }` of size `n * ℓ` for
`langL n ℓ hn` when `Nat.Coprime n ℓ` (Theorem 5 of `arXiv:2307.16700`). -/
theorem langL_fooling_family {n ℓ : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n ℓ) :
    ∃ x y : Fin (n * ℓ) → List BinSym,
      (∀ i, x i ++ y i ∈ langL n ℓ hn) ∧
      (∀ i j, i ≠ j → x i ++ y j ∉ langL n ℓ hn ∨ x j ++ y i ∉ langL n ℓ hn) := by
  let x : Fin (n * ℓ) → List BinSym := fun i => List.replicate i.val .a
  let y : Fin (n * ℓ) → List BinSym := fun i => List.replicate (n * ℓ - i.val) .a
  have hmem_a : ∀ m : ℕ, List.replicate m BinSym.a ∈ langL n ℓ hn ↔ n * ℓ ∣ m := by
    intro m
    rw [mem_langL_iff, mf_eval_a_pow, Set.mem_singleton_iff, Fin.ext_iff, List.length_replicate]
    dsimp only
    rw [eq_comm, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
      fun h => ⟨dvd_trans (dvd_mul_right n ℓ) h, dvd_trans (dvd_mul_left ℓ n) h⟩⟩
  refine ⟨x, y, ?_, ?_⟩
  · intro i
    have hcat : x i ++ y i = List.replicate (n * ℓ) .a := by
      simp only [x, y, ← List.replicate_add]
      congr 1; have := i.isLt; omega
    rw [hcat, hmem_a]
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hcat : ∀ a b : Fin (n * ℓ), x a ++ y b = List.replicate (a.val + (n * ℓ - b.val)) .a := by
      intro a b; simp only [x, y, ← List.replicate_add]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      rw [hcat, hmem_a]
      intro hdvd
      have hpos : 0 < i.val + (n * ℓ - j.val) := by have := j.isLt; omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    · right
      rw [hcat, hmem_a]
      intro hdvd
      have hpos : 0 < j.val + (n * ℓ - i.val) := by have := i.isLt; omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega

/-- **Theorem 5 (`th:Lnl-lowerboundNFA`, line 804)**: given `n, ℓ > 0` with `Nat.Coprime n ℓ`,
every `1NFA` accepting `langL n ℓ hn` has at least `n * ℓ` states. -/
theorem langL_oneWayNFA_lowerbound {Q : Type*} [Fintype Q] {n ℓ : ℕ}
    (hn : 0 < n) (hcop : Nat.Coprime n ℓ)
    (N : NFA BinSym Q) (hN : N.accepts = langL n ℓ hn) :
    n * ℓ ≤ Fintype.card Q := by
  obtain ⟨x, y, hmem, hfool⟩ := langL_fooling_family hn hcop
  have hle := nfa_card_ge_of_foolingSet N hN x y hmem hfool
  simpa using hle

/-- **Theorem 6 (`thÑLnF(n)-lowerbound`, line 818)**: for every prime `n > 4`, every `1DFA`
accepting `langL n (landau n)` requires at least `(2 ^ n - 1) * landau n + 1` states, and every
`1NFA` accepting `langL n (landau n)` requires at least `n * landau n` states. -/
theorem langL_landau_lowerbound {n : ℕ} (hp : n.Prime) (hn4 : 4 < n) :
    (∀ (Q : Type*) [Fintype Q] (D : DFA BinSym Q),
      D.accepts = langL n (landau n) (by omega) →
      (2 ^ n - 1) * landau n + 1 ≤ Fintype.card Q) ∧
    (∀ (Q : Type*) [Fintype Q] (N : NFA BinSym Q),
      N.accepts = langL n (landau n) (by omega) →
      n * landau n ≤ Fintype.card Q) := by
  have hcop : Nat.Coprime n (landau n) := coprime_landau_of_prime hp hn4
  exact ⟨fun _ _ D hD => langL_oneWayDFA_lowerbound (by omega) (landau_pos n) hcop D hD,
    fun _ _ N hN => langL_oneWayNFA_lowerbound (by omega) hcop N hN⟩

/-- **Corollary 2 (line 849, true as stated)**: for infinitely many integers `n` (every prime
`n > 4`), there exists a finite alphabet `α` and a language `L : Language α` accepted by a
forgetting 1-limited automaton with at most `n + 1` states such that every equivalent `1DFA`
requires at least `(2 ^ n - 1) * landau n + 1` states and every equivalent `1NFA` requires at
least `n * landau n` states. -/
theorem corollary_two_fla_optimal (N : ℕ) :
    ∃ (n : ℕ) (_ : N ≤ n) (α : Type) (_ : Fintype α) (L : Language α),
      (∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA α Q),
        Fintype.card Q ≤ n + 1 ∧ M.accepts = L) ∧
      (∀ (Q : Type*) [Fintype Q] (D : DFA α Q),
        D.accepts = L → (2 ^ n - 1) * landau n + 1 ≤ Fintype.card Q) ∧
      (∀ (Q : Type*) [Fintype Q] (A : NFA α Q),
        A.accepts = L → n * landau n ≤ Fintype.card Q) := by
  obtain ⟨n, hn_ge, hp⟩ := Nat.exists_infinite_primes (max N 5)
  have hN : N ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn4 : 4 < n := lt_of_lt_of_le (by decide : 4 < 5) (le_trans (le_max_right _ _) hn_ge)
  have hn : 0 < n := by omega
  have hcop : Nat.Coprime n (landau n) := coprime_landau_of_prime hp hn4
  obtain ⟨M, -, hagree⟩ := fla_marked_inter_len hn (landau_pos n) (primePowSum_landau_le n)
    (meyerFischerNFA n hn) (meyerFischerNFA_start n hn) (meyerFischerNFA_accept n hn)
  have hagreeL : ∀ w : List BinSym,
      (w.map some ++ [none]) ∈ M.accepts ↔ w ∈ langL n (landau n) hn := by
    intro w
    rw [hagree, mem_langL_iff, NFA.mem_accepts, meyerFischerNFA_accept]
    simp [NFA.eval]
  obtain ⟨ι, _, f, hcard, hdist⟩ := langL_distinguishable_family hn (landau_pos n) hcop
  obtain ⟨x, y, hmem, hfool⟩ := langL_fooling_family hn hcop
  refine ⟨n, hN, Option BinSym, inferInstance, M.accepts,
    ⟨Fin (n + 1), inferInstance, M, by simp, rfl⟩, ?_, ?_⟩
  · intro Q _ D hD
    rw [← hcard]
    exact marked_dfa_card_ge hagreeL D hD f hdist
  · intro Q _ A hA
    have h := marked_nfa_card_ge hagreeL A hA x y hmem hfool
    simpa using h

end Papers.arxiv_2307_16700
