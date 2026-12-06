module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevin George, "ALMA: Automata Learner using
   Modulo 2 Multiplicity Automata", arXiv:2301.04077, https://arxiv.org/abs/2301.04077. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Cslib.Computability.Languages.RegularLanguage
public import Papers.arxiv_2301_04077.Defs
import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Semantics.LTS.Basic
import Cslib.Foundations.Semantics.LTS.Execution
import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# `$L_\$$` Regularity, Büchi's Theorem, and Finite-NBA Lasso Characterization

This module formalizes Section 2.3 (`L_$`, `main.tex:104-106`) of Nevin George,
*ALMA: Automata Learner using Modulo 2 Multiplicity Automata* (`arXiv:2301.04077`), along with
the lasso characterization of NBA acceptance on ultimately periodic words used by both the
Calbrix–Nivat–Podelski theorem and Appendix A Algorithm 1:

* **Lasso characterization** (`buchi_accepts_ultimatelyPeriodic_iff_lasso`): a finite NBA `A`
  accepts `u v^ω` (`v ≠ []`) iff some state `s` reachable on `u v^k` (`k ≥ 0`) admits a `v^m`-loop
  (`m ≥ 1`) passing through a final state.
* **Büchi (1962)** (`buchi_regular_eq_iff_ultimatelyPeriodic`,
  `buchi_regular_eq_iff_dollarLanguage`): two regular `ω`-languages coincide iff they agree on all
  ultimately periodic words `u v^ω` (equivalently, iff their `$L_\$$` languages coincide).
* **Calbrix–Nivat–Podelski (1993)** (`dollarLanguage_isRegular`): for every regular `ω`-language
  `L`, the finite language `L_$ = {u $ v | v ≠ [] ∧ u v^ω ∈ L}` is regular.

## Main definitions

* `repeatWord`: `k`-fold concatenation `v^k` of a finite word `v`.

## Main results

* `ultimatelyPeriodic_repeat`, `ultimatelyPeriodic_extract_prefix_repeat`,
  `ultimatelyPeriodic_extract_repeat`: algebraic identities for `u v^ω` and `v^k`.
* `buchi_accepts_ultimatelyPeriodic_iff_lasso`: exact lasso criterion on `u v^ω`.
* `exists_ultimatelyPeriodic_of_mem_buchi`: every nonempty regular `ω`-language contains an
  ultimately periodic word.
* `buchi_regular_eq_iff_ultimatelyPeriodic`, `buchi_regular_eq_iff_dollarLanguage`: Büchi's
  ultimately periodic equivalence theorem (`main.tex:106`).
* `dollarLanguage_isRegular`: regularity of `L_$` (`main.tex:106`).
-/

public section

namespace Papers.arxiv_2301_04077

open Cslib Cslib.Automata Filter

/-! ### Repeated Words and the Finite-NBA Lasso Characterization -/

section Lasso

variable {Q Sym : Type*}

/-- The `k`-fold repetition `v^k` of a finite word `v`. -/
def repeatWord (v : List Sym) : ℕ → List Sym
  | 0 => []
  | k + 1 => v ++ repeatWord v k

@[simp]
theorem repeatWord_zero (v : List Sym) : repeatWord v 0 = [] := by
  rfl

@[simp]
theorem repeatWord_succ (v : List Sym) (k : ℕ) : repeatWord v (k + 1) = v ++ repeatWord v k := by
  rfl

/-- Length of `repeatWord v k` is `k * v.length`. -/
theorem repeatWord_length (v : List Sym) (k : ℕ) : (repeatWord v k).length = k * v.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [repeatWord_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Concatenating `v^k` and `v^m` yields `v^(k + m)`. -/
theorem repeatWord_append (v : List Sym) (k m : ℕ) :
    repeatWord v k ++ repeatWord v m = repeatWord v (k + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [repeatWord_succ, List.append_assoc, ih, Nat.succ_add, repeatWord_succ]

/-- Indexing into `repeatWord v k` reduces modulo `v.length`. -/
theorem repeatWord_getElem (v : List Sym) (k i : ℕ) (hi : i < (repeatWord v k).length) :
    (repeatWord v k)[i] = v[i % v.length]'(by
      have hlen := repeatWord_length v k
      have hpos : 0 < v.length := by
        by_contra h0
        have hv0 : v.length = 0 := by omega
        rw [hv0, Nat.mul_zero] at hlen
        omega
      exact Nat.mod_lt i hpos) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    by_cases hlt : i < v.length
    · simp only [repeatWord_succ]
      rw [List.getElem_append_left hlt]
      simp [Nat.mod_eq_of_lt hlt]
    · have hge : v.length ≤ i := Nat.le_of_not_lt hlt
      simp only [repeatWord_succ]
      rw [List.getElem_append_right hge]
      have hi' : i - v.length < (repeatWord v k).length := by
        simp only [repeatWord_succ, List.length_append] at hi
        omega
      rw [ih (i - v.length) hi']
      congr 1
      have hsub : (i - v.length + v.length) % v.length = (i - v.length) % v.length :=
        Nat.add_mod_right (i - v.length) v.length
      rw [Nat.sub_add_cancel hge] at hsub
      exact hsub.symm

/-- Nonemptiness of `repeatWord v m` when `1 ≤ m` and `v ≠ []`. -/
theorem repeatWord_ne_nil {v : List Sym} (hv : v ≠ []) {m : ℕ} (hm : 1 ≤ m) :
    repeatWord v m ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [repeatWord_length, List.length_nil] at hlen
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  have hpos : 0 < m * v.length := Nat.mul_pos (by omega) hvpos
  omega

/-- Rewriting `(u ++ v^k) (v^m)^ω = u v^ω` for any `k ≥ 0`, `m ≥ 1`, and `v ≠ []`. -/
theorem ultimatelyPeriodic_repeat (u v : List Sym) (hv : v ≠ []) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ultimatelyPeriodic (u ++ repeatWord v k) (repeatWord v m) (repeatWord_ne_nil hv hm) =
      ultimatelyPeriodic u v hv := by
  have hmlen : (repeatWord v m).length = m * v.length := repeatWord_length v m
  have hklen : (repeatWord v k).length = k * v.length := repeatWord_length v k
  ext n
  by_cases hn1 : n < u.length
  · have hn2 : n < (u ++ repeatWord v k).length := by rw [List.length_append]; omega
    rw [ultimatelyPeriodic_get_lt _ _ _ hn2, ultimatelyPeriodic_get_lt _ _ _ hn1,
      List.getElem_append_left hn1]
  · have hge1 : u.length ≤ n := Nat.le_of_not_lt hn1
    rw [ultimatelyPeriodic_get_ge u v hv hge1]
    by_cases hn2 : n < (u ++ repeatWord v k).length
    · rw [ultimatelyPeriodic_get_lt _ _ _ hn2, List.getElem_append_right hge1]
      exact repeatWord_getElem v k (n - u.length) (by rw [List.length_append] at hn2; omega)
    · have hge2 : (u ++ repeatWord v k).length ≤ n := Nat.le_of_not_lt hn2
      rw [ultimatelyPeriodic_get_ge _ _ _ hge2]
      have hidx := repeatWord_getElem v m
        ((n - (u ++ repeatWord v k).length) % (repeatWord v m).length)
        (Nat.mod_lt _ (List.length_pos_iff.mpr (repeatWord_ne_nil hv hm)))
      rw [hidx]
      congr 1
      have hdvd : v.length ∣ (repeatWord v m).length := ⟨m, by rw [hmlen, Nat.mul_comm]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have hsub : n - u.length = (n - (u ++ repeatWord v k).length) + k * v.length := by
        rw [List.length_append, hklen] at hge2 ⊢
        omega
      rw [hsub, Nat.add_mul_mod_self_right]

/-- Extracting `|u| + k * |v|` letters from `u v^ω` yields `u ++ repeatWord v k`. -/
theorem ultimatelyPeriodic_extract_prefix_repeat (u v : List Sym) (hv : v ≠ []) (k : ℕ) :
    (ultimatelyPeriodic u v hv).extract 0 (u.length + k * v.length) = u ++ repeatWord v k := by
  have hklen := repeatWord_length v k
  apply List.ext_getElem
  · simp [ωSequence.length_extract, hklen]
  · intro i hi₁ hi₂
    have hlt : i < u.length + k * v.length - 0 := by
      simpa [ωSequence.length_extract] using hi₁
    rw [ωSequence.get_extract hlt, Nat.zero_add]
    by_cases hu : i < u.length
    · rw [ultimatelyPeriodic_get_lt u v hv hu, List.getElem_append_left hu]
    · have hge : u.length ≤ i := Nat.le_of_not_lt hu
      rw [ultimatelyPeriodic_get_ge u v hv hge, List.getElem_append_right hge]
      symm
      exact repeatWord_getElem v k (i - u.length) (by rw [List.length_append] at hi₂; omega)

/-- Extracting `m * |v|` letters starting at `|u| + k * |v|` from `u v^ω` yields
`repeatWord v m`. -/
theorem ultimatelyPeriodic_extract_repeat (u v : List Sym) (hv : v ≠ []) (k m : ℕ) :
    (ultimatelyPeriodic u v hv).extract (u.length + k * v.length)
      (u.length + (k + m) * v.length) = repeatWord v m := by
  have hmlen := repeatWord_length v m
  have hdiff : u.length + (k + m) * v.length - (u.length + k * v.length) = m * v.length := by
    rw [Nat.add_mul]
    omega
  apply List.ext_getElem
  · simp [ωSequence.length_extract, hdiff, hmlen]
  · intro i hi₁ hi₂
    have hlt : i < u.length + (k + m) * v.length - (u.length + k * v.length) := by
      simpa [ωSequence.length_extract] using hi₁
    rw [ωSequence.get_extract hlt]
    have hge : u.length ≤ u.length + k * v.length + i := by omega
    rw [ultimatelyPeriodic_get_ge u v hv hge]
    have hsub : u.length + k * v.length + i - u.length = i + k * v.length := by omega
    have hmod : (u.length + k * v.length + i - u.length) % v.length = i % v.length := by
      rw [hsub, Nat.add_mul_mod_self_right]
    symm
    rw [repeatWord_getElem v m i hi₂]
    congr 1
    exact hmod.symm

/-- Build an accepting infinite run of `A` on `ultimatelyPeriodic u v hv` from a finite prefix
execution `q₀ →_u s` and a finite accepting loop `s →_v s` visiting `A.accept` in its tail. -/
private theorem buchi_accepts_of_lasso_simple (A : NA.Buchi Q Sym) {q₀ s : Q} {u v : List Sym}
    (hv : v ≠ []) {qsU qsV : List Q}
    (hq₀ : q₀ ∈ A.start)
    (hU : A.Execution q₀ u s qsU) (hV : A.Execution s v s qsV)
    (hacc : ∃ r ∈ qsV.tail, r ∈ A.accept) :
    ultimatelyPeriodic u v hv ∈ ωAcceptor.language A := by
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  have hlenU := hU.length
  have hlenV := hV.length
  let ss : ωSequence Q :=
    ⟨fun n =>
      if h : n < u.length then qsU[n]'(by omega)
      else qsV[(n - u.length) % v.length]'(by have := Nat.mod_lt (n - u.length) hpos; omega)⟩
  have hss_u : ss u.length = s := by
    have hlt : ¬ u.length < u.length := Nat.lt_irrefl _
    simp only [ss, ωSequence.get_fun, hlt, ↓reduceDIte, Nat.sub_self, Nat.zero_mod]
    exact hV.start
  refine ⟨ss, ⟨?_, ?_⟩, ?_⟩
  · by_cases hu : 0 < u.length
    · simp only [ss, ωSequence.get_fun, hu, ↓reduceDIte]
      rw [hU.start]
      exact hq₀
    · have hu0 : u.length = 0 := by omega
      have hunil : u = [] := List.length_eq_zero_iff.mp hu0
      subst hunil
      cases hU
      exact hss_u.symm ▸ hq₀
  · intro n
    by_cases hn : n < u.length
    · rw [ultimatelyPeriodic_get_lt u v hv hn]
      have hleft : ss n = qsU[n]'(by omega) := by simp [ss, hn]
      rw [hleft]
      by_cases hsucc : n + 1 < u.length
      · have hright : ss (n + 1) = qsU[n + 1]'(by omega) := by simp [ss, hsucc]
        rw [hright]
        exact hU.trans n hn
      · have heq : n + 1 = u.length := by omega
        have hright : ss (n + 1) = s := heq ▸ hss_u
        rw [hright]
        have hlast : qsU[n + 1]'(by omega) = s := by simpa [heq] using hU.last'
        rw [← hlast]
        exact hU.trans n hn
    · have hge : u.length ≤ n := Nat.le_of_not_lt hn
      have hge1 : u.length ≤ n + 1 := by omega
      rw [ultimatelyPeriodic_get_ge u v hv hge]
      have hleft : ss n = qsV[(n - u.length) % v.length]'(by
          have := Nat.mod_lt (n - u.length) hpos; omega) := by
        simp [ss, hn]
      rw [hleft]
      set r := (n - u.length) % v.length
      have hr : r < v.length := Nat.mod_lt _ hpos
      have hsub1 : n + 1 - u.length = (n - u.length) + 1 := by omega
      by_cases hr1 : r + 1 < v.length
      · have hmod1 : (n + 1 - u.length) % v.length = r + 1 := by
          rw [hsub1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < v.length by omega)]
          exact Nat.mod_eq_of_lt hr1
        have hright : ss (n + 1) = qsV[r + 1]'(by omega) := by
          have hnot1 : ¬ n + 1 < u.length := Nat.not_lt.mpr hge1
          simp [ss, hnot1, hmod1]
        rw [hright]
        exact hV.trans r hr
      · have hreq : r + 1 = v.length := by omega
        have hmod1 : (n + 1 - u.length) % v.length = 0 := by
          rw [hsub1, Nat.add_mod]
          change (r + 1 % v.length) % v.length = 0
          by_cases hv1 : v.length = 1
          · simp [hv1, Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (show 1 < v.length by omega), hreq, Nat.mod_self]
        have hright : ss (n + 1) = s := by
          have hnot1 : ¬ n + 1 < u.length := Nat.not_lt.mpr hge1
          simp only [ss, ωSequence.get_fun, hnot1, ↓reduceDIte, hmod1]
          exact hV.start
        rw [hright]
        have hlast : qsV[r + 1]'(by omega) = s := by simpa [hreq] using hV.last'
        rw [← hlast]
        exact hV.trans r hr
  · obtain ⟨r, hr_tail, hr_acc⟩ := hacc
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr_tail
    have hi_len : i < v.length := by
      have htl : qsV.tail.length = v.length := by simp [hlenV]
      omega
    have hqsV_i : qsV[i + 1]'(by omega) = r := by simpa [List.getElem_tail] using hget
    have hex_j : ∃ j, ∃ (_ : j < v.length), qsV[j]'(by omega) ∈ A.accept := by
      by_cases hi1 : i + 1 < v.length
      · exact ⟨i + 1, hi1, hqsV_i.symm ▸ hr_acc⟩
      · have heq : i + 1 = v.length := by omega
        have hs_acc : s ∈ A.accept := by
          have hlast := hV.last'
          have hidx : qsV[v.length]'(by omega) = qsV[i + 1]'(by omega) := by congr 1; omega
          rw [← hlast, hidx, hqsV_i]
          exact hr_acc
        exact ⟨0, hpos, hV.start.symm ▸ hs_acc⟩
    obtain ⟨j, hj, hj_acc⟩ := hex_j
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨u.length + N * v.length + j, ?_, ?_⟩
    · have hN : N ≤ N * v.length := Nat.le_mul_of_pos_right N hpos
      omega
    · have hnot : ¬ (u.length + N * v.length + j) < u.length := by omega
      have hsub : u.length + N * v.length + j - u.length = j + N * v.length := by omega
      have hmod : (j + N * v.length) % v.length = j := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      simp only [ss, ωSequence.get_fun, hnot, ↓reduceDIte, hsub, hmod]
      exact hj_acc

/-- **Lasso characterization for finite NBAs on ultimately periodic words**: a finite NBA `A`
accepts `u v^ω` (`v ≠ []`) iff there exists a state `s` reachable from `A.start` on `u v^k`
(`k ≥ 0`) that admits a `v^m`-loop (`m ≥ 1`) passing through a final state (`main.tex:293`). -/
theorem buchi_accepts_ultimatelyPeriodic_iff_lasso [Finite Q] (A : NA.Buchi Q Sym)
    (u v : List Sym) (hv : v ≠ []) :
    ultimatelyPeriodic u v hv ∈ ωAcceptor.language A ↔
      ∃ (s : Q) (k m : ℕ), 1 ≤ m ∧
        (∃ q₀ ∈ A.start, A.MTr q₀ (u ++ repeatWord v k) s) ∧
        (∃ ss, A.Execution s (repeatWord v m) s ss ∧ ∃ r ∈ ss.tail, r ∈ A.accept) := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  constructor
  · rintro ⟨ss, hrun, hinf⟩
    have hstep : ∀ k : ℕ, ∃ k' : ℕ, k < k' ∧
        ∃ idx, u.length + k * v.length < idx ∧ idx ≤ u.length + k' * v.length ∧
          ss idx ∈ A.accept := by
      intro k
      obtain ⟨idx, hge, hacc⟩ := Filter.frequently_atTop.mp hinf (u.length + k * v.length + 1)
      let d := (idx - (u.length + k * v.length)) / v.length + 1
      have hd_pos : 0 < d := Nat.succ_pos _
      refine ⟨k + d, Nat.lt_add_of_pos_right hd_pos, idx, by omega, ?_, hacc⟩
      have hmul : (idx - (u.length + k * v.length)) < d * v.length := by
        have hlt := Nat.lt_mul_div_succ (idx - (u.length + k * v.length)) hvpos
        simpa [d, Nat.mul_comm] using hlt
      rw [Nat.add_mul]
      omega
    let g : ℕ → ℕ := Nat.rec 0 (fun _ prev => Classical.choose (hstep prev))
    have hg_spec : ∀ t, g t < g (t + 1) ∧
        ∃ idx, u.length + g t * v.length < idx ∧ idx ≤ u.length + g (t + 1) * v.length ∧
          ss idx ∈ A.accept := fun t => Classical.choose_spec (hstep (g t))
    have hg_strictMono : StrictMono g := strictMono_nat_of_lt_succ fun t => (hg_spec t).1
    obtain ⟨t₁, t₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun t => ss (u.length + g t * v.length))
    have hlt_pair : ∃ a b, a < b ∧
        ss (u.length + g a * v.length) = ss (u.length + g b * v.length) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨t₁, t₂, hlt, heq⟩
      · exact ⟨t₂, t₁, hgt, heq.symm⟩
    obtain ⟨a, b, hab, hseq⟩ := hlt_pair
    let k := g a
    let m := g b - g a
    have hgab : g a < g b := hg_strictMono hab
    have hm1 : 1 ≤ m := by omega
    have hkm : k + m = g b := by omega
    let lo := u.length + k * v.length
    let hi := u.length + (k + m) * v.length
    have hlo_le_hi : lo ≤ hi := by
      have : k * v.length ≤ (k + m) * v.length := Nat.mul_le_mul_right _ (by omega)
      omega
    let s := ss lo
    refine ⟨s, k, m, hm1, ?_, ?_⟩
    · refine ⟨ss 0, hrun.start, ?_⟩
      have hmtr := hrun.trans.extract_mTr (Nat.zero_le lo)
      simpa [lo, ultimatelyPeriodic_extract_prefix_repeat u v hv k] using hmtr
    · have hex_raw := hrun.trans.extract_execution hlo_le_hi
      have hex_word : (ultimatelyPeriodic u v hv).extract lo hi = repeatWord v m :=
        ultimatelyPeriodic_extract_repeat u v hv k m
      rw [hex_word] at hex_raw
      have hsend : ss hi = s := by
        simpa [hi, lo, hkm, s] using hseq.symm
      rw [hsend] at hex_raw
      refine ⟨ss.extract lo (hi + 1), hex_raw, ?_⟩
      obtain ⟨idx, hidx_gt, hidx_le, hidx_acc⟩ := (hg_spec a).2
      have hg_le : g (a + 1) ≤ g b := hg_strictMono.monotone (Nat.succ_le_of_lt hab)
      have hidx_gt' : lo < idx := hidx_gt
      have hidx_le' : idx ≤ hi := by
        have : g (a + 1) * v.length ≤ g b * v.length := Nat.mul_le_mul_right _ hg_le
        change idx ≤ u.length + (k + m) * v.length
        rw [hkm]
        omega
      refine ⟨ss idx, ?_, hidx_acc⟩
      rw [List.mem_iff_getElem]
      let j := idx - lo - 1
      have hj_lt : j < (ss.extract lo (hi + 1)).tail.length := by
        simp only [List.length_tail, ωSequence.length_extract]
        omega
      refine ⟨j, hj_lt, ?_⟩
      have hj1 : j + 1 < hi + 1 - lo := by omega
      rw [List.getElem_tail, ωSequence.get_extract hj1]
      congr 1
      omega
  · rintro ⟨s, k, m, hm1, ⟨q₀, hq₀, hmtr⟩, ⟨qsV, hV, hacc⟩⟩
    obtain ⟨qsU, hU⟩ := LTS.Execution.of_mTr hmtr
    rw [← ultimatelyPeriodic_repeat u v hv k hm1]
    exact buchi_accepts_of_lasso_simple A (repeatWord_ne_nil hv hm1) hq₀ hU hV hacc

end Lasso

/-! ### Section 2.3: Büchi's Theorem (1962) and Calbrix–Nivat–Podelski (1993) (`main.tex:106`) -/

section BuchiAndCNP

/-- Every nonempty regular `ω`-language contains an ultimately periodic word `u v^ω` (`v ≠ []`). -/
theorem exists_ultimatelyPeriodic_of_mem_buchi {Q Sym : Type*} [Finite Q]
    {A : NA.Buchi Q Sym} {w : ωSequence Sym} (hw : w ∈ ωAcceptor.language A) :
    ∃ (u v : List Sym) (hv : v ≠ []), ultimatelyPeriodic u v hv ∈ ωAcceptor.language A := by
  obtain ⟨ss, hrun, hinf⟩ := hw
  obtain ⟨q, hq_acc, hq_inf⟩ := ωSequence.frequently_in_finite_type.mp hinf
  obtain ⟨i, _, hi⟩ := Filter.frequently_atTop.mp hq_inf 0
  obtain ⟨j, hj_ge, hj⟩ := Filter.frequently_atTop.mp hq_inf (i + 1)
  have hij : i < j := by omega
  let u := w.extract 0 i
  let v := w.extract i j
  have hv : v ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [v, ωSequence.length_extract] at hlen
    omega
  refine ⟨u, v, hv, ?_⟩
  have hU : A.Execution (ss 0) u q (ss.extract 0 (i + 1)) := by
    simpa [u, hi] using hrun.trans.extract_execution (Nat.zero_le i)
  have hV : A.Execution q v q (ss.extract i (j + 1)) := by
    simpa [v, hi, hj] using hrun.trans.extract_execution (le_of_lt hij)
  have hacc : ∃ r ∈ (ss.extract i (j + 1)).tail, r ∈ A.accept := by
    refine ⟨q, ?_, hq_acc⟩
    rw [List.mem_iff_getElem]
    refine ⟨j - i - 1, by simp [ωSequence.length_extract]; omega, ?_⟩
    have hlt : j - i < j + 1 - i := by omega
    rw [List.getElem_tail]
    have hidx : (ss.extract i (j + 1))[j - i - 1 + 1]'(by simp [ωSequence.length_extract]; omega) =
        (ss.extract i (j + 1))[j - i]'(by simp [ωSequence.length_extract]; omega) := by
      congr 1; omega
    rw [hidx, ωSequence.get_extract hlt, Nat.add_sub_of_le (le_of_lt hij), hj]
  exact buchi_accepts_of_lasso_simple A hv hrun.start hU hV hacc

/-- **Büchi's Theorem (1962)** (`main.tex:106`): two regular `ω`-languages are equal iff they
agree on all ultimately periodic words `u v^ω` (`v ≠ []`). -/
theorem buchi_regular_eq_iff_ultimatelyPeriodic {Sym : Type} {L₁ L₂ : ωLanguage Sym}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) :
    L₁ = L₂ ↔
      ∀ (u v : List Sym) (hv : v ≠ []),
        ultimatelyPeriodic u v hv ∈ L₁ ↔ ultimatelyPeriodic u v hv ∈ L₂ := by
  constructor
  · intro heq u v hv
    rw [heq]
  · intro hagree
    by_cases hne : Nonempty Sym
    · obtain ⟨a₀⟩ := hne
      let : Inhabited Sym := ⟨a₀⟩
      have hsub : ∀ {P R : ωLanguage Sym}, P.IsRegular → R.IsRegular →
          (∀ (u v : List Sym) (hv : v ≠ []),
            ultimatelyPeriodic u v hv ∈ P → ultimatelyPeriodic u v hv ∈ R) →
          P ≤ R := by
        intro P R hP hR hPR w hwP
        by_contra hwR
        have hdiff : (P ⊓ Rᶜ).IsRegular := hP.inf hR.compl
        obtain ⟨σ, hfin, na, hlang⟩ := (ωLanguage.isRegular_iff.{0, 0}).mp hdiff
        have hmem : w ∈ ωAcceptor.language na := by
          rw [hlang]
          exact ⟨hwP, hwR⟩
        obtain ⟨u, v, hv, hup⟩ := exists_ultimatelyPeriodic_of_mem_buchi hmem
        rw [hlang] at hup
        exact hup.2 (hPR u v hv hup.1)
      exact le_antisymm
        (hsub h₁ h₂ fun u v hv h => (hagree u v hv).mp h)
        (hsub h₂ h₁ fun u v hv h => (hagree u v hv).mpr h)
    · have : IsEmpty Sym := not_nonempty_iff.mp hne
      rw [ωLanguage.eq_bot_ofIsEmpty L₁, ωLanguage.eq_bot_ofIsEmpty L₂]

/-- Corollary of Büchi's theorem (`main.tex:106`): two regular `ω`-languages are equal iff their
`$L_\$$` languages coincide. -/
theorem buchi_regular_eq_iff_dollarLanguage {Sym : Type} {L₁ L₂ : ωLanguage Sym}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) :
    L₁ = L₂ ↔ dollarLanguage L₁ = dollarLanguage L₂ := by
  rw [buchi_regular_eq_iff_ultimatelyPeriodic h₁ h₂]
  constructor
  · intro h
    ext w
    rw [mem_dollarLanguage_iff, mem_dollarLanguage_iff]
    constructor
    · rintro ⟨u, v, hv, rfl, hmem⟩
      exact ⟨u, v, hv, rfl, (h u v hv).mp hmem⟩
    · rintro ⟨u, v, hv, rfl, hmem⟩
      exact ⟨u, v, hv, rfl, (h u v hv).mpr hmem⟩
  · intro h u v hv
    have hw : dollarWord u v ∈ dollarLanguage L₁ ↔ dollarWord u v ∈ dollarLanguage L₂ := by rw [h]
    rw [mem_dollarLanguage_dollarWord_iff, mem_dollarLanguage_dollarWord_iff] at hw
    exact ⟨fun h1 => (hw.mp ⟨hv, h1⟩).2, fun h2 => (hw.mpr ⟨hv, h2⟩).2⟩

/-- Finite transition summary `(reach, reachViaAccept)` of a finite word in an NBA. -/
private abbrev TransSummary (Q : Type) := Q → Q → Bool × Bool

private def idSummary (Q : Type) [DecidableEq Q] : TransSummary Q :=
  fun p q => (decide (p = q), false)

private noncomputable def charSummary {Q Sym : Type} (A : NA.Buchi Q Sym) (a : Sym) :
    TransSummary Q := by
  classical
  exact fun p q => (decide (A.Tr p a q), decide (A.Tr p a q ∧ q ∈ A.accept))

private noncomputable def mulSummary {Q : Type} (M₁ M₂ : TransSummary Q) : TransSummary Q := by
  classical
  exact fun p q =>
    (decide (∃ r : Q, (M₁ p r).1 = true ∧ (M₂ r q).1 = true),
      decide (∃ r : Q, ((M₁ p r).2 = true ∧ (M₂ r q).1 = true) ∨
        ((M₁ p r).1 = true ∧ (M₂ r q).2 = true)))

private noncomputable def wordSummary {Q Sym : Type} [DecidableEq Q]
    (A : NA.Buchi Q Sym) : List Sym → TransSummary Q
  | [] => idSummary Q
  | a :: w => mulSummary (charSummary A a) (wordSummary A w)

private noncomputable def powSummary {Q : Type} [DecidableEq Q]
    (M : TransSummary Q) : ℕ → TransSummary Q
  | 0 => idSummary Q
  | k + 1 => mulSummary M (powSummary M k)

private theorem wordSummary_spec {Q Sym : Type} [DecidableEq Q]
    (A : NA.Buchi Q Sym) (w : List Sym) (p q : Q) :
    ((wordSummary A w p q).1 = true ↔ A.MTr p w q) ∧
    ((wordSummary A w p q).2 = true ↔
      ∃ ss, A.Execution p w q ss ∧ ∃ r ∈ ss.tail, r ∈ A.accept) := by
  classical
  induction w generalizing p q with
  | nil =>
    constructor
    · simp [wordSummary, idSummary, LTS.MTr.nil_iff]
    · simp only [wordSummary, idSummary, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro ss hex r hr
      cases hex
      simp at hr
  | cons a w ih =>
    constructor
    · simp only [wordSummary, mulSummary, charSummary, decide_eq_true_eq, LTS.MTr.cons_iff]
      constructor
      · rintro ⟨r, htr, hrest⟩
        exact ⟨r, htr, (ih r q).1.mp hrest⟩
      · rintro ⟨r, htr, hmtr⟩
        exact ⟨r, htr, (ih r q).1.mpr hmtr⟩
    · simp only [wordSummary, mulSummary, charSummary, decide_eq_true_eq]
      constructor
      · rintro ⟨r, ⟨⟨htr, hr_acc⟩, hrest⟩ | ⟨htr, hrest⟩⟩
        · obtain ⟨ss', hex'⟩ := LTS.Execution.of_mTr ((ih r q).1.mp hrest)
          refine ⟨p :: ss', LTS.Execution.stepL htr hex', r, ?_, hr_acc⟩
          simp only [List.tail_cons]
          have hne := hex'.ss_ne_nil
          rw [← hex'.head]
          exact List.head_mem hne
        · obtain ⟨ss', hex', r', hr', hr'_acc⟩ := (ih r q).2.mp hrest
          refine ⟨p :: ss', LTS.Execution.stepL htr hex', r', ?_, hr'_acc⟩
          simp only [List.tail_cons]
          exact List.mem_of_mem_tail hr'
      · rintro ⟨ss, hex, r', hr', hr'_acc⟩
        cases hex with
        | @stepL _ mid _ _ _ ss' htr hex' =>
          simp only [List.tail_cons] at hr'
          obtain ⟨t, ts, hss'⟩ := List.exists_cons_of_ne_nil hex'.ss_ne_nil
          have ht : t = mid := by simpa [hss'] using hex'.head
          subst ht
          rw [hss'] at hr' hex'
          rcases List.mem_cons.mp hr' with rfl | hr'_tail
          · exact ⟨r', Or.inl ⟨⟨htr, hr'_acc⟩, (ih r' q).1.mpr hex'.to_mTr⟩⟩
          · exact ⟨t, Or.inr ⟨htr, (ih t q).2.mpr ⟨t :: ts, hex', r', hr'_tail, hr'_acc⟩⟩⟩

private theorem mulSummary_assoc {Q : Type} (M₁ M₂ M₃ : TransSummary Q) :
    mulSummary (mulSummary M₁ M₂) M₃ = mulSummary M₁ (mulSummary M₂ M₃) := by
  classical
  ext p q
  · rw [Bool.eq_iff_iff]
    simp only [mulSummary, decide_eq_true_eq]
    constructor
    · rintro ⟨r₂, ⟨r₁, h1, h2⟩, h3⟩
      exact ⟨r₁, h1, r₂, h2, h3⟩
    · rintro ⟨r₁, h1, r₂, h2, h3⟩
      exact ⟨r₂, ⟨r₁, h1, h2⟩, h3⟩
  · rw [Bool.eq_iff_iff]
    simp only [mulSummary, decide_eq_true_eq]
    constructor
    · rintro ⟨r₂, ⟨⟨r₁, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, h3⟩ | ⟨⟨r₁, h1, h2⟩, h3⟩⟩
      · exact ⟨r₁, Or.inl ⟨h1, r₂, h2, h3⟩⟩
      · exact ⟨r₁, Or.inr ⟨h1, r₂, Or.inl ⟨h2, h3⟩⟩⟩
      · exact ⟨r₁, Or.inr ⟨h1, r₂, Or.inr ⟨h2, h3⟩⟩⟩
    · rintro ⟨r₁, ⟨h1, r₂, h2, h3⟩ | ⟨h1, r₂, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩⟩
      · exact ⟨r₂, Or.inl ⟨⟨r₁, Or.inl ⟨h1, h2⟩⟩, h3⟩⟩
      · exact ⟨r₂, Or.inl ⟨⟨r₁, Or.inr ⟨h1, h2⟩⟩, h3⟩⟩
      · exact ⟨r₂, Or.inr ⟨⟨r₁, h1, h2⟩, h3⟩⟩

private theorem idSummary_mul {Q : Type} [DecidableEq Q] (M : TransSummary Q) :
    mulSummary (idSummary Q) M = M := by
  classical
  ext p q
  · simp [mulSummary, idSummary]
  · simp [mulSummary, idSummary]

private theorem mul_idSummary {Q : Type} [DecidableEq Q] (M : TransSummary Q) :
    mulSummary M (idSummary Q) = M := by
  classical
  ext p q
  · simp [mulSummary, idSummary]
  · simp [mulSummary, idSummary]

private theorem wordSummary_append {Q Sym : Type} [DecidableEq Q]
    (A : NA.Buchi Q Sym) (w₁ w₂ : List Sym) :
    wordSummary A (w₁ ++ w₂) = mulSummary (wordSummary A w₁) (wordSummary A w₂) := by
  induction w₁ with
  | nil => simp [wordSummary, idSummary_mul]
  | cons a w₁ ih =>
    simp [wordSummary, ih, mulSummary_assoc]

private theorem wordSummary_repeatWord {Q Sym : Type} [DecidableEq Q]
    (A : NA.Buchi Q Sym) (v : List Sym) (k : ℕ) :
    wordSummary A (repeatWord v k) = powSummary (wordSummary A v) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatWord_succ, wordSummary_append, ih, powSummary]

/-- The finite transition-summary NFA accepting `dollarLanguage (ωAcceptor.language A)` for any
finite NBA `A` (Calbrix–Nivat–Podelski, 1993). -/
private noncomputable def cnpNFA {Q Sym : Type} [DecidableEq Q]
    (A : NA.Buchi Q Sym) : NA.FinAcc (Q ⊕ (Q × Bool × TransSummary Q)) (Option Sym) where
  Tr s a s' :=
    match s, a, s' with
    | Sum.inl q, some c, Sum.inl q' => A.Tr q c q'
    | Sum.inl q, none, Sum.inr (q₀, ne, M) => q₀ = q ∧ ne = false ∧ M = idSummary Q
    | Sum.inr (q₀, _, M), some c, Sum.inr (q₀', ne', M') =>
        q₀' = q₀ ∧ ne' = true ∧ M' = mulSummary M (charSummary A c)
    | _, _, _ => False
  start := Sum.inl '' A.start
  accept :=
    { s | ∃ q₀ M, s = Sum.inr (q₀, true, M) ∧
        ∃ (t : Q) (k m : ℕ), 1 ≤ m ∧
          (powSummary M k q₀ t).1 = true ∧ (powSummary M m t t).2 = true }

private theorem cnpNFA_inr_mtr {Q Sym : Type} [DecidableEq Q]
    (A : NA.Buchi Q Sym) (q₀ : Q) (ne : Bool) (M : TransSummary Q) (w : List (Option Sym))
    (sf : Q ⊕ (Q × Bool × TransSummary Q)) :
    (cnpNFA A).MTr (Sum.inr (q₀, ne, M)) w sf ↔
      ∃ v : List Sym, w = v.map some ∧
        sf = Sum.inr (q₀, ne || decide (v ≠ []), mulSummary M (wordSummary A v)) := by
  induction w generalizing ne M with
  | nil =>
    rw [LTS.MTr.nil_iff]
    constructor
    · intro h
      refine ⟨[], rfl, ?_⟩
      simp [h, wordSummary, mul_idSummary]
    · rintro ⟨v, hv, hsf⟩
      have hvnil : v = [] := List.map_eq_nil_iff.mp hv.symm
      subst hvnil
      simpa [wordSummary, mul_idSummary] using hsf.symm
  | cons a w ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨s', htr, hrest⟩
      cases a with
      | none => simp [cnpNFA] at htr
      | some c =>
        cases s' with
        | inl _ => simp [cnpNFA] at htr
        | inr p =>
          rcases p with ⟨q₀', ne', M'⟩
          obtain ⟨rfl, rfl, rfl⟩ : q₀' = q₀ ∧ ne' = true ∧ M' = mulSummary M (charSummary A c) :=
            htr
          obtain ⟨v, rfl, rfl⟩ := (ih true (mulSummary M (charSummary A c))).mp hrest
          refine ⟨c :: v, rfl, ?_⟩
          simp [wordSummary, mulSummary_assoc]
    · rintro ⟨v, hv, rfl⟩
      cases v with
      | nil => cases hv
      | cons c v =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hv
        refine ⟨Sum.inr (q₀, true, mulSummary M (charSummary A c)), ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [ih]
        refine ⟨v, rfl, ?_⟩
        simp [wordSummary, mulSummary_assoc]

private theorem cnpNFA_inl_to_inr_mtr {Q Sym : Type} [DecidableEq Q]
    (A : NA.Buchi Q Sym) (qI q₀ : Q) (M : TransSummary Q) (w : List (Option Sym)) :
    (cnpNFA A).MTr (Sum.inl qI) w (Sum.inr (q₀, true, M)) ↔
      ∃ (u v : List Sym), w = dollarWord u v ∧ v ≠ [] ∧ A.MTr qI u q₀ ∧
        M = wordSummary A v := by
  induction w generalizing qI with
  | nil =>
    rw [LTS.MTr.nil_iff]
    constructor
    · intro h; cases h
    · rintro ⟨u, v, hw, _⟩
      have hlen := congrArg List.length hw
      simp [dollarWord_eq_append_cons] at hlen
  | cons a w ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨s', htr, hrest⟩
      cases a with
      | none =>
        cases s' with
        | inl _ => simp [cnpNFA] at htr
        | inr p =>
          rcases p with ⟨q₁, ne₁, M₁⟩
          obtain ⟨hq1, hne1, hM1⟩ : q₁ = qI ∧ ne₁ = false ∧ M₁ = idSummary Q := htr
          rw [hq1, hne1, hM1] at hrest
          obtain ⟨v, rfl, hsf⟩ := (cnpNFA_inr_mtr A qI false (idSummary Q) w _).mp hrest
          have hpair := Sum.inr.inj hsf
          obtain ⟨hq0, hrest2⟩ := Prod.mk.inj hpair
          obtain ⟨hne, hMeq⟩ := Prod.mk.inj hrest2
          have hvne : v ≠ [] := by simpa using hne.symm
          rw [idSummary_mul] at hMeq
          exact ⟨[], v, (dollarWord_nil v).symm, hvne, hq0 ▸ LTS.MTr.refl, hMeq⟩
      | some c =>
        cases s' with
        | inr _ => simp [cnpNFA] at htr
        | inl q₂ =>
          have hBtr : A.Tr qI c q₂ := htr
          obtain ⟨u, v, rfl, hvne, hmtr, rfl⟩ := (ih q₂).mp hrest
          exact ⟨c :: u, v, (dollarWord_cons c u v).symm, hvne, LTS.MTr.stepL hBtr hmtr, rfl⟩
    · rintro ⟨u, v, hw, hvne, hmtr, rfl⟩
      cases u with
      | nil =>
        rw [dollarWord_nil] at hw
        obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        have hqeq : qI = q₀ := hmtr.nil_eq
        subst hqeq
        refine ⟨Sum.inr (qI, false, idSummary Q), ⟨rfl, rfl, rfl⟩, ?_⟩
        rw [cnpNFA_inr_mtr]
        refine ⟨v, rfl, ?_⟩
        simp [hvne, idSummary_mul]
      | cons c u =>
        rw [dollarWord_cons] at hw
        obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        obtain ⟨q₂, htr, hmtr'⟩ := LTS.MTr.cons_iff.mp hmtr
        exact ⟨Sum.inl q₂, htr, (ih q₂).mpr ⟨u, v, rfl, hvne, hmtr', rfl⟩⟩

/-- **Calbrix–Nivat–Podelski Theorem (1993)** (`main.tex:106`): for every regular `ω`-language
`L`, the finite representation `dollarLanguage L = {u $ v | v ≠ [] ∧ u v^ω ∈ L}` is regular. -/
theorem dollarLanguage_isRegular {Sym : Type} {L : ωLanguage Sym} (h : L.IsRegular) :
    (dollarLanguage L).IsRegular := by
  classical
  obtain ⟨Q, hfin, A, rfl⟩ := (ωLanguage.isRegular_iff.{0, 0}).mp h
  let : Fintype Q := Fintype.ofFinite Q
  rw [Cslib.Language.IsRegular.iff_nfa]
  refine ⟨Q ⊕ (Q × Bool × TransSummary Q), inferInstance, cnpNFA A, ?_⟩
  ext w
  rw [mem_dollarLanguage_iff]
  constructor
  · rintro ⟨s₀, ⟨qI, hqI, rfl⟩, sf, ⟨q₀, M, rfl, t, k, m, hm1, hreach, hloop⟩, hmtr⟩
    obtain ⟨u, v, rfl, hvne, hU, rfl⟩ := (cnpNFA_inl_to_inr_mtr A qI q₀ M w).mp hmtr
    refine ⟨u, v, hvne, rfl, ?_⟩
    rw [buchi_accepts_ultimatelyPeriodic_iff_lasso A u v hvne]
    rw [← wordSummary_repeatWord A v k] at hreach
    rw [← wordSummary_repeatWord A v m] at hloop
    have hvk : A.MTr q₀ (repeatWord v k) t := (wordSummary_spec A (repeatWord v k) q₀ t).1.mp hreach
    have hvm := (wordSummary_spec A (repeatWord v m) t t).2.mp hloop
    exact ⟨t, k, m, hm1, ⟨qI, hqI, LTS.MTr.comp A.toLTS hU hvk⟩, hvm⟩
  · rintro ⟨u, v, hvne, rfl, hacc⟩
    rw [buchi_accepts_ultimatelyPeriodic_iff_lasso A u v hvne] at hacc
    obtain ⟨t, k, m, hm1, ⟨qI, hqI, hmtr⟩, hvm⟩ := hacc
    obtain ⟨q₀, hU, hvk⟩ := LTS.MTr.split hmtr
    have hreach : (powSummary (wordSummary A v) k q₀ t).1 = true := by
      rw [← wordSummary_repeatWord A v k]
      exact (wordSummary_spec A (repeatWord v k) q₀ t).1.mpr hvk
    have hloop : (powSummary (wordSummary A v) m t t).2 = true := by
      rw [← wordSummary_repeatWord A v m]
      exact (wordSummary_spec A (repeatWord v m) t t).2.mpr hvm
    refine ⟨Sum.inl qI, ⟨qI, hqI, rfl⟩, Sum.inr (q₀, true, wordSummary A v),
      ⟨q₀, wordSummary A v, rfl, t, k, m, hm1, hreach, hloop⟩, ?_⟩
    exact (cnpNFA_inl_to_inr_mtr A qI q₀ (wordSummary A v) (dollarWord u v)).mpr
      ⟨u, v, rfl, hvne, hU, rfl⟩

end BuchiAndCNP

attribute [nolint defsWithUnderscore] repeatWord

end Papers.arxiv_2301_04077
