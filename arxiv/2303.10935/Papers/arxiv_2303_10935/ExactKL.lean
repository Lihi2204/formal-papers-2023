module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Zekun Ye, "On the exact
   quantum query complexity of $\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$", arXiv:2303.10935,
   https://arxiv.org/abs/2303.10935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10935.Mod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4: Exact Quantum Query Complexity of `EXACT_{k,l}^n`

This module formalizes Section 4 of Penghui Yao and Zekun Ye, *"On the exact quantum query
complexity of $\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$"* (`arXiv:2303.10935`) under standard
Lean axioms:

* **Lemma 1** (`lemma_klzero`): `EXACT_{0,l}^n` is computable in `n - 1` queries for `2 ≤ l ≤ n`.
* **Lemma 2** (`lemma_klone`, `readoutSpecInMod_exactPair_one`): `EXACT_{1,n-1}^n` is computable
  in `n - 2` queries for `n ≥ 4`, returning a majority index whenever `|x| ∈ {1, n - 1}`.
* **Theorem 2** (`theorem_kl`): for `l - k ≥ 2`, `Q_E(EXACT_{k,l}^n) = max (n - k) l - 1` in the
  cases `k = 0` and `(k, l) = (1, n - 1)`.
* **Formalization-note theorem** (`non_computable_xor_single_query_mod_three`): demonstrates why
  an answer-register modulus `d` independent of `n` is necessary for sub-instance composition
  by proving `x 0 ⊕ x 1` on `BitString 3` cannot be computed in `1` query at fixed modulus `d = 3`.

## Main results

* `Papers.arxiv_2303_10935.lemma_klzero`
* `Papers.arxiv_2303_10935.lemma_klone`
* `Papers.arxiv_2303_10935.theorem_kl`
* `Papers.arxiv_2303_10935.non_computable_xor_single_query_mod_three`
-/

public section

namespace Papers.arxiv_2303_10935

open PaperLib PaperLib.QueryComplexity Cslib Cslib.BitString Cslib.Quantum Finset

/-! ### Helper weight lemmas for prefix and suffix decompositions -/

section WeightHelpers

private theorem weight_eq_zero_or_of_mod_eq_zero {r : ℕ} [NeZero r] (y : BitString r)
    (hy : (weight y : ZMod r) = 0) : weight y = 0 ∨ weight y = r := by
  have hdvd : r ∣ weight y := (ZMod.natCast_eq_zero_iff _ _).mp hy
  have hle : weight y ≤ r := weight_le_length y
  obtain ⟨q, hq⟩ := hdvd
  rcases q with _ | _ | q
  · left; omega
  · right; omega
  · exfalso; have := NeZero.pos r; nlinarith

private theorem weight_suffix_of_prefix_false {n s : ℕ} (hs : s ≤ n) (x : BitString n)
    (hpre : ∀ j : Fin n, j.1 < s → x j = false) :
    weight x = weight (fun j : Fin (n - s) => x ⟨s + j.1, by omega⟩) := by
  let e : Fin (s + (n - s)) ≃ Fin n := finCongr (Nat.add_sub_of_le hs)
  have hcomp : x ∘ e = fun i : Fin (s + (n - s)) =>
      if hi : i.1 < s then false else x ⟨s + (i.1 - s), by omega⟩ := by
    funext i
    dsimp only [Function.comp_apply, e, finCongr]
    split_ifs with hi
    · exact hpre ⟨i.1, by omega⟩ hi
    · congr 1; apply Fin.ext; dsimp; omega
  rw [← weight_comp_equiv e, hcomp,
    weight_concat (fun _ : Fin s => false) (fun j : Fin (n - s) => x ⟨s + j.1, by omega⟩)]
  simp [weight]

private theorem weight_tail_of_prefix_false_and_true {n s : ℕ} (hs : s < n) (x : BitString n)
    (hpre : ∀ j : Fin n, j.1 < s → x j = false) (hxs : x ⟨s, hs⟩ = true) :
    weight x = 1 + weight (fun j : Fin (n - s - 1) => x ⟨s + 1 + j.1, by omega⟩) := by
  have h1 := weight_suffix_of_prefix_false (le_of_lt hs) x hpre
  let y : BitString (n - s) := fun j => x ⟨s + j.1, by omega⟩
  have hy0 : y ⟨0, by omega⟩ = true := by simpa [y] using hxs
  have h2 := weight_eq_weight_succAbove_add (n := n - s - 1) ⟨0, by omega⟩
    (y ∘ finCongr (by omega : (n - s - 1) + 1 = n - s))
  rw [weight_comp_equiv] at h2
  have hsub : ((y ∘ finCongr (by omega : (n - s - 1) + 1 = n - s)) ∘
        (⟨0, by omega⟩ : Fin ((n - s - 1) + 1)).succAbove) =
      fun j : Fin (n - s - 1) => x ⟨s + 1 + j.1, by omega⟩ := by
    funext j
    simp only [Function.comp_apply, y, finCongr, Fin.succAbove]
    congr 1; apply Fin.ext; dsimp; omega
  have hhead : (y ∘ finCongr (by omega : (n - s - 1) + 1 = n - s)) ⟨0, by omega⟩ = true := hy0
  rw [hsub, hhead] at h2
  simp only [↓reduceIte] at h2
  change weight x = weight y at h1
  omega

private theorem weight_drop2 {n : ℕ} (hn : 2 ≤ n) (x : BitString n) :
    weight x = (if x ⟨0, by omega⟩ then 1 else 0) + (if x ⟨1, by omega⟩ then 1 else 0) +
      weight (fun j : Fin (n - 2) => x ⟨2 + j.1, by omega⟩) := by
  let e : Fin (2 + (n - 2)) ≃ Fin n := finCongr (Nat.add_sub_of_le hn)
  have hcomp : x ∘ e = fun i : Fin (2 + (n - 2)) =>
      if hi : i.1 < 2 then x ⟨i.1, by omega⟩
      else x ⟨2 + (i.1 - 2), by omega⟩ := by
    funext i
    dsimp only [Function.comp_apply, e, finCongr]
    split_ifs with hi
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  rw [← weight_comp_equiv e, hcomp,
    weight_concat (fun j : Fin 2 => x ⟨j.1, by omega⟩)
      (fun j : Fin (n - 2) => x ⟨2 + j.1, by omega⟩)]
  have hw2 : weight (fun j : Fin 2 => x ⟨j.1, by omega⟩) =
      (if x ⟨0, by omega⟩ then 1 else 0) + (if x ⟨1, by omega⟩ then 1 else 0) := by
    have hs : weight (fun j : Fin 2 => x ⟨j.1, by omega⟩) =
        ∑ j : Fin 2, if x ⟨j.1, by omega⟩ then 1 else 0 := by
      simp [weight, Finset.sum_boole]
    rw [hs, Fin.sum_univ_two]
    rfl
  rw [hw2]

private theorem bit_eq_of_weight_zero_or_full {r : ℕ} (y : BitString r)
    (h : weight y = 0 ∨ weight y = r) (i : Fin r) :
    (weight y = 0 ∧ y i = false) ∨ (weight y = r ∧ y i = true) := by
  rcases h with h0 | hr
  · left; refine ⟨h0, ?_⟩
    by_contra ht
    have htrue : y i = true := Bool.eq_true_of_not_eq_false ht
    have hpos : 0 < weight y := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, htrue⟩⟩
    omega
  · right; refine ⟨hr, ?_⟩
    have hall : Finset.univ.filter (fun j : Fin r => y j = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [weight] using hr)
    have hi : i ∈ Finset.univ.filter (fun j : Fin r => y j = true) := by rw [hall]; exact mem_univ i
    exact (Finset.mem_filter.mp hi).2

end WeightHelpers

/-! ### Lemma 1: `EXACT_{0,l}^n` in `n - 1` queries (`R3.tex:605-623`) -/

section Lemma1

/-- **Lemma 1** (readout form at modulus `lcmModulus n`, `R3.tex:605-623`):
for `2 ≤ l ≤ n`, `EXACT_{0,l}^n` is computable in `n - 1` queries. -/
theorem readoutComputableInMod_exactPair_zero {n l : ℕ} (hl2 : 2 ≤ l) (hln : l ≤ n) :
    ReadoutComputableInMod (lcmModulus n) (exactPairFun n 0 l) (n - 1) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero l := ⟨by omega⟩
  have h2d : 2 ≤ lcmModulus n :=
    Nat.le_of_dvd (lcmModulus_pos n) (dvd_lcmModulus (by omega) (by omega))
  have hld : l ∣ lcmModulus n := dvd_lcmModulus (by omega) hln
  have h2dvd : 2 ∣ lcmModulus n := dvd_lcmModulus (by omega) (by omega)
  have hscan : ∀ (r : ℕ) (hr : r ≤ n - l),
      let s := (n - l) - r
      ReadoutSpecInMod (lcmModulus n)
        (fun (x : BitString n) (b : Bool) =>
          (∀ j : Fin n, j.1 < s → x j = false) → b = exactPairFun n 0 l x)
        (n - 1 - s) := by
    intro r
    induction r with
    | zero =>
      intro hr
      dsimp only [Nat.sub_zero]
      let embL : Fin l ↪ Fin n :=
        ⟨fun j => ⟨n - l + j.1, by omega⟩, fun a b h => Fin.ext (by
          have hv : n - l + a.1 = n - l + b.1 := by simpa using congrArg Fin.val h
          omega)⟩
      have halg := (((readoutComputableInMod_mod_self l).subinstance embL).modulusLift hld).map
        fun (b : ZMod l) => decide (b = 0)
      rw [show n - 1 - (n - l) = l - 1 by omega]
      exact halg.weaken fun x b hb hpre => by
        rw [hb]
        dsimp only [Function.comp_apply]
        rw [modFun_apply, exactPairFun_apply]
        have hw : weight x = weight (x ∘ embL) := by
          rw [weight_suffix_of_prefix_false (s := n - l) (by omega) x hpre,
            ← weight_comp_equiv (finCongr (by omega : l = n - (n - l)))]
          rfl
        rw [hw]
        refine decide_eq_decide.mpr ?_
        constructor
        · intro h0
          exact weight_eq_zero_or_of_mod_eq_zero _ h0
        · rintro (h0 | hl')
          · simp [h0]
          · simp [hl']
    | succ r ih =>
      intro hr
      let s := (n - l) - (r + 1)
      have hs_lt : s < n - l := by omega
      have hs1 : s + 1 = (n - l) - r := by omega
      have hcoord := readoutComputableInMod_coord (n := n) (d := lcmModulus n) h2d ⟨s, by omega⟩
      have hstep : ReadoutSpecInMod (lcmModulus n)
          (fun (x : BitString n) (b : Bool) =>
            (∀ j : Fin n, j.1 < s → x j = false) → b = exactPairFun n 0 l x)
          (1 + (n - 1 - (s + 1))) := by
        refine ReadoutSpecInMod.bind hcoord (fun bit => ?_) (fun _ _ _ _ h => h)
        cases bit
        · have hrec := ih (Nat.le_of_succ_le hr)
          dsimp only at hrec
          rw [← hs1] at hrec
          exact hrec.weaken fun x b hb hxs hpre =>
            hb fun j hj => by
              by_cases hjs : j.1 < s
              · exact hpre j hjs
              · have hjeq : j = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hjeq]; exact hxs.symm
        · let m : ℕ := n - s - 1
          have hm_pos : 0 < m := by omega
          have : NeZero m := ⟨by omega⟩
          let embT : Fin m ↪ Fin n :=
            ⟨fun j => ⟨s + 1 + j.1, by omega⟩, fun a b h => Fin.ext (by
              have hv : s + 1 + a.1 = s + 1 + b.1 := by simpa using congrArg Fin.val h
              omega)⟩
          have hais :=
            (((readoutComputableInMod_exact (n := m) (k := l - 1) (by omega)).subinstance
              embT).modulusLift h2dvd).pad
                (by dsimp only [m]; omega : max (l - 1) (m - (l - 1)) ≤ n - 1 - (s + 1))
          exact hais.weaken fun x b hb hxs hpre => by
            rw [hb]
            have hw := weight_tail_of_prefix_false_and_true (by omega : s < n) x hpre hxs.symm
            change weight x = 1 + weight (x ∘ embT) at hw
            dsimp only
            rw [exactFun_apply, exactPairFun_apply, hw]
            exact decide_eq_decide.mpr (by omega)
      rwa [show 1 + (n - 1 - (s + 1)) = n - 1 - s by dsimp only [s]; omega] at hstep
  have h0 : ReadoutSpecInMod (lcmModulus n)
      (fun (x : BitString n) (b : Bool) =>
        (∀ j : Fin n, j.1 < 0 → x j = false) → b = exactPairFun n 0 l x) (n - 1) := by
    simpa [Nat.sub_self] using hscan (n - l) le_rfl
  exact h0.weaken fun x b hb => hb fun j hj => (Nat.not_lt_zero _ hj).elim

/-- **Lemma 1** (`lemma:klzero`, `R3.tex:605`): for `2 ≤ l ≤ n`, `EXACT_{0,l}^n` is computable
in `n - 1` quantum queries. -/
theorem lemma_klzero {n l : ℕ} (hl2 : 2 ≤ l) (hln : l ≤ n) :
    ExactQuantumComputableIn (exactPairFun n 0 l) (n - 1) :=
  (readoutComputableInMod_exactPair_zero hl2 hln).toComputable

end Lemma1

/-! ### Lemma 2: `EXACT_{1,n-1}^n` in `n - 2` queries with majority index (`R3.tex:624-656`) -/

section Lemma2

/-- Relational specification for Lemma 2: outputs `some i` with `|x| ∈ {1, n - 1}` and `i` a
majority index of `x`, or `none` when `|x| ∉ {1, n - 1}`. -/
@[expose]
def ExactOneNMinusOneSpec (n : ℕ) (x : BitString n) : Option (Fin n) → Prop
  | none => ¬ (weight x = 1 ∨ weight x = n - 1)
  | some i => (weight x = 1 ∨ weight x = n - 1) ∧ IsMajorityIndex x i

/-- **Lemma 2** (recursive specification form at modulus `lcmModulus n`, `R3.tex:624-656`):
for `n ≥ 4`, there is an `(n - 2)`-query readout algorithm deciding `|x| ∈ {1, n - 1}` and
returning a majority index whenever `|x| ∈ {1, n - 1}`. -/
theorem readoutSpecInMod_exactPair_one {n : ℕ} (hn : 4 ≤ n) :
    ReadoutSpecInMod (lcmModulus n) (ExactOneNMinusOneSpec n) (n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have : NeZero n := ⟨by omega⟩
    have h2dvd : 2 ∣ lcmModulus n := dvd_lcmModulus (by omega) (by omega)
    by_cases hn4 : n = 4
    · subst hn4
      have h01 := readoutComputableInMod_xor_of_two_dvd (n := 4) h2dvd 0 1
      have h23 := readoutComputableInMod_xor_of_two_dvd (n := 4) h2dvd 2 3
      have hboth := h01.bind fun b01 =>
        h23.map fun b23 =>
          if !b01 && b23 then some (0 : Fin 4)
          else if b01 && !b23 then some (2 : Fin 4)
          else none
      refine hboth.weaken fun x a ha => ?_
      rw [ha]
      have hw : weight x = (if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
          (if x 2 then 1 else 0) + (if x 3 then 1 else 0) := by
        have hs : weight x = ∑ i : Fin 4, if x i then 1 else 0 := by
          simp [weight, Finset.sum_boole]
        rw [hs, Fin.sum_univ_four]
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
        simp_all [ExactOneNMinusOneSpec, isMajorityIndex_iff]
    by_cases hn5 : n = 5
    · subst hn5
      exact (readoutSpecInMod_exactOneFourFive.modulusLift
        (dvd_lcmModulus (m := 2) (n := 5) (by omega) (by omega))).weaken
          fun _ a ha => by rcases a with _ | i <;> exact ha
    have hn6 : 6 ≤ n := by omega
    have h01 := readoutComputableInMod_xor_of_two_dvd (n := n) h2dvd ⟨0, by omega⟩ ⟨1, by omega⟩
    let drop2 : Fin (n - 2) ↪ Fin n :=
      ⟨fun j => ⟨2 + j.1, by omega⟩, fun a b h => Fin.ext (by
        have hv : 2 + a.1 = 2 + b.1 := by simpa using congrArg Fin.val h
        omega)⟩
    have hstep : ReadoutSpecInMod (lcmModulus n) (ExactOneNMinusOneSpec n) (1 + (n - 3)) := by
      refine ReadoutSpecInMod.bind h01 (fun b01 => ?_) (fun _ _ _ _ h => h)
      cases b01
      · -- Case `x 0 = x 1`: recurse on `x' = x_{2..n-1}`, then 1 final query
        have hrec := ((ih (n - 2) (by omega) (by omega)).subinstance drop2).modulusLift
          (lcmModulus_dvd_of_le (by omega : n - 2 ≤ n))
        have hsub : ReadoutSpecInMod (lcmModulus n)
            (fun (x : BitString n) (a : Option (Fin n)) =>
              false = (x ⟨0, by omega⟩ != x ⟨1, by omega⟩) → ExactOneNMinusOneSpec n x a)
            ((n - 2 - 2) + 1) := by
          refine hrec.bind (fun r => ?_) (fun _ _ _ _ h => h)
          rcases r with _ | j
          · exact ((readoutComputableInMod_const (d := lcmModulus n)
                (none : Option (Fin n))).pad (Nat.zero_le 1)).weaken
              fun x a ha hspec hx01 => by
                rw [ha]
                have hx01' : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := by
                  revert hx01; cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> decide
                have hnot : ¬ (weight (x ∘ drop2) = 1 ∨ weight (x ∘ drop2) = n - 2 - 1) := hspec
                have hwd := weight_drop2 (by omega : 2 ≤ n) x
                change weight x = _ + _ + weight (x ∘ drop2) at hwd
                have hle_drop : weight (x ∘ drop2) ≤ n - 2 := weight_le_length (x ∘ drop2)
                simp only [ExactOneNMinusOneSpec]
                cases h0 : x ⟨0, by omega⟩
                · rw [← hx01', h0] at hwd
                  simp only [Bool.false_eq_true, ↓reduceIte] at hwd
                  omega
                · rw [← hx01', h0] at hwd
                  simp only [↓reduceIte] at hwd
                  omega
          · have hxor := (readoutComputableInMod_xor_of_two_dvd (n := n) h2dvd
              ⟨0, by omega⟩ (drop2 j)).map fun b =>
                if !b then some (⟨0, by omega⟩ : Fin n) else none
            exact hxor.weaken fun x a ha hspec hx01 => by
              rw [ha]
              dsimp only [Function.comp_apply]
              have hx01' : x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := by
                revert hx01; cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> decide
              have hwd := weight_drop2 (by omega : 2 ≤ n) x
              change weight x = _ + _ + weight (x ∘ drop2) at hwd
              obtain ⟨hw', hmaj'⟩ := hspec
              by_cases hxeq : x ⟨0, by omega⟩ = x (drop2 j)
              · have hb : (!(x ⟨0, by omega⟩ != x (drop2 j))) = true := by
                  rw [hxeq]; cases x (drop2 j) <;> rfl
                simp only [hb, ↓reduceIte]
                simp only [ExactOneNMinusOneSpec, isMajorityIndex_iff]
                rcases hmaj' with ⟨hgt, hj1⟩ | ⟨hlt, hj0⟩
                · have hx0 : x ⟨0, by omega⟩ = true := by rwa [hxeq]
                  have hw'n : weight (x ∘ drop2) = n - 3 := by omega
                  rw [← hx01', hx0, hw'n] at hwd
                  simp only [↓reduceIte] at hwd
                  exact ⟨Or.inr (by omega), Or.inl ⟨by omega, hx0⟩⟩
                · have hx0 : x ⟨0, by omega⟩ = false := by rwa [hxeq]
                  have hw'1 : weight (x ∘ drop2) = 1 := by omega
                  rw [← hx01', hx0, hw'1] at hwd
                  simp only [Bool.false_eq_true, ↓reduceIte] at hwd
                  exact ⟨Or.inl (by omega), Or.inr ⟨by omega, hx0⟩⟩
              · have hb : (!(x ⟨0, by omega⟩ != x (drop2 j))) = false := by
                  revert hxeq; cases x ⟨0, by omega⟩ <;> cases x (drop2 j) <;> decide
                simp only [hb, Bool.false_eq_true, ↓reduceIte, ExactOneNMinusOneSpec]
                rcases hmaj' with ⟨hgt, hj1⟩ | ⟨hlt, hj0⟩
                · dsimp only [Function.comp_apply] at hj1
                  have hx0 : x ⟨0, by omega⟩ = false := by
                    rw [hj1] at hxeq; revert hxeq; cases x ⟨0, by omega⟩ <;> decide
                  have hw'n : weight (x ∘ drop2) = n - 3 := by omega
                  rw [← hx01', hx0, hw'n] at hwd
                  simp only [Bool.false_eq_true, ↓reduceIte] at hwd
                  omega
                · dsimp only [Function.comp_apply] at hj0
                  have hx0 : x ⟨0, by omega⟩ = true := by
                    rw [hj0] at hxeq; revert hxeq; cases x ⟨0, by omega⟩ <;> decide
                  have hw'1 : weight (x ∘ drop2) = 1 := by omega
                  rw [← hx01', hx0, hw'1] at hwd
                  simp only [↓reduceIte] at hwd
                  omega
        rwa [show (n - 2 - 2) + 1 = n - 3 by omega] at hsub
      · -- Case `x 0 ≠ x 1`: run Algorithm 1 on `x' = x_{2..n-1}` (`n - 3` queries)
        have : NeZero (n - 2) := ⟨by omega⟩
        have hmod := (((readoutComputableInMod_mod_self (n - 2)).subinstance drop2).modulusLift
          (dvd_lcmModulus (m := n - 2) (n := n) (by omega) (by omega))).map
            fun (b : ZMod (n - 2)) => if b = 0 then some (⟨2, by omega⟩ : Fin n) else none
        exact hmod.weaken fun x a ha hx01 => by
          rw [ha]
          dsimp only [Function.comp_apply]
          rw [modFun_apply]
          have hx01' : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := by
            dsimp only at hx01
            revert hx01; cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> decide
          have hwd := weight_drop2 (by omega : 2 ≤ n) x
          change weight x = _ + _ + weight (x ∘ drop2) at hwd
          have h01sum : (if x ⟨0, by omega⟩ then 1 else 0) + (if x ⟨1, by omega⟩ then 1 else 0) =
              1 := by revert hx01'; cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> decide
          rw [h01sum] at hwd
          by_cases hb0 : (weight (x ∘ drop2) : ZMod (n - 2)) = 0
          · simp only [hb0, ↓reduceIte]
            have h0or := weight_eq_zero_or_of_mod_eq_zero (x ∘ drop2) hb0
            have hbit := bit_eq_of_weight_zero_or_full (x ∘ drop2) h0or ⟨0, by omega⟩
            simp only [ExactOneNMinusOneSpec, isMajorityIndex_iff]
            rcases hbit with ⟨hw0, hx2⟩ | ⟨hwn, hx2⟩
            · refine ⟨Or.inl (by omega), Or.inr ⟨by omega, ?_⟩⟩
              change x ⟨2 + 0, _⟩ = false at hx2; simpa using hx2
            · refine ⟨Or.inr (by omega), Or.inl ⟨by omega, ?_⟩⟩
              change x ⟨2 + 0, _⟩ = true at hx2; simpa using hx2
          · simp only [hb0, ↓reduceIte]
            simp only [ExactOneNMinusOneSpec]
            intro hor
            apply hb0
            rcases hor with hw1 | hwn
            · have : weight (x ∘ drop2) = 0 := by omega
              simp [this]
            · have : weight (x ∘ drop2) = n - 2 := by omega
              simp [this]
    rwa [show 1 + (n - 3) = n - 2 by omega] at hstep

/-- **Lemma 2** (`lemma:klone`, `R3.tex:624`): for `n ≥ 4`, `EXACT_{1,n-1}^n` is computable
in `n - 2` quantum queries. -/
theorem lemma_klone {n : ℕ} (hn : 4 ≤ n) :
    ExactQuantumComputableIn (exactPairFun n 1 (n - 1)) (n - 2) := by
  have h := (readoutSpecInMod_exactPair_one hn).toComputable_map
    (f := exactPairFun n 1 (n - 1)) Option.isSome fun x a ha => by
    rcases a with _ | i
    · simp only [ExactOneNMinusOneSpec, exactPairFun_apply, Option.isSome_none] at ha ⊢
      exact (decide_eq_false ha).symm
    · simp only [ExactOneNMinusOneSpec, exactPairFun_apply, Option.isSome_some] at ha ⊢
      exact (decide_eq_true ha.1).symm
  exact h.toComputable

end Lemma2

/-! ### Theorem 2 (`th:kl`, `R3.tex:659-661`) -/

section Theorem2

/-- **Theorem 2** (case `k = 0`, `R3.tex:659`): for `2 ≤ l ≤ n`,
`Q_E(EXACT_{0,l}^n) = max (n - 0) l - 1 = n - 1`. -/
theorem theorem_kl_zero {n l : ℕ} (hl2 : 2 ≤ l) (hln : l ≤ n) :
    exactQuantumQueryComplexity (exactPairFun n 0 l) = max (n - 0) l - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hmax : max (n - 0) l - 1 = n - 1 := by omega
  rw [hmax]
  refine le_antisymm (exactQuantumQueryComplexity_le (lemma_klzero hl2 hln)) ?_
  have hge := exactQuantumQueryComplexity_exactPair_ge (n := n) (k := 0) (l := l) (by omega) hln
  omega

/-- **Theorem 2** (case `k = 1, l = n - 1`, `R3.tex:659`): for `n ≥ 4`,
`Q_E(EXACT_{1,n-1}^n) = max (n - 1) (n - 1) - 1 = n - 2`. -/
theorem theorem_kl_one {n : ℕ} (hn : 4 ≤ n) :
    exactQuantumQueryComplexity (exactPairFun n 1 (n - 1)) = max (n - 1) (n - 1) - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hmax : max (n - 1) (n - 1) - 1 = n - 2 := by omega
  rw [hmax]
  refine le_antisymm (exactQuantumQueryComplexity_le (lemma_klone hn)) ?_
  have hge := exactQuantumQueryComplexity_exactPair_ge (n := n) (k := 1) (l := n - 1)
    (by omega) (by omega)
  omega

/-- **Theorem 2** (`th:kl`, `R3.tex:659-661`): if `l - k ≥ 2` and `l ≤ n`, then
`Q_E(EXACT_{k,l}^n) = max (n - k) l - 1` for `k = 0` and for `(k, l) = (1, n - 1)`. -/
theorem theorem_kl {n k l : ℕ} (hln : l ≤ n) (hdiff : k + 2 ≤ l)
    (hcase : k = 0 ∨ (k = 1 ∧ l = n - 1)) :
    exactQuantumQueryComplexity (exactPairFun n k l) = max (n - k) l - 1 := by
  rcases hcase with rfl | ⟨rfl, rfl⟩
  · exact theorem_kl_zero (by omega) hln
  · exact theorem_kl_one (by omega)

end Theorem2

/-! ### Formalization-note witness: necessity of modulus `d` independent of `n` -/

section FormalizationNote

/-- **Sharpness of the answer-register modulus**: for `n = 3`, two-bit XOR `x 0 ⊕ x 1` cannot be
computed in `1` query with the fixed literal modulus `d = 3` (`R3.tex:318`), even though it is
computable in `1` query at modulus `d = 2` (and hence at any even `d`). -/
theorem non_computable_xor_single_query_mod_three :
    ¬ ExactQuantumComputableInMod (n := 3) 3 (fun x : BitString 3 => x 0 != x 1) 1 := by
  classical
  rintro ⟨W, hW, hWdec, A, hA⟩
  let eAns : (Fin 3 × ZMod 3 × W) ≃ (Fin 3 × W) × ZMod 3 :=
    { toFun := fun (i, b, w) => ((i, w), b)
      invFun := fun ((i, w), b) => (i, b, w)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let F3 := fiberUnitary eAns (fun _ => qftEquiv 3)
  let η : ValueState (Fin 3) (ZMod 3) W := F3 (A.unitary 0 A.init)
  have hη_norm : ‖η‖ = 1 := by
    rw [F3.norm_map, (A.unitary 0).norm_map, A.norm_init]
  have hOhat : ∀ (x : BitString 3) (i : Fin 3) (b : ZMod 3) (w : W),
      (F3 (modAddOracle 3 x (F3.symm η))).ofLp (i, b, w) =
        (if x i then ZMod.stdAddChar b else 1) * η.ofLp (i, b, w) := fun x i b w => by
    rw [fiberUnitary_apply]
    change (qftEquiv 3 (WithLp.toLp 2 fun a =>
        (modAddOracle 3 x (F3.symm η)).ofLp (i, a, w))).ofLp b = _
    have hslice : (WithLp.toLp 2 fun a : ZMod 3 =>
        (modAddOracle 3 x (F3.symm η)).ofLp (i, a, w)) =
        modAddStep 3 (x i) ((qftEquiv 3).symm (WithLp.toLp 2 fun a => η.ofLp (i, a, w))) := by
      ext a
      rw [WithLp.ofLp_toLp, modAddOracle_apply, modAddStep_apply, fiberUnitary_symm_apply]
      rfl
    rw [hslice, qft_modAddStep_qft_symm]
  have hoverlap : ∀ (x : BitString 3),
      @inner ℂ _ _ (A.finalState (fun _ => false)) (A.finalState x) =
        ∑ i : Fin 3, ∑ b : ZMod 3,
          (if x i then ZMod.stdAddChar b else 1) * ((∑ w : W, ‖η.ofLp (i, b, w)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have hfin : ∀ y : BitString 3,
        A.finalState y = A.unitary 1 (F3.symm (F3 (modAddOracle 3 y (F3.symm η)))) := fun y => by
      change runValue (modAddStep 3) (fun s => (A.unitary s).toLinearIsometry) A.init y 1 = _
      rw [runValue_modAddStep_succ, runValue_modAddStep_zero]
      simp [η]
    rw [hfin, hfin, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
    have hfalse : F3 (modAddOracle 3 (fun _ => false) (F3.symm η)) = η := by
      ext ⟨i, b, w⟩; rw [hOhat]; simp
    rw [hfalse]
    simp only [PiLp.inner_apply, RCLike.inner_apply, hOhat]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    push_cast
    rw [Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_assoc, Complex.mul_conj']
  have hZMod3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hsumZMod3 : ∀ {α : Type} [AddCommMonoid α] (g : ZMod 3 → α),
      ∑ b : ZMod 3, g b = g 0 + g 1 + g 2 := fun g => by
    rw [hZMod3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc]
  have hchar_sum : (1 : ℂ) + ZMod.stdAddChar (1 : ZMod 3) + ZMod.stdAddChar (2 : ZMod 3) = 0 := by
    have hs := AddChar.sum_mulShift (1 : ZMod 3) (ZMod.isPrimitive_stdAddChar 3)
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, mul_one] at hs
    rw [hsumZMod3] at hs
    simpa using hs
  have hchar2 : ZMod.stdAddChar (2 : ZMod 3) = star (ZMod.stdAddChar (1 : ZMod 3)) := by
    rw [Complex.star_def, ← AddChar.map_neg_eq_conj, show -(1 : ZMod 3) = 2 by decide]
  have hre1 : (ZMod.stdAddChar (1 : ZMod 3)).re = -(1 / 2 : ℝ) := by
    have h := congrArg Complex.re hchar_sum
    rw [hchar2, Complex.add_re, Complex.add_re, Complex.one_re, Complex.star_def,
      Complex.conj_re, Complex.zero_re] at h
    linarith
  have hre2 : (ZMod.stdAddChar (2 : ZMod 3)).re = -(1 / 2 : ℝ) := by
    rw [hchar2, Complex.star_def, Complex.conj_re, hre1]
  let q (i : Fin 3) (b : ZMod 3) : ℝ := ∑ w : W, ‖η.ofLp (i, b, w)‖ ^ 2
  have hq_nonneg : ∀ i b, 0 ≤ q i b := fun i b => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq_sum : ∑ i : Fin 3, ∑ b : ZMod 3, q i b = 1 := by
    have hsq : ‖η‖ ^ 2 = 1 := by rw [hη_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at hsq
    simpa [q, Fintype.sum_prod_type] using hsq
  have hcoord_sum : ∀ i₀ : Fin 3, (fun x : BitString 3 => x 0 != x 1) (fun i => decide (i = i₀)) ≠
      (fun x : BitString 3 => x 0 != x 1) (fun _ => false) →
      q i₀ 1 + q i₀ 2 = 2 / 3 := fun i₀ hne => by
    have horth := inner_finalState_eq_zero_of_ne
      (x := fun _ => false) (y := fun i => decide (i = i₀)) hA hne.symm
    rw [hoverlap] at horth
    have hre := congrArg Complex.re horth
    rw [Complex.zero_re, Complex.re_sum] at hre
    have hterm : ∀ i : Fin 3,
        (∑ b : ZMod 3,
          (if decide (i = i₀) then ZMod.stdAddChar b else 1) * (q i b : ℂ)).re =
        if i = i₀ then q i 0 - (1 / 2 : ℝ) * (q i 1 + q i 2)
        else q i 0 + q i 1 + q i 2 := fun i => by
      rw [hsumZMod3]
      by_cases hi : i = i₀
      · subst hi
        simp only [decide_true, ↓reduceIte, AddChar.map_zero_eq_one, Complex.add_re,
          Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
          sub_zero, hre1, hre2]
        ring
      · simp [hi]
    have hre' : ∑ i : Fin 3,
        (if i = i₀ then q i 0 - (1 / 2 : ℝ) * (q i 1 + q i 2) else q i 0 + q i 1 + q i 2) = 0 := by
      have h1 : (∑ i : Fin 3,
          (∑ b : ZMod 3,
            (if decide (i = i₀) then ZMod.stdAddChar b else 1) * (q i b : ℂ)).re) = 0 := hre
      simpa only [hterm] using h1
    have htot : ∑ i : Fin 3, (q i 0 + q i 1 + q i 2) = 1 := by
      simpa [hsumZMod3] using hq_sum
    have hdiff : (∑ i : Fin 3, (q i 0 + q i 1 + q i 2)) -
        (∑ i : Fin 3,
          (if i = i₀ then q i 0 - (1 / 2 : ℝ) * (q i 1 + q i 2) else q i 0 + q i 1 + q i 2)) =
        (3 / 2 : ℝ) * (q i₀ 1 + q i₀ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i₀ (mem_univ _)]
      · simp only [↓reduceIte]; ring
      · intro i _ hi; simp [hi]
    linarith
  have h0 := hcoord_sum 0 (by decide)
  have h1 := hcoord_sum 1 (by decide)
  have hbound : (q 0 1 + q 0 2) + (q 1 1 + q 1 2) ≤ ∑ i : Fin 3, ∑ b : ZMod 3, q i b := by
    simp_rw [hsumZMod3, Fin.sum_univ_three]
    have := hq_nonneg 0 0; have := hq_nonneg 1 0; have := hq_nonneg 2 0
    have := hq_nonneg 2 1; have := hq_nonneg 2 2
    linarith
  linarith

end FormalizationNote

/-! ### Unconditional non-vacuity witnesses -/

section Witnesses

/-- Non-degenerate witness for Theorem 2 (`k = 0`, `n = 5, l = 3`): `Q_E(EXACT_{0,3}^5) = 4`. -/
theorem witness_theorem_kl_zero :
    exactQuantumQueryComplexity (exactPairFun 5 0 3) = 4 := by
  simpa using theorem_kl_zero (n := 5) (l := 3) (by omega) (by omega)

/-- Non-degenerate witness for Theorem 2 (`k = 1, l = n - 1`, `n = 6`): `Q_E(EXACT_{1,5}^6) = 4`. -/
theorem witness_theorem_kl_one :
    exactQuantumQueryComplexity (exactPairFun 6 1 5) = 4 := by
  simpa using theorem_kl_one (n := 6) (by omega)

end Witnesses

end Papers.arxiv_2303_10935
