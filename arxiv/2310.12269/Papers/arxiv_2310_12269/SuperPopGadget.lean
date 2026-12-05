module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section-6 Super-Popularity Gadget and Claim 10

Formalization of the Section-6 super-popularity gadget $I'$ and Claim 10
(`main.tex:564-581`) of Gergely Csáji and Frederik Glitzner, "Weakly-Popular and Super-Popular
Matchings with Ties and Their Connection to Stable Matchings" (`arXiv:2310.12269`).

## Main definitions

* `Papers.arxiv_2310_12269.addSuperGadget`: abstract gadget construction $I \mapsto I'$ adding
  $x', t' \in U'$ and $d_x, d_t \in W'$ with edges $(x, d_x), (x', d_x), (t, d_t), (t', d_t)$
  (`main.tex:564-566`).

## Main results

* `Papers.arxiv_2310_12269.super_claim10`: Claim 10 (`main.tex:568-581`).
-/

open Finset

namespace Papers.arxiv_2310_12269

public section

/-! ### Abstract Section-6 gadget (`main.tex:564-566`) -/

/-- The Section-6 super-popularity gadget $I'$ (`main.tex:564-566`):
adds `Sum.inr 0` ($x'$) and `Sum.inr 1` ($t'$) to $U$, adds `Sum.inr 0` ($d_x$) and
`Sum.inr 1` ($d_t$) to $W$, and adds four edges:
* `Sum.inr 0` = $(x, d_x)$ (tied with `e_xy` for $x$; strictly best for $d_x$),
* `Sum.inr 1` = $(x', d_x)$ (strictly second for $d_x$),
* `Sum.inr 2` = $(t, d_t)$ (strictly worst for $t$, via `+ 1` shift on original $U$-scores),
* `Sum.inr 3` = $(t', d_t)$ (tied with $(t, d_t)$ for $d_t$). -/
@[expose] def addSuperGadget {U W E : Type*} (I : PrefInstance U W E) (x t : U) (e_xy : E) :
    PrefInstance (U ⊕ Fin 2) (W ⊕ Fin 2) (E ⊕ Fin 4) where
  graph :=
    { uEnd := fun e => match e with
        | Sum.inl e₀ => Sum.inl (I.graph.uEnd e₀)
        | Sum.inr 0 => Sum.inl x
        | Sum.inr 1 => Sum.inr 0
        | Sum.inr 2 => Sum.inl t
        | Sum.inr 3 => Sum.inr 1
      wEnd := fun e => match e with
        | Sum.inl e₀ => Sum.inl (I.graph.wEnd e₀)
        | Sum.inr 0 => Sum.inr 0
        | Sum.inr 1 => Sum.inr 0
        | Sum.inr 2 => Sum.inr 1
        | Sum.inr 3 => Sum.inr 1 }
  valU := fun e => match e with
    | Sum.inl e₀ => I.valU e₀ + 1
    | Sum.inr 0 => I.valU e_xy + 1
    | Sum.inr 1 => 1
    | Sum.inr 2 => 0
    | Sum.inr 3 => 1
  valW := fun e => match e with
    | Sum.inl e₀ => I.valW e₀
    | Sum.inr 0 => 2
    | Sum.inr 1 => 1
    | Sum.inr 2 => 1
    | Sum.inr 3 => 1
  emptyU := fun u => match u with
    | Sum.inl u₀ => I.emptyU u₀ - 1
    | Sum.inr _ => -1
  emptyW := fun w => match w with
    | Sum.inl w₀ => I.emptyW w₀
    | Sum.inr _ => -1
  valU_nonneg := fun e => by
    rcases e with e₀ | k
    · linarith [I.valU_nonneg e₀]
    · fin_cases k <;> linarith [I.valU_nonneg e_xy]
  valW_nonneg := fun e => by
    rcases e with e₀ | k
    · exact I.valW_nonneg e₀
    · fin_cases k <;> norm_num
  emptyU_nonpos := fun u => by
    rcases u with u₀ | _
    · linarith [I.emptyU_nonpos u₀]
    · norm_num
  emptyW_nonpos := fun w => by
    rcases w with w₀ | _
    · exact I.emptyW_nonpos w₀
    · norm_num

@[simp] theorem addSuperGadget_uEnd_inl {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) (e : E) : (addSuperGadget I x t e_xy).graph.uEnd (Sum.inl e) =
      Sum.inl (I.graph.uEnd e) := rfl
@[simp] theorem addSuperGadget_uEnd_inr_0 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).graph.uEnd (Sum.inr 0) = Sum.inl x := rfl
@[simp] theorem addSuperGadget_uEnd_inr_1 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).graph.uEnd (Sum.inr 1) = Sum.inr 0 := rfl
@[simp] theorem addSuperGadget_uEnd_inr_2 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).graph.uEnd (Sum.inr 2) = Sum.inl t := rfl
@[simp] theorem addSuperGadget_uEnd_inr_3 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).graph.uEnd (Sum.inr 3) = Sum.inr 1 := rfl
@[simp] theorem addSuperGadget_wEnd_inl {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) (e : E) : (addSuperGadget I x t e_xy).graph.wEnd (Sum.inl e) =
      Sum.inl (I.graph.wEnd e) := rfl
@[simp] theorem addSuperGadget_wEnd_inr_0 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).graph.wEnd (Sum.inr 0) = Sum.inr 0 := rfl
@[simp] theorem addSuperGadget_wEnd_inr_1 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).graph.wEnd (Sum.inr 1) = Sum.inr 0 := rfl
@[simp] theorem addSuperGadget_wEnd_inr_2 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).graph.wEnd (Sum.inr 2) = Sum.inr 1 := rfl
@[simp] theorem addSuperGadget_wEnd_inr_3 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).graph.wEnd (Sum.inr 3) = Sum.inr 1 := rfl
@[simp] theorem addSuperGadget_valU_inl {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) (e : E) : (addSuperGadget I x t e_xy).valU (Sum.inl e) = I.valU e + 1 := rfl
@[simp] theorem addSuperGadget_valU_inr_0 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).valU (Sum.inr 0) = I.valU e_xy + 1 := rfl
@[simp] theorem addSuperGadget_valU_inr_1 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).valU (Sum.inr 1) = 1 := rfl
@[simp] theorem addSuperGadget_valU_inr_2 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).valU (Sum.inr 2) = 0 := rfl
@[simp] theorem addSuperGadget_valU_inr_3 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).valU (Sum.inr 3) = 1 := rfl
@[simp] theorem addSuperGadget_valW_inl {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) (e : E) : (addSuperGadget I x t e_xy).valW (Sum.inl e) = I.valW e := rfl
@[simp] theorem addSuperGadget_valW_inr_0 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).valW (Sum.inr 0) = 2 := rfl
@[simp] theorem addSuperGadget_valW_inr_1 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).valW (Sum.inr 1) = 1 := rfl
@[simp] theorem addSuperGadget_valW_inr_2 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).valW (Sum.inr 2) = 1 := rfl
@[simp] theorem addSuperGadget_valW_inr_3 {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) : (addSuperGadget I x t e_xy).valW (Sum.inr 3) = 1 := rfl
@[simp] theorem addSuperGadget_emptyU_inl {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) (u : U) : (addSuperGadget I x t e_xy).emptyU (Sum.inl u) = I.emptyU u - 1 := rfl
@[simp] theorem addSuperGadget_emptyU_inr {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) (k : Fin 2) : (addSuperGadget I x t e_xy).emptyU (Sum.inr k) = -1 := rfl
@[simp] theorem addSuperGadget_emptyW_inl {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) (w : W) : (addSuperGadget I x t e_xy).emptyW (Sum.inl w) = I.emptyW w := rfl
@[simp] theorem addSuperGadget_emptyW_inr {U W E : Type*} (I : PrefInstance U W E) (x t : U)
    (e_xy : E) (k : Fin 2) : (addSuperGadget I x t e_xy).emptyW (Sum.inr k) = -1 := rfl

/-- Strict acceptability is preserved by `addSuperGadget`. -/
theorem addSuperGadget_strictAcceptable {U W E : Type*} {I : PrefInstance U W E}
    (hSA : I.StrictAcceptable) (x t : U) (e_xy : E) :
    (addSuperGadget I x t e_xy).StrictAcceptable := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rcases e with e₀ | k
    · change I.emptyU (I.graph.uEnd e₀) - 1 < I.valU e₀ + 1
      linarith [I.emptyU_nonpos (I.graph.uEnd e₀), I.valU_nonneg e₀]
    · fin_cases k
      · change I.emptyU x - 1 < I.valU e_xy + 1
        linarith [I.emptyU_nonpos x, I.valU_nonneg e_xy]
      · change (-1 : ℝ) < 1; norm_num
      · change I.emptyU t - 1 < 0; linarith [I.emptyU_nonpos t]
      · change (-1 : ℝ) < 1; norm_num
  · rcases e with e₀ | k
    · exact hSA.w_lt e₀
    · fin_cases k
      · change (-1 : ℝ) < 2; norm_num
      · change (-1 : ℝ) < 1; norm_num
      · change (-1 : ℝ) < 1; norm_num
      · change (-1 : ℝ) < 1; norm_num

private lemma voteSuperU_le_one {U W E : Type*} (I : PrefInstance U W E)
    (M N : Finset E) (u : U) : I.voteSuperU M N u ≤ 1 := by
  by_cases h1 : I.graph.partnerU M u = I.graph.partnerU N u
  · rw [I.voteSuperU_eq_zero_of_eq h1]; norm_num
  · by_cases h2 : I.valOptU u (I.graph.partnerU N u) < I.valOptU u (I.graph.partnerU M u)
    · rw [I.voteSuperU_eq_one h1 h2]
    · rw [I.voteSuperU_eq_neg_one h1 (le_of_not_gt h2)]; norm_num

private lemma voteSuperW_le_one {U W E : Type*} (I : PrefInstance U W E)
    (M N : Finset E) (w : W) : I.voteSuperW M N w ≤ 1 := by
  by_cases h1 : I.graph.partnerW M w = I.graph.partnerW N w
  · rw [I.voteSuperW_eq_zero_of_eq h1]; norm_num
  · by_cases h2 : I.valOptW w (I.graph.partnerW N w) < I.valOptW w (I.graph.partnerW M w)
    · rw [I.voteSuperW_eq_one h1 h2]
    · rw [I.voteSuperW_eq_neg_one h1 (le_of_not_gt h2)]; norm_num

/-- Lower bound `-1 ≤ voteSuperW`. -/
theorem neg_one_le_voteSuperW {U W E : Type*} (I : PrefInstance U W E)
    (M N : Finset E) (w : W) : -1 ≤ I.voteSuperW M N w := by
  by_cases h1 : I.graph.partnerW M w = I.graph.partnerW N w
  · rw [I.voteSuperW_eq_zero_of_eq h1]; norm_num
  · by_cases h2 : I.valOptW w (I.graph.partnerW N w) < I.valOptW w (I.graph.partnerW M w)
    · rw [I.voteSuperW_eq_one h1 h2]; norm_num
    · rw [I.voteSuperW_eq_neg_one h1 (le_of_not_gt h2)]

/-! ### Vote-transfer helpers for strict original agents -/

/-- Super-popularity vote equals ordinary popularity vote on strict original $U$-agents. -/
theorem voteSuperU_eq_voteU_of_strict {U W E : Type*} {I : PrefInstance U W E}
    (hSA : I.StrictAcceptable)
    (hStrictU : ∀ e₁ e₂ : E, e₁ ≠ e₂ → I.graph.uEnd e₁ = I.graph.uEnd e₂ →
      I.valU e₁ ≠ I.valU e₂)
    {x t : U} {e_xy : E}
    {M' N' : Finset (E ⊕ Fin 4)} {M N : Finset E}
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N)
    {u : U}
    (hpM : (addSuperGadget I x t e_xy).graph.partnerU M' (Sum.inl u) =
      (I.graph.partnerU M u).map Sum.inl)
    (hpN : (addSuperGadget I x t e_xy).graph.partnerU N' (Sum.inl u) =
      (I.graph.partnerU N u).map Sum.inl) :
    (addSuperGadget I x t e_xy).voteSuperU M' N' (Sum.inl u) = I.voteU M N u := by
  let I' := addSuperGadget I x t e_xy
  cases hm : I.graph.partnerU M u with
  | none =>
    cases hn : I.graph.partnerU N u with
    | none =>
      rw [I'.voteSuperU_eq_zero_of_eq (by rw [hpM, hpN, hm, hn]),
        I.voteU_eq_zero_of_eq (by rw [hm, hn])]
    | some e₂ =>
      have hne : I'.graph.partnerU M' (Sum.inl u) ≠ I'.graph.partnerU N' (Sum.inl u) := by
        rw [hpM, hpN, hm, hn]; simp
      have hu₂ := ((I.graph.partnerU_eq_some_iff hN).1 hn).2
      rw [I'.voteSuperU_eq_neg_one hne (by
        rw [hpM, hpN, hm, hn]; simp only [Option.map_none, Option.map_some,
          PrefInstance.valOptU_none, PrefInstance.valOptU_some]
        change I.emptyU u - 1 ≤ I.valU e₂ + 1
        linarith [I.emptyU_nonpos u, I.valU_nonneg e₂]),
        I.voteU_eq_neg_one (by
          rw [hm, hn, PrefInstance.valOptU_none, PrefInstance.valOptU_some, ← hu₂]
          exact hSA.u_lt e₂)]
  | some e₁ =>
    have hu₁ := ((I.graph.partnerU_eq_some_iff hM).1 hm).2
    cases hn : I.graph.partnerU N u with
    | none =>
      have hne : I'.graph.partnerU M' (Sum.inl u) ≠ I'.graph.partnerU N' (Sum.inl u) := by
        rw [hpM, hpN, hm, hn]; simp
      rw [I'.voteSuperU_eq_one hne (by
        rw [hpM, hpN, hm, hn]; simp only [Option.map_none, Option.map_some,
          PrefInstance.valOptU_none, PrefInstance.valOptU_some]
        change I.emptyU u - 1 < I.valU e₁ + 1
        linarith [I.emptyU_nonpos u, I.valU_nonneg e₁]),
        I.voteU_eq_one (by
          rw [hm, hn, PrefInstance.valOptU_none, PrefInstance.valOptU_some, ← hu₁]
          exact hSA.u_lt e₁)]
    | some e₂ =>
      by_cases heq : e₁ = e₂
      · subst heq
        rw [I'.voteSuperU_eq_zero_of_eq (by rw [hpM, hpN, hm, hn]),
          I.voteU_eq_zero_of_eq (by rw [hm, hn])]
      · have hu₂ := ((I.graph.partnerU_eq_some_iff hN).1 hn).2
        have hvalNe : I.valU e₁ ≠ I.valU e₂ := hStrictU e₁ e₂ heq (hu₁.trans hu₂.symm)
        have hne : I'.graph.partnerU M' (Sum.inl u) ≠ I'.graph.partnerU N' (Sum.inl u) := by
          rw [hpM, hpN, hm, hn]; simp [heq]
        rcases lt_or_gt_of_ne hvalNe with hlt | hgt
        · rw [I'.voteSuperU_eq_neg_one hne (by
            rw [hpM, hpN, hm, hn]; simp only [Option.map_some, PrefInstance.valOptU_some]
            change I.valU e₁ + 1 ≤ I.valU e₂ + 1; linarith),
            I.voteU_eq_neg_one (by
              rw [hm, hn, PrefInstance.valOptU_some, PrefInstance.valOptU_some]; exact hlt)]
        · rw [I'.voteSuperU_eq_one hne (by
            rw [hpM, hpN, hm, hn]; simp only [Option.map_some, PrefInstance.valOptU_some]
            change I.valU e₂ + 1 < I.valU e₁ + 1; linarith),
            I.voteU_eq_one (by
              rw [hm, hn, PrefInstance.valOptU_some, PrefInstance.valOptU_some]; exact hgt)]

/-- Super-popularity vote equals ordinary popularity vote on strict original $W$-agents. -/
theorem voteSuperW_eq_voteW_of_strict {U W E : Type*} {I : PrefInstance U W E}
    (hSA : I.StrictAcceptable)
    (hStrictW : ∀ e₁ e₂ : E, e₁ ≠ e₂ → I.graph.wEnd e₁ = I.graph.wEnd e₂ →
      I.valW e₁ ≠ I.valW e₂)
    {x t : U} {e_xy : E}
    {M' N' : Finset (E ⊕ Fin 4)} {M N : Finset E}
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N)
    {w : W}
    (hpM : (addSuperGadget I x t e_xy).graph.partnerW M' (Sum.inl w) =
      (I.graph.partnerW M w).map Sum.inl)
    (hpN : (addSuperGadget I x t e_xy).graph.partnerW N' (Sum.inl w) =
      (I.graph.partnerW N w).map Sum.inl) :
    (addSuperGadget I x t e_xy).voteSuperW M' N' (Sum.inl w) = I.voteW M N w := by
  let I' := addSuperGadget I x t e_xy
  cases hm : I.graph.partnerW M w with
  | none =>
    cases hn : I.graph.partnerW N w with
    | none =>
      rw [I'.voteSuperW_eq_zero_of_eq (by rw [hpM, hpN, hm, hn]),
        I.voteW_eq_zero_of_eq (by rw [hm, hn])]
    | some e₂ =>
      have hne : I'.graph.partnerW M' (Sum.inl w) ≠ I'.graph.partnerW N' (Sum.inl w) := by
        rw [hpM, hpN, hm, hn]; simp
      have hw₂ := ((I.graph.partnerW_eq_some_iff hN).1 hn).2
      rw [I'.voteSuperW_eq_neg_one hne (by
        rw [hpM, hpN, hm, hn]; simp only [Option.map_none, Option.map_some,
          PrefInstance.valOptW_none, PrefInstance.valOptW_some]
        change I.emptyW w ≤ I.valW e₂; linarith [I.emptyW_nonpos w, I.valW_nonneg e₂]),
        I.voteW_eq_neg_one (by
          rw [hm, hn, PrefInstance.valOptW_none, PrefInstance.valOptW_some, ← hw₂]
          exact hSA.w_lt e₂)]
  | some e₁ =>
    have hw₁ := ((I.graph.partnerW_eq_some_iff hM).1 hm).2
    cases hn : I.graph.partnerW N w with
    | none =>
      have hne : I'.graph.partnerW M' (Sum.inl w) ≠ I'.graph.partnerW N' (Sum.inl w) := by
        rw [hpM, hpN, hm, hn]; simp
      rw [I'.voteSuperW_eq_one hne (by
        rw [hpM, hpN, hm, hn]; simp only [Option.map_none, Option.map_some,
          PrefInstance.valOptW_none, PrefInstance.valOptW_some]
        change I.emptyW w < I.valW e₁; rw [← hw₁]; exact hSA.w_lt e₁),
        I.voteW_eq_one (by
          rw [hm, hn, PrefInstance.valOptW_none, PrefInstance.valOptW_some, ← hw₁]
          exact hSA.w_lt e₁)]
    | some e₂ =>
      by_cases heq : e₁ = e₂
      · subst heq
        rw [I'.voteSuperW_eq_zero_of_eq (by rw [hpM, hpN, hm, hn]),
          I.voteW_eq_zero_of_eq (by rw [hm, hn])]
      · have hw₂ := ((I.graph.partnerW_eq_some_iff hN).1 hn).2
        have hvalNe : I.valW e₁ ≠ I.valW e₂ := hStrictW e₁ e₂ heq (hw₁.trans hw₂.symm)
        have hne : I'.graph.partnerW M' (Sum.inl w) ≠ I'.graph.partnerW N' (Sum.inl w) := by
          rw [hpM, hpN, hm, hn]; simp [heq]
        rcases lt_or_gt_of_ne hvalNe with hlt | hgt
        · rw [I'.voteSuperW_eq_neg_one hne (by
            rw [hpM, hpN, hm, hn]; simp only [Option.map_some, PrefInstance.valOptW_some]
            exact le_of_lt hlt),
            I.voteW_eq_neg_one (by
              rw [hm, hn, PrefInstance.valOptW_some, PrefInstance.valOptW_some]; exact hlt)]
        · rw [I'.voteSuperW_eq_one hne (by
            rw [hpM, hpN, hm, hn]; simp only [Option.map_some, PrefInstance.valOptW_some]
            exact hgt),
            I.voteW_eq_one (by
              rw [hm, hn, PrefInstance.valOptW_some, PrefInstance.valOptW_some]; exact hgt)]

/-! ### Claim 10 (`main.tex:568-581`) -/

/-- **Claim 10** (`main.tex:568-581`): if `addSuperGadget I x t e_xy` admits a super-popular
matching $M'$, then $I$ admits a popular matching $M$ avoiding `e_xy` and covering `t`. -/
theorem super_claim10 {U W E : Type*} [Fintype U] [Fintype W] [Finite E]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    (hStrictU : ∀ e₁ e₂ : E, e₁ ≠ e₂ → I.graph.uEnd e₁ = I.graph.uEnd e₂ →
      I.valU e₁ ≠ I.valU e₂)
    (hStrictW : ∀ e₁ e₂ : E, e₁ ≠ e₂ → I.graph.wEnd e₁ = I.graph.wEnd e₂ →
      I.valW e₁ ≠ I.valW e₂)
    {x z t : U} {y : W} {e_xy e_zy : E}
    (hxy_u : I.graph.uEnd e_xy = x) (hxy_w : I.graph.wEnd e_xy = y)
    (hzy_u : I.graph.uEnd e_zy = z) (hzy_w : I.graph.wEnd e_zy = y)
    (hxz : x ≠ z) (htx : t ≠ x)
    (hx_leaf : ∀ e : E, I.graph.uEnd e = x → e = e_xy)
    (hy_pref : I.valW e_xy < I.valW e_zy)
    (hz_pref : ∀ e : E, I.graph.uEnd e = z → e ≠ e_zy → I.valU e < I.valU e_zy)
    {M' : Finset (E ⊕ Fin 4)} (hPop' : (addSuperGadget I x t e_xy).IsSuperPopular M') :
    ∃ M : Finset E, I.IsPopular M ∧ e_xy ∉ M ∧ I.graph.MatchedU M t := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let I' := addSuperGadget I x t e_xy
  have hM' : I'.graph.IsMatching M' := hPop'.isMatching
  let M : Finset E := Finset.univ.filter fun e => Sum.inl e ∈ M'
  have hmemM : ∀ e : E, e ∈ M ↔ Sum.inl e ∈ M' := fun e => by simp [M]
  have hM : I.graph.IsMatching M := by
    refine ⟨fun e₁ h₁ e₂ h₂ hu => ?_, fun e₁ h₁ e₂ h₂ hw => ?_⟩
    · exact Sum.inl.inj (hM'.uEnd_inj _ ((hmemM _).1 h₁) _ ((hmemM _).1 h₂)
        (congrArg Sum.inl hu))
    · exact Sum.inl.inj (hM'.wEnd_inj _ ((hmemM _).1 h₁) _ ((hmemM _).1 h₂)
        (congrArg Sum.inl hw))
  -- Helper: `partnerW` on `Sum.inl w` in `M'` is `(partnerW M w).map Sum.inl`.
  have hpartW_M' : ∀ w : W, I'.graph.partnerW M' (Sum.inl w) = (I.graph.partnerW M w).map Sum.inl :=
    fun w => by
      cases hp : I.graph.partnerW M w with
      | none =>
        rw [Option.map_none, I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, heM', hew⟩
        rcases e with e₀ | k
        · exact (I.graph.partnerW_eq_none_iff.1 hp)
            (BipartiteGraph.matchedW_iff.2 ⟨e₀, (hmemM _).2 heM', Sum.inl.inj hew⟩)
        · fin_cases k <;> simp [I', addSuperGadget] at hew
      | some e₀ =>
        obtain ⟨he₀M, he₀w⟩ := (I.graph.partnerW_eq_some_iff hM).1 hp
        rw [Option.map_some]
        exact (I'.graph.partnerW_eq_some_iff hM').2 ⟨(hmemM _).1 he₀M, congrArg Sum.inl he₀w⟩
  -- Helper: any edge in `M'` with `uEnd = Sum.inl u` where `u ≠ x, t` is `Sum.inl e`.
  have hpartU_M'_ne : ∀ u : U, u ≠ x → u ≠ t →
      I'.graph.partnerU M' (Sum.inl u) = (I.graph.partnerU M u).map Sum.inl := fun u hux hut => by
    cases hp : I.graph.partnerU M u with
    | none =>
      rw [Option.map_none, I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
      rintro ⟨e, heM', heu⟩
      rcases e with e₀ | k
      · exact (I.graph.partnerU_eq_none_iff.1 hp)
          (BipartiteGraph.matchedU_iff.2 ⟨e₀, (hmemM _).2 heM', Sum.inl.inj heu⟩)
      · fin_cases k <;> simp [I', addSuperGadget, hux.symm, hut.symm] at heu
    | some e₀ =>
      obtain ⟨he₀M, he₀u⟩ := (I.graph.partnerU_eq_some_iff hM).1 hp
      rw [Option.map_some]
      exact (I'.graph.partnerU_eq_some_iff hM').2 ⟨(hmemM _).1 he₀M, congrArg Sum.inl he₀u⟩
  -- Step 10.1: `t` is covered in `M`.
  have ht_cov : I.graph.MatchedU M t := by
    by_contra ht_unm
    by_cases htdt : (Sum.inr 2 : E ⊕ Fin 4) ∈ M'
    · -- Swap `(t, d_t)` → `(t', d_t)`: `t` (+1), `t'` (-1), `d_t` (-1), sum = -1 < 0.
      have ht'dt_not : (Sum.inr 3 : E ⊕ Fin 4) ∉ M' := fun h3 => by
        have := hM'.wEnd_inj _ htdt _ h3 rfl; simp at this
      let N' : Finset (E ⊕ Fin 4) := insert (Sum.inr 3) (M'.erase (Sum.inr 2))
      have hN' : I'.graph.IsMatching N' := by
        refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
        · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
          · rfl
          · exfalso; rcases b with e₀ | k
            · simp [I', addSuperGadget] at hu
            · fin_cases k <;> simp [I', addSuperGadget] at hu
              exact ht'dt_not (mem_erase.1 hb').2
          · exfalso; rcases a with e₀ | k
            · simp [I', addSuperGadget] at hu
            · fin_cases k <;> simp [I', addSuperGadget] at hu
              exact ht'dt_not (mem_erase.1 ha').2
          · exact hM'.uEnd_inj a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hu
        · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
          · rfl
          · exfalso; rcases b with e₀ | k
            · simp [I', addSuperGadget] at hw
            · fin_cases k <;> simp [I', addSuperGadget] at hw
              · exact (mem_erase.1 hb').1 rfl
              · exact ht'dt_not (mem_erase.1 hb').2
          · exfalso; rcases a with e₀ | k
            · simp [I', addSuperGadget] at hw
            · fin_cases k <;> simp [I', addSuperGadget] at hw
              · exact (mem_erase.1 ha').1 rfl
              · exact ht'dt_not (mem_erase.1 ha').2
          · exact hM'.wEnd_inj a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hw
      have hU_out : ∀ u : U ⊕ Fin 2, u ≠ Sum.inl t → u ≠ Sum.inr 1 →
          I'.voteSuperU M' N' u = 0 := fun u hu1 hu2 => by
        apply I'.voteSuperU_eq_zero_of_eq
        cases hp : I'.graph.partnerU M' u with
        | none =>
          symm; rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heN', heu⟩
          rcases mem_insert.1 heN' with rfl | he'
          · exact hu2 heu.symm
          · exact (I'.graph.partnerU_eq_none_iff.1 hp)
              (BipartiteGraph.matchedU_iff.2 ⟨e, (mem_erase.1 he').2, heu⟩)
        | some e =>
          obtain ⟨heM', heu⟩ := (I'.graph.partnerU_eq_some_iff hM').1 hp
          symm; refine (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_of_mem (mem_erase.2
            ⟨fun h => hu1 (by subst h; exact heu.symm), heM'⟩), heu⟩
      have hW_out : ∀ w : W ⊕ Fin 2, w ≠ Sum.inr 1 → I'.voteSuperW M' N' w = 0 := fun w hw1 => by
        apply I'.voteSuperW_eq_zero_of_eq
        cases hp : I'.graph.partnerW M' w with
        | none =>
          symm; rw [I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e, heN', hew⟩
          rcases mem_insert.1 heN' with rfl | he'
          · exact hw1 hew.symm
          · exact (I'.graph.partnerW_eq_none_iff.1 hp)
              (BipartiteGraph.matchedW_iff.2 ⟨e, (mem_erase.1 he').2, hew⟩)
        | some e =>
          obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hp
          symm; refine (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_of_mem (mem_erase.2
            ⟨fun h => hw1 (by subst h; exact hew.symm), heM'⟩), hew⟩
      have hvt : I'.voteSuperU M' N' (Sum.inl t) ≤ 1 := voteSuperU_le_one I' M' N' (Sum.inl t)
      have hvt' : I'.voteSuperU M' N' (Sum.inr 1) = -1 := by
        have hpM : I'.graph.partnerU M' (Sum.inr 1) = none := by
          rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heM', heu⟩; rcases e with e₀ | k
          · simp [I', addSuperGadget] at heu
          · fin_cases k <;> simp [I', addSuperGadget] at heu
            exact ht'dt_not heM'
        have hpN : I'.graph.partnerU N' (Sum.inr 1) = some (Sum.inr 3) :=
          (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
        exact I'.voteSuperU_eq_neg_one (by rw [hpM, hpN]; simp)
          (by
            rw [hpM, hpN]
            simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
            change (-1 : ℝ) ≤ 1; norm_num)
      have hvdt : I'.voteSuperW M' N' (Sum.inr 1) = -1 := by
        have hpM : I'.graph.partnerW M' (Sum.inr 1) = some (Sum.inr 2) :=
          (I'.graph.partnerW_eq_some_iff hM').2 ⟨htdt, rfl⟩
        have hpN : I'.graph.partnerW N' (Sum.inr 1) = some (Sum.inr 3) :=
          (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
        exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp)
          (by
            rw [hpM, hpN]
            simp only [PrefInstance.valOptW_some]
            change (1 : ℝ) ≤ 1; norm_num)
      have hsumU : ∑ u : U ⊕ Fin 2, I'.voteSuperU M' N' u =
          I'.voteSuperU M' N' (Sum.inl t) + I'.voteSuperU M' N' (Sum.inr 1) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inl t, Sum.inr 1} : Finset (U ⊕ Fin 2)))
          (fun u _ hu => hU_out u (by intro h; exact hu (by simp [h]))
            (by intro h; exact hu (by simp [h])))]
        rw [Finset.sum_pair (by simp)]
      have hsumW : ∑ w : W ⊕ Fin 2, I'.voteSuperW M' N' w =
          I'.voteSuperW M' N' (Sum.inr 1) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inr 1} : Finset (W ⊕ Fin 2)))
          (fun w _ hw => hW_out w (by intro h; exact hw (by simp [h])))]
        simp
      have hd := hPop'.delta_nonneg N' hN'
      rw [I'.deltaVoteSuper_eq_sum_add, hsumU, hsumW] at hd
      linarith
    · -- `(t, d_t) ∉ M'` and `t` unmatched in `M`: swap `(t', d_t)` → `(t, d_t)`.
      have ht_unm' : ¬I'.graph.MatchedU M' (Sum.inl t) := by
        rw [BipartiteGraph.matchedU_iff]; rintro ⟨e, heM', heu⟩
        rcases e with e₀ | k
        · exact ht_unm (BipartiteGraph.matchedU_iff.2 ⟨e₀, (hmemM _).2 heM', Sum.inl.inj heu⟩)
        · fin_cases k <;> simp [I', addSuperGadget, htx.symm] at heu
          exact htdt heM'
      let N' : Finset (E ⊕ Fin 4) := insert (Sum.inr 2) (M'.erase (Sum.inr 3))
      have hN' : I'.graph.IsMatching N' := by
        refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
        · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
          · rfl
          · exact False.elim (ht_unm' (BipartiteGraph.matchedU_iff.2
              ⟨b, (mem_erase.1 hb').2, hu.symm⟩))
          · exact False.elim (ht_unm' (BipartiteGraph.matchedU_iff.2
              ⟨a, (mem_erase.1 ha').2, hu⟩))
          · exact hM'.uEnd_inj a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hu
        · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
          · rfl
          · exfalso; rcases b with e₀ | k
            · simp [I', addSuperGadget] at hw
            · fin_cases k <;> simp [I', addSuperGadget] at hw
              · exact htdt (mem_erase.1 hb').2
              · exact (mem_erase.1 hb').1 rfl
          · exfalso; rcases a with e₀ | k
            · simp [I', addSuperGadget] at hw
            · fin_cases k <;> simp [I', addSuperGadget] at hw
              · exact htdt (mem_erase.1 ha').2
              · exact (mem_erase.1 ha').1 rfl
          · exact hM'.wEnd_inj a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hw
      have hU_out : ∀ u : U ⊕ Fin 2, u ≠ Sum.inl t → u ≠ Sum.inr 1 →
          I'.voteSuperU M' N' u = 0 := fun u hu1 hu2 => by
        apply I'.voteSuperU_eq_zero_of_eq
        cases hp : I'.graph.partnerU M' u with
        | none =>
          symm; rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heN', heu⟩
          rcases mem_insert.1 heN' with rfl | he'
          · exact hu1 heu.symm
          · exact (I'.graph.partnerU_eq_none_iff.1 hp)
              (BipartiteGraph.matchedU_iff.2 ⟨e, (mem_erase.1 he').2, heu⟩)
        | some e =>
          obtain ⟨heM', heu⟩ := (I'.graph.partnerU_eq_some_iff hM').1 hp
          symm; refine (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_of_mem (mem_erase.2
            ⟨fun h => hu2 (by subst h; exact heu.symm), heM'⟩), heu⟩
      have hW_out : ∀ w : W ⊕ Fin 2, w ≠ Sum.inr 1 → I'.voteSuperW M' N' w = 0 := fun w hw1 => by
        apply I'.voteSuperW_eq_zero_of_eq
        cases hp : I'.graph.partnerW M' w with
        | none =>
          symm; rw [I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e, heN', hew⟩
          rcases mem_insert.1 heN' with rfl | he'
          · exact hw1 hew.symm
          · exact (I'.graph.partnerW_eq_none_iff.1 hp)
              (BipartiteGraph.matchedW_iff.2 ⟨e, (mem_erase.1 he').2, hew⟩)
        | some e =>
          obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hp
          symm; refine (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_of_mem (mem_erase.2
            ⟨fun h => hw1 (by subst h; exact hew.symm), heM'⟩), hew⟩
      have hvt : I'.voteSuperU M' N' (Sum.inl t) = -1 := by
        have hpM : I'.graph.partnerU M' (Sum.inl t) = none :=
          I'.graph.partnerU_eq_none_iff.2 ht_unm'
        have hpN : I'.graph.partnerU N' (Sum.inl t) = some (Sum.inr 2) :=
          (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
        exact I'.voteSuperU_eq_neg_one (by rw [hpM, hpN]; simp)
          (by
            rw [hpM, hpN]
            simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
            change I.emptyU t - 1 ≤ 0; linarith [I.emptyU_nonpos t])
      have hvt' : I'.voteSuperU M' N' (Sum.inr 1) ≤ 1 := voteSuperU_le_one I' M' N' (Sum.inr 1)
      have hvdt : I'.voteSuperW M' N' (Sum.inr 1) = -1 := by
        have hpN : I'.graph.partnerW N' (Sum.inr 1) = some (Sum.inr 2) :=
          (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
        cases hpM : I'.graph.partnerW M' (Sum.inr 1) with
        | none =>
          exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp)
            (by
              rw [hpM, hpN]
              simp only [PrefInstance.valOptW_none, PrefInstance.valOptW_some]
              change (-1 : ℝ) ≤ 1; norm_num)
        | some e =>
          obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hpM
          have he3 : e = Sum.inr 3 := by
            rcases e with e₀ | k
            · simp [I', addSuperGadget] at hew
            · fin_cases k <;> simp [I', addSuperGadget] at hew
              · exact absurd heM' htdt
              · rfl
          subst he3
          exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp)
            (by
              rw [hpM, hpN]
              simp only [PrefInstance.valOptW_some]
              change (1 : ℝ) ≤ 1; norm_num)
      have hsumU : ∑ u : U ⊕ Fin 2, I'.voteSuperU M' N' u =
          I'.voteSuperU M' N' (Sum.inl t) + I'.voteSuperU M' N' (Sum.inr 1) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inl t, Sum.inr 1} : Finset (U ⊕ Fin 2)))
          (fun u _ hu => hU_out u (by intro h; exact hu (by simp [h]))
            (by intro h; exact hu (by simp [h])))]
        rw [Finset.sum_pair (by simp)]
      have hsumW : ∑ w : W ⊕ Fin 2, I'.voteSuperW M' N' w =
          I'.voteSuperW M' N' (Sum.inr 1) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inr 1} : Finset (W ⊕ Fin 2)))
          (fun w _ hw => hW_out w (by intro h; exact hw (by simp [h])))]
        simp
      have hd := hPop'.delta_nonneg N' hN'
      rw [I'.deltaVoteSuper_eq_sum_add, hsumU, hsumW] at hd
      linarith
  -- From `ht_cov`, `(t, d_t) = Sum.inr 2 ∉ M'`.
  have htdt_not : (Sum.inr 2 : E ⊕ Fin 4) ∉ M' := fun h2 => by
    rw [BipartiteGraph.matchedU_iff] at ht_cov
    obtain ⟨et, hetM, hetu⟩ := ht_cov
    have := hM'.uEnd_inj _ ((hmemM _).1 hetM) _ h2 (congrArg Sum.inl hetu); simp at this
  -- Step 10.2: `e_xy ∉ M`.
  have hxy_not : e_xy ∉ M := by
    intro hxyM
    have hxyM' : Sum.inl e_xy ∈ M' := (hmemM _).1 hxyM
    have hxdx_not : (Sum.inr 0 : E ⊕ Fin 4) ∉ M' := fun h0 => by
      have := hM'.uEnd_inj _ hxyM' _ h0 (congrArg Sum.inl hxy_u); simp at this
    have hzy_not : Sum.inl e_zy ∉ M' := fun hzy => by
      have := hM'.wEnd_inj _ hxyM' _ hzy (congrArg Sum.inl (hxy_w.trans hzy_w.symm))
      exact hxz (by rw [← hxy_u, Sum.inl.inj this, hzy_u])
    cases hpz : I'.graph.partnerU M' (Sum.inl z) with
    | none =>
      -- `z` unmatched in `M'`: swap `(x, y)` → `(z, y)`.
      let N' : Finset (E ⊕ Fin 4) := insert (Sum.inl e_zy) (M'.erase (Sum.inl e_xy))
      have hN' : I'.graph.IsMatching N' := by
        refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
        · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
          · rfl
          · exact False.elim ((I'.graph.partnerU_eq_none_iff.1 hpz)
              (BipartiteGraph.matchedU_iff.2 ⟨b, (mem_erase.1 hb').2,
                by rw [← hu]; exact congrArg Sum.inl hzy_u⟩))
          · exact False.elim ((I'.graph.partnerU_eq_none_iff.1 hpz)
              (BipartiteGraph.matchedU_iff.2 ⟨a, (mem_erase.1 ha').2,
                by rw [hu]; exact congrArg Sum.inl hzy_u⟩))
          · exact hM'.uEnd_inj a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hu
        · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
          · rfl
          · exfalso
            have hEq := hM'.wEnd_inj _ hxyM' b (mem_erase.1 hb').2
              (by rw [← hw]; exact congrArg Sum.inl (hxy_w.trans hzy_w.symm))
            exact (mem_erase.1 hb').1 hEq.symm
          · exfalso
            have hEq := hM'.wEnd_inj _ hxyM' a (mem_erase.1 ha').2
              (by rw [hw]; exact congrArg Sum.inl (hxy_w.trans hzy_w.symm))
            exact (mem_erase.1 ha').1 hEq.symm
          · exact hM'.wEnd_inj a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hw
      have hU_out : ∀ u : U ⊕ Fin 2, u ≠ Sum.inl x → u ≠ Sum.inl z →
          I'.voteSuperU M' N' u = 0 := fun u hu1 hu2 => by
        apply I'.voteSuperU_eq_zero_of_eq
        cases hp : I'.graph.partnerU M' u with
        | none =>
          symm; rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heN', heu⟩
          rcases mem_insert.1 heN' with rfl | he'
          · exact hu2 (by rw [← heu]; exact congrArg Sum.inl hzy_u)
          · exact (I'.graph.partnerU_eq_none_iff.1 hp)
              (BipartiteGraph.matchedU_iff.2 ⟨e, (mem_erase.1 he').2, heu⟩)
        | some e =>
          obtain ⟨heM', heu⟩ := (I'.graph.partnerU_eq_some_iff hM').1 hp
          symm; refine (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_of_mem (mem_erase.2
            ⟨fun h => hu1 (by subst h; rw [← heu]; exact congrArg Sum.inl hxy_u), heM'⟩), heu⟩
      have hW_out : ∀ w : W ⊕ Fin 2, w ≠ Sum.inl y → I'.voteSuperW M' N' w = 0 := fun w hw1 => by
        apply I'.voteSuperW_eq_zero_of_eq
        cases hp : I'.graph.partnerW M' w with
        | none =>
          symm; rw [I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e, heN', hew⟩
          rcases mem_insert.1 heN' with rfl | he'
          · exact hw1 (by rw [← hew]; exact congrArg Sum.inl hzy_w)
          · exact (I'.graph.partnerW_eq_none_iff.1 hp)
              (BipartiteGraph.matchedW_iff.2 ⟨e, (mem_erase.1 he').2, hew⟩)
        | some e =>
          obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hp
          symm; refine (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_of_mem (mem_erase.2
            ⟨fun h => hw1 (by subst h; rw [← hew]; exact congrArg Sum.inl hxy_w), heM'⟩), hew⟩
      have hvx : I'.voteSuperU M' N' (Sum.inl x) ≤ 1 := voteSuperU_le_one I' M' N' (Sum.inl x)
      have hvz : I'.voteSuperU M' N' (Sum.inl z) = -1 := by
        have hpN : I'.graph.partnerU N' (Sum.inl z) = some (Sum.inl e_zy) :=
          (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_self _ _, congrArg Sum.inl hzy_u⟩
        exact I'.voteSuperU_eq_neg_one (by rw [hpz, hpN]; simp)
          (by
            rw [hpz, hpN]
            simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
            change I.emptyU z - 1 ≤ I.valU e_zy + 1
            linarith [I.emptyU_nonpos z, I.valU_nonneg e_zy])
      have hvy : I'.voteSuperW M' N' (Sum.inl y) = -1 := by
        have hpM : I'.graph.partnerW M' (Sum.inl y) = some (Sum.inl e_xy) :=
          (I'.graph.partnerW_eq_some_iff hM').2 ⟨hxyM', congrArg Sum.inl hxy_w⟩
        have hpN : I'.graph.partnerW N' (Sum.inl y) = some (Sum.inl e_zy) :=
          (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_self _ _, congrArg Sum.inl hzy_w⟩
        have hne : e_xy ≠ e_zy := fun h => hxz (by rw [← hxy_u, h, hzy_u])
        exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp [hne])
          (by
            rw [hpM, hpN]
            simp only [PrefInstance.valOptW_some]
            exact le_of_lt hy_pref)
      have hsumU : ∑ u : U ⊕ Fin 2, I'.voteSuperU M' N' u =
          I'.voteSuperU M' N' (Sum.inl x) + I'.voteSuperU M' N' (Sum.inl z) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inl x, Sum.inl z} : Finset (U ⊕ Fin 2)))
          (fun u _ hu => hU_out u (by intro h; exact hu (by simp [h]))
            (by intro h; exact hu (by simp [h])))]
        rw [Finset.sum_pair (by simp [hxz])]
      have hsumW : ∑ w : W ⊕ Fin 2, I'.voteSuperW M' N' w = I'.voteSuperW M' N' (Sum.inl y) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inl y} : Finset (W ⊕ Fin 2)))
          (fun w _ hw => hW_out w (by intro h; exact hw (by simp [h])))]
        simp
      have hd := hPop'.delta_nonneg N' hN'
      rw [I'.deltaVoteSuper_eq_sum_add, hsumU, hsumW] at hd
      linarith
    | some ez' =>
      -- `z` matched to `ez' = Sum.inl e_z ∈ M'`: replace `{x'-d_x, x-y, e_z}` with `{x-d_x, z-y}`.
      obtain ⟨hez'M', hez'u⟩ := (I'.graph.partnerU_eq_some_iff hM').1 hpz
      have hez_inl : ∃ e_z : E, ez' = Sum.inl e_z := by
        rcases ez' with e_z | k
        · exact ⟨e_z, rfl⟩
        · fin_cases k
          · exact absurd (Sum.inl.inj hez'u) hxz
          · exact absurd hez'u (by simp [I', addSuperGadget])
          · exact absurd hez'M' htdt_not
          · exact absurd hez'u (by simp [I', addSuperGadget])
      obtain ⟨e_z, rfl⟩ := hez_inl
      have hez_u : I.graph.uEnd e_z = z := Sum.inl.inj hez'u
      have hez_ne_zy : e_z ≠ e_zy := fun h => hzy_not (h ▸ hez'M')
      have hwz_ne_y : I.graph.wEnd e_z ≠ y := fun h => by
        have := hM'.wEnd_inj _ hxyM' _ hez'M' (congrArg Sum.inl (hxy_w.trans h.symm))
        exact hxz (by rw [← hxy_u, Sum.inl.inj this, hez_u])
      let M0 : Finset (E ⊕ Fin 4) :=
        ((M'.erase (Sum.inr 1)).erase (Sum.inl e_xy)).erase (Sum.inl e_z)
      let N' : Finset (E ⊕ Fin 4) := insert (Sum.inr 0) (insert (Sum.inl e_zy) M0)
      have hM0_sub : ∀ e ∈ M0, e ∈ M' ∧ e ≠ Sum.inr 1 ∧ e ≠ Sum.inl e_xy ∧ e ≠ Sum.inl e_z :=
        fun e he => by
          simp only [M0, mem_erase] at he
          exact ⟨he.2.2.2, he.2.2.1, he.2.1, he.1⟩
      have hN' : I'.graph.IsMatching N' := by
        refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
        · rcases mem_insert.1 ha with rfl | ha1 <;> rcases mem_insert.1 hb with rfl | hb1
          · rfl
          · rcases mem_insert.1 hb1 with rfl | hb0
            · exact False.elim (hxz (Sum.inl.inj (hu.trans (congrArg Sum.inl hzy_u))))
            · obtain ⟨hbM', _, hbxy, _⟩ := hM0_sub b hb0
              exact False.elim (hbxy (hM'.uEnd_inj b hbM' _ hxyM'
                (hu.symm.trans (congrArg Sum.inl hxy_u.symm))))
          · rcases mem_insert.1 ha1 with rfl | ha0
            · exact False.elim (hxz (Sum.inl.inj (hu.symm.trans (congrArg Sum.inl hzy_u))))
            · obtain ⟨haM', _, haxy, _⟩ := hM0_sub a ha0
              exact False.elim (haxy (hM'.uEnd_inj a haM' _ hxyM'
                (hu.trans (congrArg Sum.inl hxy_u.symm))))
          · rcases mem_insert.1 ha1 with rfl | ha0 <;> rcases mem_insert.1 hb1 with rfl | hb0
            · rfl
            · obtain ⟨hbM', _, _, hbz⟩ := hM0_sub b hb0
              exact False.elim (hbz (hM'.uEnd_inj b hbM' _ hez'M'
                (hu.symm.trans (congrArg Sum.inl (hzy_u.trans hez_u.symm)))))
            · obtain ⟨haM', _, _, haz⟩ := hM0_sub a ha0
              exact False.elim (haz (hM'.uEnd_inj a haM' _ hez'M'
                (hu.trans (congrArg Sum.inl (hzy_u.trans hez_u.symm)))))
            · exact hM'.uEnd_inj a (hM0_sub a ha0).1 b (hM0_sub b hb0).1 hu
        · rcases mem_insert.1 ha with rfl | ha1 <;> rcases mem_insert.1 hb with rfl | hb1
          · rfl
          · rcases mem_insert.1 hb1 with rfl | hb0
            · simp [I', addSuperGadget] at hw
            · obtain ⟨hbM', hb1', _, _⟩ := hM0_sub b hb0
              rcases b with e₀ | k
              · simp [I', addSuperGadget] at hw
              · fin_cases k <;> simp [I', addSuperGadget] at hw
                · exact absurd hbM' hxdx_not
                · exact absurd rfl hb1'
          · rcases mem_insert.1 ha1 with rfl | ha0
            · simp [I', addSuperGadget] at hw
            · obtain ⟨haM', ha1', _, _⟩ := hM0_sub a ha0
              rcases a with e₀ | k
              · simp [I', addSuperGadget] at hw
              · fin_cases k <;> simp [I', addSuperGadget] at hw
                · exact absurd haM' hxdx_not
                · exact absurd rfl ha1'
          · rcases mem_insert.1 ha1 with rfl | ha0 <;> rcases mem_insert.1 hb1 with rfl | hb0
            · rfl
            · obtain ⟨hbM', _, hbxy, _⟩ := hM0_sub b hb0
              exact False.elim (hbxy (hM'.wEnd_inj b hbM' _ hxyM'
                (hw.symm.trans (congrArg Sum.inl (hzy_w.trans hxy_w.symm)))))
            · obtain ⟨haM', _, haxy, _⟩ := hM0_sub a ha0
              exact False.elim (haxy (hM'.wEnd_inj a haM' _ hxyM'
                (hw.trans (congrArg Sum.inl (hzy_w.trans hxy_w.symm)))))
            · exact hM'.wEnd_inj a (hM0_sub a ha0).1 b (hM0_sub b hb0).1 hw
      have hU_out : ∀ u : U ⊕ Fin 2, u ≠ Sum.inl x → u ≠ Sum.inl z → u ≠ Sum.inr 0 →
          I'.voteSuperU M' N' u = 0 := fun u hu1 hu2 hu3 => by
        apply I'.voteSuperU_eq_zero_of_eq
        cases hp : I'.graph.partnerU M' u with
        | none =>
          symm; rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heN', heu⟩
          rcases mem_insert.1 heN' with rfl | he1
          · exact hu1 heu.symm
          · rcases mem_insert.1 he1 with rfl | he0
            · exact hu2 (by rw [← heu]; exact congrArg Sum.inl hzy_u)
            · exact (I'.graph.partnerU_eq_none_iff.1 hp)
                (BipartiteGraph.matchedU_iff.2 ⟨e, (hM0_sub e he0).1, heu⟩)
        | some e =>
          obtain ⟨heM', heu⟩ := (I'.graph.partnerU_eq_some_iff hM').1 hp
          have heM0 : e ∈ M0 := by
            simp only [M0, mem_erase]
            refine ⟨fun h => hu2 (by subst h; exact heu.symm.trans hez'u),
              fun h => hu1 (by subst h; exact heu.symm.trans (congrArg Sum.inl hxy_u)),
              fun h => hu3 (by subst h; exact heu.symm), heM'⟩
          symm; exact (I'.graph.partnerU_eq_some_iff hN').2
            ⟨mem_insert_of_mem (mem_insert_of_mem heM0), heu⟩
      have hW_out : ∀ w : W ⊕ Fin 2, w ≠ Sum.inl y → w ≠ Sum.inl (I.graph.wEnd e_z) →
          w ≠ Sum.inr 0 → I'.voteSuperW M' N' w = 0 := fun w hw1 hw2 hw3 => by
        apply I'.voteSuperW_eq_zero_of_eq
        cases hp : I'.graph.partnerW M' w with
        | none =>
          symm; rw [I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e, heN', hew⟩
          rcases mem_insert.1 heN' with rfl | he1
          · exact hw3 hew.symm
          · rcases mem_insert.1 he1 with rfl | he0
            · exact hw1 (by rw [← hew]; exact congrArg Sum.inl hzy_w)
            · exact (I'.graph.partnerW_eq_none_iff.1 hp)
                (BipartiteGraph.matchedW_iff.2 ⟨e, (hM0_sub e he0).1, hew⟩)
        | some e =>
          obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hp
          have heM0 : e ∈ M0 := by
            simp only [M0, mem_erase]
            refine ⟨fun h => hw2 (by subst h; exact hew.symm),
              fun h => hw1 (by subst h; exact hew.symm.trans (congrArg Sum.inl hxy_w)),
              fun h => hw3 (by subst h; exact hew.symm), heM'⟩
          symm; exact (I'.graph.partnerW_eq_some_iff hN').2
            ⟨mem_insert_of_mem (mem_insert_of_mem heM0), hew⟩
      -- Compute the 6 votes: `x` (-1), `z` (-1), `x'` (≤1), `y` (-1), `wEnd e_z` (≤1), `d_x` (-1).
      have hvx : I'.voteSuperU M' N' (Sum.inl x) = -1 := by
        have hpM : I'.graph.partnerU M' (Sum.inl x) = some (Sum.inl e_xy) :=
          (I'.graph.partnerU_eq_some_iff hM').2 ⟨hxyM', congrArg Sum.inl hxy_u⟩
        have hpN : I'.graph.partnerU N' (Sum.inl x) = some (Sum.inr 0) :=
          (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
        exact I'.voteSuperU_eq_neg_one (by rw [hpM, hpN]; simp)
          (by
            rw [hpM, hpN]
            simp only [PrefInstance.valOptU_some]
            change I.valU e_xy + 1 ≤ I.valU e_xy + 1; linarith)
      have hvz : I'.voteSuperU M' N' (Sum.inl z) = -1 := by
        have hpN : I'.graph.partnerU N' (Sum.inl z) = some (Sum.inl e_zy) :=
          (I'.graph.partnerU_eq_some_iff hN').2
            ⟨mem_insert_of_mem (mem_insert_self _ _), congrArg Sum.inl hzy_u⟩
        exact I'.voteSuperU_eq_neg_one (by rw [hpz, hpN]; simp [hez_ne_zy])
          (by
            rw [hpz, hpN]
            simp only [PrefInstance.valOptU_some]
            change I.valU e_z + 1 ≤ I.valU e_zy + 1
            linarith [hz_pref e_z hez_u hez_ne_zy])
      have hvx' : I'.voteSuperU M' N' (Sum.inr 0) ≤ 1 := voteSuperU_le_one I' M' N' (Sum.inr 0)
      have hvy : I'.voteSuperW M' N' (Sum.inl y) = -1 := by
        have hpM : I'.graph.partnerW M' (Sum.inl y) = some (Sum.inl e_xy) :=
          (I'.graph.partnerW_eq_some_iff hM').2 ⟨hxyM', congrArg Sum.inl hxy_w⟩
        have hpN : I'.graph.partnerW N' (Sum.inl y) = some (Sum.inl e_zy) :=
          (I'.graph.partnerW_eq_some_iff hN').2
            ⟨mem_insert_of_mem (mem_insert_self _ _), congrArg Sum.inl hzy_w⟩
        have hne : e_xy ≠ e_zy := fun h => hxz (by rw [← hxy_u, h, hzy_u])
        exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp [hne])
          (by
            rw [hpM, hpN]
            simp only [PrefInstance.valOptW_some]
            exact le_of_lt hy_pref)
      have hvwz : I'.voteSuperW M' N' (Sum.inl (I.graph.wEnd e_z)) ≤ 1 :=
        voteSuperW_le_one I' M' N' _
      have hvdx : I'.voteSuperW M' N' (Sum.inr 0) = -1 := by
        have hpN : I'.graph.partnerW N' (Sum.inr 0) = some (Sum.inr 0) :=
          (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
        cases hpM : I'.graph.partnerW M' (Sum.inr 0) with
        | none =>
          exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp)
            (by
              rw [hpM, hpN]
              simp only [PrefInstance.valOptW_none, PrefInstance.valOptW_some]
              change (-1 : ℝ) ≤ 2; norm_num)
        | some e =>
          obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hpM
          have he1 : e = Sum.inr 1 := by
            rcases e with e₀ | k
            · simp [I', addSuperGadget] at hew
            · fin_cases k <;> simp [I', addSuperGadget] at hew
              · exact absurd heM' hxdx_not
              · rfl
          subst he1
          exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp)
            (by
              rw [hpM, hpN]
              simp only [PrefInstance.valOptW_some]
              change (1 : ℝ) ≤ 2; norm_num)
      have hsumU : ∑ u : U ⊕ Fin 2, I'.voteSuperU M' N' u =
          I'.voteSuperU M' N' (Sum.inl x) + I'.voteSuperU M' N' (Sum.inl z) +
          I'.voteSuperU M' N' (Sum.inr 0) := by
        let SU : Finset (U ⊕ Fin 2) := {Sum.inl x, Sum.inl z, Sum.inr 0}
        rw [← Finset.sum_subset (Finset.subset_univ SU) (fun u _ hu => hU_out u
          (by intro h; exact hu (by simp [SU, h])) (by intro h; exact hu (by simp [SU, h]))
          (by intro h; exact hu (by simp [SU, h])))]
        simp only [SU]
        rw [Finset.sum_insert (by simp [hxz]), Finset.sum_pair (by simp)]; ring
      have hsumW : ∑ w : W ⊕ Fin 2, I'.voteSuperW M' N' w =
          I'.voteSuperW M' N' (Sum.inl y) + I'.voteSuperW M' N' (Sum.inl (I.graph.wEnd e_z)) +
          I'.voteSuperW M' N' (Sum.inr 0) := by
        let SW : Finset (W ⊕ Fin 2) := {Sum.inl y, Sum.inl (I.graph.wEnd e_z), Sum.inr 0}
        rw [← Finset.sum_subset (Finset.subset_univ SW) (fun w _ hw => hW_out w
          (by intro h; exact hw (by simp [SW, h])) (by intro h; exact hw (by simp [SW, h]))
          (by intro h; exact hw (by simp [SW, h])))]
        simp only [SW]
        rw [Finset.sum_insert (by simp [hwz_ne_y.symm]), Finset.sum_pair (by simp)]; ring
      have hd := hPop'.delta_nonneg N' hN'
      rw [I'.deltaVoteSuper_eq_sum_add, hsumU, hsumW] at hd
      linarith
  -- Step 10.3: `(t', d_t) ∈ M'` and `(x, d_x) ∈ M'`.
  have ht'dt : (Sum.inr 3 : E ⊕ Fin 4) ∈ M' := by
    by_contra h3
    let N' : Finset (E ⊕ Fin 4) := insert (Sum.inr 3) M'
    have hN' : I'.graph.IsMatching N' := by
      refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
      · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · rfl
        · rcases b with e₀ | k
          · simp [I', addSuperGadget] at hu
          · fin_cases k <;> simp [I', addSuperGadget] at hu; exact absurd hb' h3
        · rcases a with e₀ | k
          · simp [I', addSuperGadget] at hu
          · fin_cases k <;> simp [I', addSuperGadget] at hu; exact absurd ha' h3
        · exact hM'.uEnd_inj a ha' b hb' hu
      · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · rfl
        · rcases b with e₀ | k
          · simp [I', addSuperGadget] at hw
          · fin_cases k <;> simp [I', addSuperGadget] at hw
            · exact absurd hb' htdt_not
            · exact absurd hb' h3
        · rcases a with e₀ | k
          · simp [I', addSuperGadget] at hw
          · fin_cases k <;> simp [I', addSuperGadget] at hw
            · exact absurd ha' htdt_not
            · exact absurd ha' h3
        · exact hM'.wEnd_inj a ha' b hb' hw
    have hU_out : ∀ u : U ⊕ Fin 2, u ≠ Sum.inr 1 → I'.voteSuperU M' N' u = 0 := fun u hu => by
      apply I'.voteSuperU_eq_zero_of_eq
      cases hp : I'.graph.partnerU M' u with
      | none =>
        symm; rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, heN', heu⟩; rcases mem_insert.1 heN' with rfl | he'
        · exact hu heu.symm
        · exact (I'.graph.partnerU_eq_none_iff.1 hp) (BipartiteGraph.matchedU_iff.2 ⟨e, he', heu⟩)
      | some e =>
        obtain ⟨heM', heu⟩ := (I'.graph.partnerU_eq_some_iff hM').1 hp
        symm; exact (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_of_mem heM', heu⟩
    have hW_out : ∀ w : W ⊕ Fin 2, w ≠ Sum.inr 1 → I'.voteSuperW M' N' w = 0 := fun w hw => by
      apply I'.voteSuperW_eq_zero_of_eq
      cases hp : I'.graph.partnerW M' w with
      | none =>
        symm; rw [I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, heN', hew⟩; rcases mem_insert.1 heN' with rfl | he'
        · exact hw hew.symm
        · exact (I'.graph.partnerW_eq_none_iff.1 hp) (BipartiteGraph.matchedW_iff.2 ⟨e, he', hew⟩)
      | some e =>
        obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hp
        symm; exact (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_of_mem heM', hew⟩
    have hvt' : I'.voteSuperU M' N' (Sum.inr 1) = -1 := by
      have hpM : I'.graph.partnerU M' (Sum.inr 1) = none := by
        rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, heM', heu⟩; rcases e with e₀ | k
        · simp [I', addSuperGadget] at heu
        · fin_cases k <;> simp [I', addSuperGadget] at heu; exact h3 heM'
      have hpN : I'.graph.partnerU N' (Sum.inr 1) = some (Sum.inr 3) :=
        (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
      exact I'.voteSuperU_eq_neg_one (by rw [hpM, hpN]; simp)
        (by
          rw [hpM, hpN]
          simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
          change (-1 : ℝ) ≤ 1; norm_num)
    have hvdt : I'.voteSuperW M' N' (Sum.inr 1) = -1 := by
      have hpM : I'.graph.partnerW M' (Sum.inr 1) = none := by
        rw [I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, heM', hew⟩; rcases e with e₀ | k
        · simp [I', addSuperGadget] at hew
        · fin_cases k <;> simp [I', addSuperGadget] at hew
          · exact htdt_not heM'
          · exact h3 heM'
      have hpN : I'.graph.partnerW N' (Sum.inr 1) = some (Sum.inr 3) :=
        (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
      exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp)
        (by
          rw [hpM, hpN]
          simp only [PrefInstance.valOptW_none, PrefInstance.valOptW_some]
          change (-1 : ℝ) ≤ 1; norm_num)
    have hsumU : ∑ u : U ⊕ Fin 2, I'.voteSuperU M' N' u = I'.voteSuperU M' N' (Sum.inr 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inr 1} : Finset (U ⊕ Fin 2)))
        (fun u _ hu => hU_out u (by intro h; exact hu (by simp [h])))]; simp
    have hsumW : ∑ w : W ⊕ Fin 2, I'.voteSuperW M' N' w = I'.voteSuperW M' N' (Sum.inr 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inr 1} : Finset (W ⊕ Fin 2)))
        (fun w _ hw => hW_out w (by intro h; exact hw (by simp [h])))]; simp
    have hd := hPop'.delta_nonneg N' hN'
    rw [I'.deltaVoteSuper_eq_sum_add, hsumU, hsumW] at hd; linarith
  have hxdx : (Sum.inr 0 : E ⊕ Fin 4) ∈ M' := by
    by_contra h0
    have hx_unm' : ¬I'.graph.MatchedU M' (Sum.inl x) := by
      rw [BipartiteGraph.matchedU_iff]; rintro ⟨e, heM', heu⟩
      rcases e with e₀ | k
      · exact hxy_not (hx_leaf e₀ (Sum.inl.inj heu) ▸ (hmemM _).2 heM')
      · fin_cases k <;> simp [I', addSuperGadget, htx] at heu
        exact h0 heM'
    let N' : Finset (E ⊕ Fin 4) := insert (Sum.inr 0) (M'.erase (Sum.inr 1))
    have hN' : I'.graph.IsMatching N' := by
      refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
      · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · rfl
        · exact False.elim (hx_unm' (BipartiteGraph.matchedU_iff.2
            ⟨b, (mem_erase.1 hb').2, hu.symm⟩))
        · exact False.elim (hx_unm' (BipartiteGraph.matchedU_iff.2 ⟨a, (mem_erase.1 ha').2, hu⟩))
        · exact hM'.uEnd_inj a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hu
      · rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · rfl
        · rcases b with e₀ | k
          · simp [I', addSuperGadget] at hw
          · fin_cases k <;> simp [I', addSuperGadget] at hw
            · exact absurd (mem_erase.1 hb').2 h0
            · exact absurd rfl (mem_erase.1 hb').1
        · rcases a with e₀ | k
          · simp [I', addSuperGadget] at hw
          · fin_cases k <;> simp [I', addSuperGadget] at hw
            · exact absurd (mem_erase.1 ha').2 h0
            · exact absurd rfl (mem_erase.1 ha').1
        · exact hM'.wEnd_inj a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hw
    have hU_out : ∀ u : U ⊕ Fin 2, u ≠ Sum.inl x → u ≠ Sum.inr 0 →
        I'.voteSuperU M' N' u = 0 := fun u hu1 hu2 => by
      apply I'.voteSuperU_eq_zero_of_eq
      cases hp : I'.graph.partnerU M' u with
      | none =>
        symm; rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, heN', heu⟩; rcases mem_insert.1 heN' with rfl | he'
        · exact hu1 heu.symm
        · exact (I'.graph.partnerU_eq_none_iff.1 hp)
            (BipartiteGraph.matchedU_iff.2 ⟨e, (mem_erase.1 he').2, heu⟩)
      | some e =>
        obtain ⟨heM', heu⟩ := (I'.graph.partnerU_eq_some_iff hM').1 hp
        symm; refine (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_of_mem (mem_erase.2
          ⟨fun h => hu2 (by subst h; exact heu.symm), heM'⟩), heu⟩
    have hW_out : ∀ w : W ⊕ Fin 2, w ≠ Sum.inr 0 → I'.voteSuperW M' N' w = 0 := fun w hw => by
      apply I'.voteSuperW_eq_zero_of_eq
      cases hp : I'.graph.partnerW M' w with
      | none =>
        symm; rw [I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, heN', hew⟩; rcases mem_insert.1 heN' with rfl | he'
        · exact hw hew.symm
        · exact (I'.graph.partnerW_eq_none_iff.1 hp)
            (BipartiteGraph.matchedW_iff.2 ⟨e, (mem_erase.1 he').2, hew⟩)
      | some e =>
        obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hp
        symm; refine (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_of_mem (mem_erase.2
          ⟨fun h => hw (by subst h; exact hew.symm), heM'⟩), hew⟩
    have hvx : I'.voteSuperU M' N' (Sum.inl x) = -1 := by
      have hpM := I'.graph.partnerU_eq_none_iff.2 hx_unm'
      have hpN : I'.graph.partnerU N' (Sum.inl x) = some (Sum.inr 0) :=
        (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
      exact I'.voteSuperU_eq_neg_one (by rw [hpM, hpN]; simp)
        (by
          rw [hpM, hpN]
          simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
          change I.emptyU x - 1 ≤ I.valU e_xy + 1
          linarith [I.emptyU_nonpos x, I.valU_nonneg e_xy])
    have hvx' : I'.voteSuperU M' N' (Sum.inr 0) ≤ 1 := voteSuperU_le_one I' M' N' (Sum.inr 0)
    have hvdx : I'.voteSuperW M' N' (Sum.inr 0) = -1 := by
      have hpN : I'.graph.partnerW N' (Sum.inr 0) = some (Sum.inr 0) :=
        (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
      cases hpM : I'.graph.partnerW M' (Sum.inr 0) with
      | none =>
        exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp)
          (by
            rw [hpM, hpN]
            simp only [PrefInstance.valOptW_none, PrefInstance.valOptW_some]
            change (-1 : ℝ) ≤ 2; norm_num)
      | some e =>
        obtain ⟨heM', hew⟩ := (I'.graph.partnerW_eq_some_iff hM').1 hpM
        have he1 : e = Sum.inr 1 := by
          rcases e with e₀ | k
          · simp [I', addSuperGadget] at hew
          · fin_cases k <;> simp [I', addSuperGadget] at hew
            · exact absurd heM' h0
            · rfl
        subst he1
        exact I'.voteSuperW_eq_neg_one (by rw [hpM, hpN]; simp)
          (by
            rw [hpM, hpN]
            simp only [PrefInstance.valOptW_some]
            change (1 : ℝ) ≤ 2; norm_num)
    have hsumU : ∑ u : U ⊕ Fin 2, I'.voteSuperU M' N' u =
        I'.voteSuperU M' N' (Sum.inl x) + I'.voteSuperU M' N' (Sum.inr 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inl x, Sum.inr 0} : Finset (U ⊕ Fin 2)))
        (fun u _ hu => hU_out u (by intro h; exact hu (by simp [h]))
          (by intro h; exact hu (by simp [h])))]
      rw [Finset.sum_pair (by simp)]
    have hsumW : ∑ w : W ⊕ Fin 2, I'.voteSuperW M' N' w = I'.voteSuperW M' N' (Sum.inr 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({Sum.inr 0} : Finset (W ⊕ Fin 2)))
        (fun w _ hw => hW_out w (by intro h; exact hw (by simp [h])))]; simp
    have hd := hPop'.delta_nonneg N' hN'
    rw [I'.deltaVoteSuper_eq_sum_add, hsumU, hsumW] at hd; linarith
  have hx'dx_not : (Sum.inr 1 : E ⊕ Fin 4) ∉ M' := fun h1 => by
    have := hM'.wEnd_inj _ hxdx _ h1 rfl; simp at this
  -- Step 10.4: `M` is popular in `I`.
  refine ⟨M, ⟨hM, fun N hN => ?_⟩, hxy_not, ht_cov⟩
  let gx : Fin 4 := if I.graph.MatchedU N x then 1 else 0
  let N' : Finset (E ⊕ Fin 4) :=
    insert (Sum.inr 3) (insert (Sum.inr gx) (N.map ⟨Sum.inl, Sum.inl_injective⟩))
  have hgx_ne3 : gx ≠ 3 := by dsimp only [gx]; split_ifs <;> decide
  have hN' : I'.graph.IsMatching N' := by
    refine ⟨fun a ha b hb hu => ?_, fun a ha b hb hw => ?_⟩
    · rcases mem_insert.1 ha with rfl | ha1 <;> rcases mem_insert.1 hb with rfl | hb1
      · rfl
      · rcases mem_insert.1 hb1 with rfl | hb0
        · dsimp only [gx] at hu; split_ifs at hu <;> simp [I', addSuperGadget] at hu
        · obtain ⟨e, _, rfl⟩ := mem_map.1 hb0; simp [I', addSuperGadget] at hu
      · rcases mem_insert.1 ha1 with rfl | ha0
        · dsimp only [gx] at hu; split_ifs at hu <;> simp [I', addSuperGadget] at hu
        · obtain ⟨e, _, rfl⟩ := mem_map.1 ha0; simp [I', addSuperGadget] at hu
      · rcases mem_insert.1 ha1 with rfl | ha0 <;> rcases mem_insert.1 hb1 with rfl | hb0
        · rfl
        · obtain ⟨e, heN, rfl⟩ := mem_map.1 hb0
          dsimp only [gx] at hu; split_ifs at hu with hxm
          · simp [I', addSuperGadget] at hu
          · exact False.elim (hxm (BipartiteGraph.matchedU_iff.2 ⟨e, heN, Sum.inl.inj hu.symm⟩))
        · obtain ⟨e, heN, rfl⟩ := mem_map.1 ha0
          dsimp only [gx] at hu; split_ifs at hu with hxm
          · simp [I', addSuperGadget] at hu
          · exact False.elim (hxm (BipartiteGraph.matchedU_iff.2 ⟨e, heN, Sum.inl.inj hu⟩))
        · obtain ⟨e₁, h₁, rfl⟩ := mem_map.1 ha0; obtain ⟨e₂, h₂, rfl⟩ := mem_map.1 hb0
          exact congrArg Sum.inl (hN.uEnd_inj e₁ h₁ e₂ h₂ (Sum.inl.inj hu))
    · rcases mem_insert.1 ha with rfl | ha1 <;> rcases mem_insert.1 hb with rfl | hb1
      · rfl
      · rcases mem_insert.1 hb1 with rfl | hb0
        · dsimp only [gx] at hw; split_ifs at hw <;> simp [I', addSuperGadget] at hw
        · obtain ⟨e, _, rfl⟩ := mem_map.1 hb0; simp [I', addSuperGadget] at hw
      · rcases mem_insert.1 ha1 with rfl | ha0
        · dsimp only [gx] at hw; split_ifs at hw <;> simp [I', addSuperGadget] at hw
        · obtain ⟨e, _, rfl⟩ := mem_map.1 ha0; simp [I', addSuperGadget] at hw
      · rcases mem_insert.1 ha1 with rfl | ha0 <;> rcases mem_insert.1 hb1 with rfl | hb0
        · rfl
        · obtain ⟨e, _, rfl⟩ := mem_map.1 hb0
          dsimp only [gx] at hw; split_ifs at hw <;> simp [I', addSuperGadget] at hw
        · obtain ⟨e, _, rfl⟩ := mem_map.1 ha0
          dsimp only [gx] at hw; split_ifs at hw <;> simp [I', addSuperGadget] at hw
        · obtain ⟨e₁, h₁, rfl⟩ := mem_map.1 ha0; obtain ⟨e₂, h₂, rfl⟩ := mem_map.1 hb0
          exact congrArg Sum.inl (hN.wEnd_inj e₁ h₁ e₂ h₂ (Sum.inl.inj hw))
  have hpartW_N' : ∀ w : W, I'.graph.partnerW N' (Sum.inl w) = (I.graph.partnerW N w).map Sum.inl :=
    fun w => by
      cases hp : I.graph.partnerW N w with
      | none =>
        rw [Option.map_none, I'.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨e, heN', hew⟩
        rcases mem_insert.1 heN' with rfl | he1
        · simp [I', addSuperGadget] at hew
        · rcases mem_insert.1 he1 with rfl | he0
          · dsimp only [gx] at hew; split_ifs at hew <;> simp [I', addSuperGadget] at hew
          · obtain ⟨e₀, he₀N, rfl⟩ := mem_map.1 he0
            exact (I.graph.partnerW_eq_none_iff.1 hp)
              (BipartiteGraph.matchedW_iff.2 ⟨e₀, he₀N, Sum.inl.inj hew⟩)
      | some e₀ =>
        obtain ⟨he₀N, he₀w⟩ := (I.graph.partnerW_eq_some_iff hN).1 hp
        rw [Option.map_some]
        exact (I'.graph.partnerW_eq_some_iff hN').2
          ⟨mem_insert_of_mem (mem_insert_of_mem (mem_map.2 ⟨e₀, he₀N, rfl⟩)), congrArg Sum.inl he₀w⟩
  have hpartU_N'_ne : ∀ u : U, u ≠ x →
      I'.graph.partnerU N' (Sum.inl u) = (I.graph.partnerU N u).map Sum.inl := fun u hux => by
    cases hp : I.graph.partnerU N u with
    | none =>
      rw [Option.map_none, I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
      rintro ⟨e, heN', heu⟩
      rcases mem_insert.1 heN' with rfl | he1
      · simp [I', addSuperGadget] at heu
      · rcases mem_insert.1 he1 with rfl | he0
        · dsimp only [gx] at heu; split_ifs at heu <;> simp [I', addSuperGadget, hux.symm] at heu
        · obtain ⟨e₀, he₀N, rfl⟩ := mem_map.1 he0
          exact (I.graph.partnerU_eq_none_iff.1 hp)
            (BipartiteGraph.matchedU_iff.2 ⟨e₀, he₀N, Sum.inl.inj heu⟩)
    | some e₀ =>
      obtain ⟨he₀N, he₀u⟩ := (I.graph.partnerU_eq_some_iff hN).1 hp
      rw [Option.map_some]
      exact (I'.graph.partnerU_eq_some_iff hN').2
        ⟨mem_insert_of_mem (mem_insert_of_mem (mem_map.2 ⟨e₀, he₀N, rfl⟩)), congrArg Sum.inl he₀u⟩
  have hpartU_M'_t : I'.graph.partnerU M' (Sum.inl t) = (I.graph.partnerU M t).map Sum.inl := by
    rw [BipartiteGraph.matchedU_iff] at ht_cov
    obtain ⟨et, hetM, hetu⟩ := ht_cov
    have hp := (I.graph.partnerU_eq_some_iff hM).2 ⟨hetM, hetu⟩
    rw [hp, Option.map_some]
    exact (I'.graph.partnerU_eq_some_iff hM').2 ⟨(hmemM _).1 hetM, congrArg Sum.inl hetu⟩
  -- Vote equality for all `u : U` and `w : W`.
  have hU_eq : ∀ u : U, I'.voteSuperU M' N' (Sum.inl u) = I.voteU M N u := fun u => by
    by_cases hux : u = x
    · subst u
      have hpM' : I'.graph.partnerU M' (Sum.inl x) = some (Sum.inr 0) :=
        (I'.graph.partnerU_eq_some_iff hM').2 ⟨hxdx, rfl⟩
      have hpM : I.graph.partnerU M x = none := by
        rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, heM, heu⟩; exact hxy_not (hx_leaf e heu ▸ heM)
      by_cases hxm : I.graph.MatchedU N x
      · rw [BipartiteGraph.matchedU_iff] at hxm
        obtain ⟨e, heN, heu⟩ := hxm
        have heq := hx_leaf e heu; subst e
        have hpN : I.graph.partnerU N x = some e_xy :=
          (I.graph.partnerU_eq_some_iff hN).2 ⟨heN, hxy_u⟩
        have hpN' : I'.graph.partnerU N' (Sum.inl x) = some (Sum.inl e_xy) :=
          (I'.graph.partnerU_eq_some_iff hN').2
            ⟨mem_insert_of_mem (mem_insert_of_mem (mem_map.2 ⟨e_xy, heN, rfl⟩)),
              congrArg Sum.inl hxy_u⟩
        rw [I'.voteSuperU_eq_neg_one (by rw [hpM', hpN']; simp)
          (by
            rw [hpM', hpN']
            simp only [PrefInstance.valOptU_some]
            change I.valU e_xy + 1 ≤ I.valU e_xy + 1; linarith),
          I.voteU_eq_neg_one (by
            rw [hpM, hpN, PrefInstance.valOptU_none, PrefInstance.valOptU_some, ← hxy_u]
            exact hSA.u_lt e_xy)]
      · have hgx0 : gx = 0 := by simp [gx, hxm]
        have hpN : I.graph.partnerU N x = none := I.graph.partnerU_eq_none_iff.2 hxm
        have hpN' : I'.graph.partnerU N' (Sum.inl x) = some (Sum.inr 0) :=
          (I'.graph.partnerU_eq_some_iff hN').2
            ⟨mem_insert_of_mem (hgx0 ▸ mem_insert_self _ _), rfl⟩
        rw [I'.voteSuperU_eq_zero_of_eq (by rw [hpM', hpN']),
          I.voteU_eq_zero_of_eq (by rw [hpM, hpN])]
    · by_cases hut : u = t
      · subst u
        exact voteSuperU_eq_voteU_of_strict hSA hStrictU hM hN hpartU_M'_t (hpartU_N'_ne t htx)
      · exact voteSuperU_eq_voteU_of_strict hSA hStrictU hM hN (hpartU_M'_ne u hux hut)
          (hpartU_N'_ne u hux)
  have hW_eq : ∀ w : W, I'.voteSuperW M' N' (Sum.inl w) = I.voteW M N w := fun w =>
    voteSuperW_eq_voteW_of_strict hSA hStrictW hM hN (hpartW_M' w) (hpartW_N' w)
  -- Gadget vertices sum to `0`.
  have hvt' : I'.voteSuperU M' N' (Sum.inr 1) = 0 := by
    apply I'.voteSuperU_eq_zero_of_eq
    have h1 : I'.graph.partnerU M' (Sum.inr 1) = some (Sum.inr 3) :=
      (I'.graph.partnerU_eq_some_iff hM').2 ⟨ht'dt, rfl⟩
    have h2 : I'.graph.partnerU N' (Sum.inr 1) = some (Sum.inr 3) :=
      (I'.graph.partnerU_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
    rw [h1, h2]
  have hvdt : I'.voteSuperW M' N' (Sum.inr 1) = 0 := by
    apply I'.voteSuperW_eq_zero_of_eq
    have h1 : I'.graph.partnerW M' (Sum.inr 1) = some (Sum.inr 3) :=
      (I'.graph.partnerW_eq_some_iff hM').2 ⟨ht'dt, rfl⟩
    have h2 : I'.graph.partnerW N' (Sum.inr 1) = some (Sum.inr 3) :=
      (I'.graph.partnerW_eq_some_iff hN').2 ⟨mem_insert_self _ _, rfl⟩
    rw [h1, h2]
  have hx'dx_sum : I'.voteSuperU M' N' (Sum.inr 0) + I'.voteSuperW M' N' (Sum.inr 0) = 0 := by
    have hpMx' : I'.graph.partnerU M' (Sum.inr 0) = none := by
      rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
      rintro ⟨e, heM', heu⟩; rcases e with e₀ | k
      · simp [I', addSuperGadget] at heu
      · fin_cases k <;> simp [I', addSuperGadget] at heu; exact hx'dx_not heM'
    have hpMdx : I'.graph.partnerW M' (Sum.inr 0) = some (Sum.inr 0) :=
      (I'.graph.partnerW_eq_some_iff hM').2 ⟨hxdx, rfl⟩
    by_cases hxm : I.graph.MatchedU N x
    · have hgx1 : gx = 1 := by simp [gx, hxm]
      have hpNx' : I'.graph.partnerU N' (Sum.inr 0) = some (Sum.inr 1) :=
        (I'.graph.partnerU_eq_some_iff hN').2
          ⟨mem_insert_of_mem (hgx1 ▸ mem_insert_self _ _), rfl⟩
      have hpNdx : I'.graph.partnerW N' (Sum.inr 0) = some (Sum.inr 1) :=
        (I'.graph.partnerW_eq_some_iff hN').2
          ⟨mem_insert_of_mem (hgx1 ▸ mem_insert_self _ _), rfl⟩
      rw [I'.voteSuperU_eq_neg_one (by rw [hpMx', hpNx']; simp)
        (by
          rw [hpMx', hpNx']
          simp only [PrefInstance.valOptU_none, PrefInstance.valOptU_some]
          change (-1 : ℝ) ≤ 1; norm_num),
        I'.voteSuperW_eq_one (by rw [hpMdx, hpNdx]; simp)
        (by
          rw [hpMdx, hpNdx]
          simp only [PrefInstance.valOptW_some]
          change (1 : ℝ) < 2; norm_num)]
      norm_num
    · have hgx0 : gx = 0 := by simp [gx, hxm]
      have hpNx' : I'.graph.partnerU N' (Sum.inr 0) = none := by
        rw [I'.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨e, heN', heu⟩
        rcases mem_insert.1 heN' with rfl | he1
        · simp [I', addSuperGadget] at heu
        · rcases mem_insert.1 he1 with rfl | he0
          · rw [hgx0] at heu; simp [I', addSuperGadget] at heu
          · obtain ⟨e₀, _, rfl⟩ := mem_map.1 he0; simp [I', addSuperGadget] at heu
      have hpNdx : I'.graph.partnerW N' (Sum.inr 0) = some (Sum.inr 0) :=
        (I'.graph.partnerW_eq_some_iff hN').2
          ⟨mem_insert_of_mem (hgx0 ▸ mem_insert_self _ _), rfl⟩
      rw [I'.voteSuperU_eq_zero_of_eq (by rw [hpMx', hpNx']),
        I'.voteSuperW_eq_zero_of_eq (by rw [hpMdx, hpNdx])]
      norm_num
  have hd := hPop'.delta_nonneg N' hN'
  rw [I'.deltaVoteSuper_eq_sum_add, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_two] at hd
  rw [I.deltaVote_eq_sum_add]
  have hSU : ∑ u : U, I'.voteSuperU M' N' (Sum.inl u) = ∑ u : U, I.voteU M N u :=
    Finset.sum_congr rfl fun u _ => hU_eq u
  have hSW : ∑ w : W, I'.voteSuperW M' N' (Sum.inl w) = ∑ w : W, I.voteW M N w :=
    Finset.sum_congr rfl fun w _ => hW_eq w
  linarith

end

end Papers.arxiv_2310_12269
