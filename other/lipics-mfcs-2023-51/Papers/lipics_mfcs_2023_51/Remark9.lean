module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_51.Structure

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# Irredundancy and Remark 9 analysis

This module formalizes the irredundancy and redundancy analysis for the three families of
structured 2-CNFs in `StructuredTemplate n` (**Remark 9**):

* `consistentSigned2CNF_maxFormulaNand`: `maxFormulaNand n ∈ Φ_n` for every `n`.
* `nand_irredundant`: for every `n ≥ 1`, `maxFormulaNand n` entails a `.nand` template and no
  `.matching` or `.ladder` template.
* `ladder_irredundant_two`: at `n = 2`, the positive-terminal ladder entails a `.ladder` template
  and no `.nand` or `.matching` template.
* `match_witness_one`: at `n = 1`, `x_0 ∧ y_0` entails `.matching 1` and neither `.nand` nor
  `.ladder`.
* `match_redundant_ge_two`: for every `n ≥ 2`, every satisfiable `φ ∈ Φ_n` entails a `.nand` or
  `.ladder` template, establishing that `.matching` is structurally redundant for `n ≥ 2` while
  irredundant at `n = 1`.
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Finset

/-- `maxFormulaNand n` is a 2-CNF consistent with `¬ipFun n`. -/
theorem consistentSigned2CNF_maxFormulaNand (n : ℕ) :
    ConsistentSigned2CNF n (maxFormulaNand n) := by
  refine ⟨fun c hc => ?_, Or.inr fun z hz => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    simp
  · dsimp only
    rw [ipFun_eq_decide_odd]
    have hemp : (univ.filter fun i : Fin n => fstBits z i = true ∧ sndBits z i = true) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      intro hxi hyi
      have hc : [(Fin.castAdd n i, false), (Fin.natAdd n i, false)] ∈ maxFormulaNand n :=
        List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
      have hcz := (CNF.eval_eq_true_iff z (maxFormulaNand n)).1 hz _ hc
      rw [fstBits_apply] at hxi
      rw [sndBits_apply] at hyi
      rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Literal.eval, Literal.eval,
        hxi, hyi] at hcz
      cases hcz
    rw [hemp, card_empty]
    decide

/-- **Remark 9 (Type 1: `.nand` irredundancy)**: for every `n ≥ 1`, `maxFormulaNand n ∈ Φ_n`
entails a `.nand` structured formula, and entails NO `.matching` or `.ladder` structured formula. -/
theorem nand_irredundant {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ : CNF (Fin (n + n)), ConsistentSigned2CNF n φ ∧ φ.Satisfiable ∧
      (∃ ψ : StructuredFormula n, ψ.template.kind = .nand ∧ Entails φ ψ.toCNF) ∧
      (∀ ψ : StructuredFormula n, Entails φ ψ.toCNF → ψ.template.kind = .nand) := by
  refine ⟨maxFormulaNand n, consistentSigned2CNF_maxFormulaNand n,
    ⟨fun _ => false, (CNF.eval_eq_true_iff _ _).2 fun c hc => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc; simp [Clause.eval]⟩, ?_, ?_⟩
  · refine ⟨⟨⟨Equiv.refl _, fun _ => false⟩, .nand hn⟩, rfl, fun z hz => ?_⟩
    have hc : [(Fin.castAdd n ⟨0, hn⟩, false), (Fin.natAdd n ⟨0, hn⟩, false)] ∈
        maxFormulaNand n := List.mem_map.2 ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩
    have hcz := (CNF.eval_eq_true_iff z _).1 hz _ hc
    have h1 : (⟨Equiv.refl _, fun _ => false⟩ : IPSymmetry n).toPerm (Fin.castAdd n ⟨0, hn⟩) =
        Fin.castAdd n ⟨0, hn⟩ := by rw [IPSymmetry.toPerm_castAdd]; rfl
    have h2 : (⟨Equiv.refl _, fun _ => false⟩ : IPSymmetry n).toPerm (Fin.natAdd n ⟨0, hn⟩) =
        Fin.natAdd n ⟨0, hn⟩ := by rw [IPSymmetry.toPerm_natAdd]; rfl
    rw [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_nand, CNF.eval_relabel,
      CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
      Literal.eval, Literal.eval, Function.comp_apply, Function.comp_apply, h1, h2]
    simpa [Clause.eval, Literal.eval] using hcz
  · -- Show `maxFormulaNand n` cannot entail `equivCNF (u, b1) (v, b2)` for any `u ≠ v`
    have hno_eq : ∀ (u v : Fin (n + n)) (b1 b2 : Bool), u ≠ v →
        ¬ Entails (maxFormulaNand n) (equivCNF (u, b1) (v, b2)) := by
      intro u v b1 b2 huv hent
      have hex : ∃ (a b : Bool), (a == b1) ≠ (b == b2) ∧ ¬ (a = true ∧ b = true) := by
        cases b1 <;> cases b2
        · exact ⟨true, false, by decide, by simp⟩
        · exact ⟨false, false, by decide, by simp⟩
        · exact ⟨false, false, by decide, by simp⟩
        · exact ⟨true, false, by decide, by simp⟩
      obtain ⟨a, b, hdiff, hnottt⟩ := hex
      let z : BitString (n + n) := fun w => if w = u then a else if w = v then b else false
      have hzu : z u = a := by simp [z]
      have hzv : z v = b := by simp [z, huv.symm]
      have hz_true : ∀ w : Fin (n + n), z w = true → w = u ∨ w = v := by
        intro w hw
        by_contra hnone; push Not at hnone
        simp [z, hnone.1, hnone.2] at hw
      have hz : (maxFormulaNand n).eval z = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
        rw [Clause.eval_eq_true_iff]
        by_cases hxi : z (Fin.castAdd n i) = false
        · exact ⟨(Fin.castAdd n i, false), by simp, hxi⟩
        · have hxt : z (Fin.castAdd n i) = true := by
            cases h' : z (Fin.castAdd n i) <;> simp_all
          refine ⟨(Fin.natAdd n i, false), by simp, ?_⟩
          by_contra hyf
          have hyt : z (Fin.natAdd n i) = true := by
            cases h' : z (Fin.natAdd n i) <;> simp_all
          have hne_pair : Fin.castAdd n i ≠ Fin.natAdd n i := by
            intro heq; have := congrArg Fin.val heq; simp [Fin.natAdd] at this; omega
          rcases hz_true _ hxt with h1u | h1v <;> rcases hz_true _ hyt with h2u | h2v
          · exact hne_pair (h1u.trans h2u.symm)
          · exact hnottt ⟨by rwa [h1u, hzu] at hxt, by rwa [h2v, hzv] at hyt⟩
          · exact hnottt ⟨by rwa [h2u, hzu] at hyt, by rwa [h1v, hzv] at hxt⟩
          · exact hne_pair (h1v.trans h2v.symm)
      have heq := hent z hz
      simp only [equivCNF_eq_clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil,
        Literal.eval, Std.Sat.Literal.negate, hzu, hzv] at heq
      cases a <;> cases b <;> cases b1 <;> cases b2 <;> simp_all
    intro ψ hψ
    rcases ψ with ⟨g, t⟩
    cases t with
    | nand _ => rfl
    | matching k hk1 hkn pol M =>
      exfalso
      let i0 : Fin k := ⟨0, hk1⟩
      let l1 := templateLit hkn pol (Sum.inl i0)
      let l2 := templateLit hkn pol (M.val (Sum.inl i0))
      have hne_lit : l1.1 ≠ l2.1 := by
        have hneM : M.val (Sum.inl i0) ≠ Sum.inl i0 := M.apply_ne _
        rcases hM : M.val (Sum.inl i0) with j | j
        · intro heq
          have hj : i0 = j := Fin.ext (by
            have := congrArg Fin.val heq; simpa [l1, l2, hM, templateLit_inl,
              templateLit_inr] using this)
          exact hneM (by rw [hM, hj])
        · intro heq
          have := congrArg Fin.val heq
          simp only [l1, l2, hM, templateLit_inl, templateLit_inr, Fin.val_castAdd,
            Fin.val_natAdd] at this
          omega
      refine hno_eq (g.toPerm l1.1) (g.toPerm l2.1) l1.2 l2.2
        (fun h => hne_lit (g.toPerm.injective h)) fun z hz => ?_
      have h0 := hψ z hz
      dsimp only [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_matching] at h0
      rw [CNF.eval_relabel, CNF.eval_flatMap_eq_true_iff] at h0
      have hi0 := h0 i0 (List.mem_finRange i0)
      rw [CNF.eval_append, Bool.and_eq_true] at hi0
      simpa [equivCNF_eq_clauses, CNF.eval_relabel, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil, Literal.eval, Std.Sat.Literal.negate, l1, l2] using hi0.1
    | ladder k hk2 hkn L R xPol yPol lTerm _ rTerm _ =>
      exfalso
      let pol := Sum.elim xPol yPol
      let l1 := templateLit hkn pol (Sum.inr ⟨0, by omega⟩)
      let l2 := templateLit hkn pol (Sum.inl ⟨1, by omega⟩)
      have hne_lit : l1.1 ≠ l2.1 := by
        intro heq; have := congrArg Fin.val heq
        simp only [l1, l2, templateLit_inl, templateLit_inr, Fin.val_castAdd,
          Fin.val_natAdd] at this
        omega
      refine hno_eq (g.toPerm l1.1) (g.toPerm l2.1) l1.2 l2.2
        (fun h => hne_lit (g.toPerm.injective h)) fun z hz => ?_
      have h0 := hψ z hz
      rw [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_ladder] at h0
      rw [CNF.eval_relabel, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true,
        CNF.eval_flatMap_eq_true_iff] at h0
      have hi0 := h0.1.1 ⟨0, by omega⟩ (List.mem_finRange _)
      simpa [equivCNF_eq_clauses, CNF.eval_relabel, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil, Literal.eval, Std.Sat.Literal.negate, l1, l2, pol] using hi0

/-- **Remark 9 (Type 3: `.ladder` irredundancy at `n = 2`)**: the positive-terminal ladder
`(y_0 ↔ x_1) ∧ (y_0 → x_0) ∧ (x_1 → y_1)` lies in `Φ_2`, entails a `.ladder`, and entails NO
`.nand` and NO `.matching`. -/
theorem ladder_irredundant_two :
    ∃ φ : CNF (Fin (2 + 2)), ConsistentSigned2CNF 2 φ ∧ φ.Satisfiable ∧
      (∃ ψ : StructuredFormula 2, ψ.template.kind = .ladder ∧ Entails φ ψ.toCNF) ∧
      (∀ ψ : StructuredFormula 2, Entails φ ψ.toCNF → ψ.template.kind = .ladder) := by
  let x0 : Fin 4 := Fin.castAdd 2 (0 : Fin 2)
  let x1 : Fin 4 := Fin.castAdd 2 (1 : Fin 2)
  let y0 : Fin 4 := Fin.natAdd 2 (0 : Fin 2)
  let y1 : Fin 4 := Fin.natAdd 2 (1 : Fin 2)
  let ψ0 : StructuredFormula 2 :=
    ⟨⟨Equiv.refl _, fun _ => false⟩,
      .ladder 2 le_rfl le_rfl .pos .pos (fun _ => true) (fun _ => true)
        (Sum.inr 0) (by decide) (Sum.inl 0) (by decide)⟩
  let φ : CNF (Fin (2 + 2)) := ψ0.toCNF
  have hid : (⟨Equiv.refl _, fun _ => false⟩ : IPSymmetry 2).toPerm = Equiv.refl _ := by
    ext v; fin_cases v <;> decide
  have heval_iff (z : BitString 4) :
      φ.eval z = true ↔
        (z y0 = z x1) ∧ (z y0 = true → z x0 = true) ∧ (z x1 = true → z y1 = true) := by
    dsimp only [φ, ψ0]
    rw [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_ladder]
    rw [hid, CNF.eval_relabel, show (z ∘ ⇑(Equiv.refl (Fin (2 + 2)))) = z from funext fun _ => rfl]
    rw [show List.finRange (2 - 1) = [0] by decide, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, CNF.eval_append, CNF.eval_append]
    dsimp only [templateLit_inl, templateLit_inr, Sum.elim_inl, Sum.elim_inr, equivCNF_eq_clauses]
    rw [CNF.eval_cons, CNF.eval_cons, CNF.eval_nil, CNF.eval_cons, CNF.eval_nil,
      CNF.eval_cons, CNF.eval_nil]
    simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Std.Sat.Literal.negate]
    change (((z y0 == !true || (z x1 == true || false)) &&
        ((z x1 == !true || (z y0 == true || false)) && true) &&
        ((z y0 == false || (z x0 == true || false)) && true) &&
        ((z x1 == false || (z y1 == true || false)) && true)) = true) ↔
      (z y0 = z x1) ∧ (z y0 = true → z x0 = true) ∧ (z x1 = true → z y1 = true)
    cases z x0 <;> cases z x1 <;> cases z y0 <;> cases z y1 <;> decide
  have hcons : ConsistentSigned2CNF 2 φ := by
    refine ⟨ψ0.isTwoCNF, Or.inr fun z hz => ?_⟩
    have h := (heval_iff z).1 hz
    dsimp only
    simp only [ipFun_eq_dotProduct, dotProduct, Fin.sum_univ_two, fstBits_apply, sndBits_apply]
    cases hx0 : z x0 <;> cases hx1 : z x1 <;> cases hy0 : z y0 <;> cases hy1 : z y1 <;>
      (simp only [x0, x1, y0, y1, hx0, hx1, hy0, hy1] at h ⊢; revert h; decide)
  have hsat : φ.Satisfiable :=
    ⟨fun _ => false, (heval_iff _).2 ⟨rfl, by simp, by simp⟩⟩
  refine ⟨φ, hcons, hsat, ⟨ψ0, rfl, Entails.refl φ⟩, fun ψ hψ => ?_⟩
  rcases ψ with ⟨g, t⟩
  cases t with
  | ladder _ _ _ _ _ _ _ _ _ _ _ => rfl
  | nand hn =>
    exfalso
    let zAll : BitString 4 := fun _ => true
    have hz : φ.eval zAll = true := (heval_iff zAll).2 ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    have h0 := hψ zAll hz
    dsimp only [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_nand] at h0
    rw [CNF.eval_relabel] at h0
    simp [CNF.eval, Clause.eval, Literal.eval, zAll] at h0
  | matching k hk1 hkn pol M =>
    exfalso
    have hno_x0 : ∀ (v : Fin 4) (b1 b2 : Bool), v ≠ x0 →
        ¬ Entails φ (equivCNF (x0, b1) (v, b2)) := by
      intro v b1 b2 hv hent
      let z0 : BitString 4 := fun _ => false
      let z1 : BitString 4 := fun w => decide (w = x0)
      have hz0 : φ.eval z0 = true := (heval_iff z0).2 ⟨rfl, by simp [z0], by simp [z0]⟩
      have hz1 : φ.eval z1 = true := (heval_iff z1).2 (by decide)
      have h0 := hent z0 hz0
      have h1 := hent z1 hz1
      have hzv : z1 v = false := by simp [z1, hv]
      have hzx : z1 x0 = true := by simp [z1]
      simp only [equivCNF_eq_clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil,
        Literal.eval, Std.Sat.Literal.negate, z0, hzv, hzx] at h0 h1
      cases b1 <;> cases b2 <;> simp_all
    have hno_y1 : ∀ (v : Fin 4) (b1 b2 : Bool), v ≠ y1 →
        ¬ Entails φ (equivCNF (y1, b1) (v, b2)) := by
      intro v b1 b2 hv hent
      let z0 : BitString 4 := fun _ => false
      let z1 : BitString 4 := fun w => decide (w = y1)
      have hz0 : φ.eval z0 = true := (heval_iff z0).2 ⟨rfl, by simp [z0], by simp [z0]⟩
      have hz1 : φ.eval z1 = true := (heval_iff z1).2 (by decide)
      have h0 := hent z0 hz0
      have h1 := hent z1 hz1
      have hzv : z1 v = false := by simp [z1, hv]
      have hzy : z1 y1 = true := by simp [z1]
      simp only [equivCNF_eq_clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
        Clause.eval_nil,
        Literal.eval, Std.Sat.Literal.negate, z0, hzv, hzy] at h0 h1
      cases b1 <;> cases b2 <;> simp_all
    let i0 : Fin k := ⟨0, hk1⟩
    have hpair_ent (s : Fin k ⊕ Fin k) :
        Entails φ (equivCNF
          (g.toPerm (templateLit hkn pol s).1, (templateLit hkn pol s).2)
          (g.toPerm (templateLit hkn pol (M.val s)).1, (templateLit hkn pol (M.val s)).2)) := by
      intro z hz
      have h0 := hψ z hz
      dsimp only [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_matching] at h0
      rw [CNF.eval_relabel, CNF.eval_flatMap_eq_true_iff] at h0
      rcases s with j | j
      · have hj := h0 j (List.mem_finRange j)
        rw [CNF.eval_append, Bool.and_eq_true] at hj
        simpa [equivCNF_eq_clauses, CNF.eval_relabel, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
          Clause.eval_nil, Literal.eval, Std.Sat.Literal.negate] using hj.1
      · have hj := h0 j (List.mem_finRange j)
        rw [CNF.eval_append, Bool.and_eq_true] at hj
        simpa [equivCNF_eq_clauses, CNF.eval_relabel, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
          Clause.eval_nil, Literal.eval, Std.Sat.Literal.negate] using hj.2
    have hne_var (s : Fin k ⊕ Fin k) :
        g.toPerm (templateLit hkn pol (M.val s)).1 ≠ g.toPerm (templateLit hkn pol s).1 := by
      intro heq
      have h1 := g.toPerm.injective heq
      have hne := M.apply_ne s
      rcases hs : s with j1 | j1 <;> rcases hMs : M.val s with j2 | j2
      · rw [hMs, hs] at h1
        have : j2 = j1 := Fin.ext (by
          have := congrArg Fin.val h1; simpa [templateLit_inl, templateLit_inr] using this)
        exact hne (by rw [hMs, hs, this])
      · rw [hMs, hs] at h1
        have := congrArg Fin.val h1; simp [templateLit_inl, templateLit_inr,
          Fin.natAdd] at this; omega
      · rw [hMs, hs] at h1
        have := congrArg Fin.val h1; simp [templateLit_inl, templateLit_inr,
          Fin.natAdd] at this; omega
      · rw [hMs, hs] at h1
        have : j2 = j1 := Fin.ext (by
          have := congrArg Fin.val h1; simpa [templateLit_inl, templateLit_inr,
            Fin.natAdd] using this)
        exact hne (by rw [hMs, hs, this])
    have hp_cases : g.perm (0 : Fin 2) = 0 ∨ g.perm (0 : Fin 2) = 1 := by
      generalize g.perm (0 : Fin 2) = p0
      fin_cases p0 <;> simp
    rcases hp_cases with hp | hp
    · cases hsw : g.swap (0 : Fin 2)
      · have hx : g.toPerm (templateLit hkn pol (Sum.inl i0)).1 = x0 := by
          dsimp only [templateLit_inl, templateLit_inr, i0]
          rw [show (⟨0, lt_of_lt_of_le hk1 hkn⟩ : Fin 2) = 0 from rfl, g.toPerm_castAdd, hsw, hp]
          rfl
        have hne := hne_var (Sum.inl i0)
        rw [hx] at hne
        exact hno_x0 _ _ _ hne (by simpa [hx] using hpair_ent (Sum.inl i0))
      · have hx : g.toPerm (templateLit hkn pol (Sum.inr i0)).1 = x0 := by
          dsimp only [templateLit_inl, templateLit_inr, i0]
          rw [show (⟨0, lt_of_lt_of_le hk1 hkn⟩ : Fin 2) = 0 from rfl, g.toPerm_natAdd, hsw, hp]
          rfl
        have hne := hne_var (Sum.inr i0)
        rw [hx] at hne
        exact hno_x0 _ _ _ hne (by simpa [hx] using hpair_ent (Sum.inr i0))
    · cases hsw : g.swap (0 : Fin 2)
      · have hy : g.toPerm (templateLit hkn pol (Sum.inr i0)).1 = y1 := by
          dsimp only [templateLit_inl, templateLit_inr, i0]
          rw [show (⟨0, lt_of_lt_of_le hk1 hkn⟩ : Fin 2) = 0 from rfl, g.toPerm_natAdd, hsw, hp]
          rfl
        have hne := hne_var (Sum.inr i0)
        rw [hy] at hne
        exact hno_y1 _ _ _ hne (by simpa [hy] using hpair_ent (Sum.inr i0))
      · have hy : g.toPerm (templateLit hkn pol (Sum.inl i0)).1 = y1 := by
          dsimp only [templateLit_inl, templateLit_inr, i0]
          rw [show (⟨0, lt_of_lt_of_le hk1 hkn⟩ : Fin 2) = 0 from rfl, g.toPerm_castAdd, hsw, hp]
          rfl
        have hne := hne_var (Sum.inl i0)
        rw [hy] at hne
        exact hno_y1 _ _ _ hne (by simpa [hy] using hpair_ent (Sum.inl i0))

/-- **Remark 9 (Type 2: `.matching` irredundancy at `n = 1`)**: at `n = 1`, `x_0 ∧ y_0` lies in
`Φ_1`, entails `.matching 1`, and entails neither `.nand` nor `.ladder`. -/
theorem match_witness_one :
    ∃ φ : CNF (Fin (1 + 1)), ConsistentSigned2CNF 1 φ ∧ φ.Satisfiable ∧
      (∃ ψ : StructuredFormula 1, ψ.template.kind = .matching ∧ Entails φ ψ.toCNF) ∧
      (∀ ψ : StructuredFormula 1, Entails φ ψ.toCNF → ψ.template.kind = .matching) := by
  let x0 : Fin 2 := Fin.castAdd 1 (0 : Fin 1)
  let y0 : Fin 2 := Fin.natAdd 1 (0 : Fin 1)
  let φ : CNF (Fin 2) := [[(x0, true)], [(y0, true)]]
  have hcons : ConsistentSigned2CNF 1 φ := by
    refine ⟨fun c hc => ?_, Or.inl fun z hz => ?_⟩
    · simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp
    · simp only [φ, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval,
        Bool.and_true, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hz
      have hx : z (Fin.castAdd 1 (0 : Fin 1)) = true := hz.1
      have hy : z (Fin.natAdd 1 (0 : Fin 1)) = true := hz.2
      rw [ipFun_eq_dotProduct, dotProduct, Fin.sum_univ_one, fstBits_apply, sndBits_apply, hx, hy]
      rfl
  have hsat : φ.Satisfiable := ⟨fun _ => true, by decide⟩
  have hmatch : ∃ ψ : StructuredFormula 1, ψ.template.kind = .matching ∧ Entails φ ψ.toCNF := by
    refine exists_matching_one_of_entails le_rfl x0 true true fun z hz => ?_
    simp only [φ, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval,
      Bool.and_true, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hz
    have hpx : partnerLit (n := 1) x0 = y0 := by
      change partnerLit (Fin.castAdd 1 (0 : Fin 1)) = Fin.natAdd 1 (0 : Fin 1)
      exact partnerLit_castAdd (0 : Fin 1)
    simp [equivCNF_eq_clauses, hpx, hz.1, hz.2]
  refine ⟨φ, hcons, hsat, hmatch, fun ψ hψ => ?_⟩
  rcases ψ with ⟨g, t⟩
  cases t with
  | matching _ _ _ _ _ => rfl
  | ladder k hk2 hkn _ _ _ _ _ _ _ _ => omega
  | nand _ =>
    exfalso
    have h0 := hψ (fun _ => true) (by decide)
    dsimp only [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_nand] at h0
    rw [CNF.eval_relabel] at h0
    simp [CNF.eval, Clause.eval, Literal.eval] at h0

/-- **Remark 9 discrepancy (`n ≥ 2`)**: for every `n ≥ 2`, every satisfiable `φ ∈ Φ_n` entails a
`.nand` or `.ladder` structured formula, so `.matching` is structurally redundant for `n ≥ 2`
(while irredundant at `n = 1` by `match_witness_one`). -/
theorem match_redundant_ge_two {n : ℕ} (hn : 2 ≤ n) {φ : CNF (Fin (n + n))}
    (hφ : ConsistentSigned2CNF n φ) (hsat : φ.Satisfiable) :
    ∃ ψ : StructuredFormula n,
      (ψ.template.kind = .nand ∨ ψ.template.kind = .ladder) ∧ Entails φ ψ.toCNF := by
  classical
  have hn1 : 1 ≤ n := by omega
  -- If any cross-coordinate bidirectional implication exists, unravelling gives nand or ladder
  by_cases hcross : ∃ v : Fin (n + n), ∃ l : Literal (Fin (n + n)),
      coordOf l.1 ≠ coordOf v ∧ BiReach φ (v, true) l
  · obtain ⟨v, l, hdiff, hreach⟩ := hcross
    exact exists_nand_or_ladder_of_cross_biReach hn1 hφ hsat v l hdiff hreach
  push Not at hcross
  -- If any variable is fixed to `false`, we get `.nand`
  by_cases hfixF : ∃ v : Fin (n + n), Relation.ReflTransGen φ.Implies (v, true) (v, false)
  · obtain ⟨v, hv⟩ := hfixF
    have hnand : Entails φ [[(partnerLit v, false), (v, false)]] := fun σ hσ => by
      have h1 := entails_of_reach_false hv (partnerLit v, false) σ hσ
      simpa [CNF.eval, Clause.eval, Bool.or_comm] using h1
    obtain ⟨ψ, hk, hent⟩ := exists_nand_of_entails hn1 v hnand
    exact ⟨ψ, Or.inl hk, hent⟩
  push Not at hfixF
  -- If any coordinate has `φ ⊨ ¬x_i ∨ ¬y_i`, we get `.nand`
  by_cases hnand_ex : ∃ i : Fin n,
      Entails φ [[(Fin.castAdd n i, false), (Fin.natAdd n i, false)]]
  · obtain ⟨i, hi⟩ := hnand_ex
    have hi' : Entails φ [[(partnerLit (Fin.natAdd n i), false), (Fin.natAdd n i, false)]] := by
      rwa [partnerLit_natAdd]
    obtain ⟨ψ, hk, hent⟩ := exists_nand_of_entails hn1 (Fin.natAdd n i) hi'
    exact ⟨ψ, Or.inl hk, hent⟩
  push Not at hnand_ex
  have hfixed_both (i : Fin n)
      (hfix : (∀ σ, φ.eval σ = true → σ (Fin.castAdd n i) = true) ∨
        (∀ σ, φ.eval σ = true → σ (Fin.natAdd n i) = true)) :
      ∀ σ, φ.eval σ = true → σ (Fin.castAdd n i) = true ∧ σ (Fin.natAdd n i) = true := by
    have h_other (v : Fin (n + n)) (hv : ∀ σ, φ.eval σ = true → σ v = true) :
        ∀ σ, φ.eval σ = true → σ (partnerLit v) = true := by
      intro σ hσ
      by_contra hne
      have hf : σ (partnerLit v) = false := by cases h' : σ (partnerLit v) <;> simp_all
      by_cases hbi : ∃ l : Literal (Fin (n + n)),
          l.1 ≠ partnerLit v ∧ BiReach φ (partnerLit v, true) l
      · obtain ⟨l, hlv, hreach⟩ := hbi
        have hsame : coordOf l.1 = coordOf (partnerLit v) := by
          by_contra hdiff; exact hcross (partnerLit v) l hdiff hreach
        have hl_eq : l.1 = v := by
          have h1 := eq_coordEntry_or_coordExit_of_coordOf_eq
            (v := l.1) (c := (coordOf (partnerLit v), isYVar (partnerLit v))) hsame
          rw [coordEntry_eq_of_var, ← partnerLit_coordEntry, coordEntry_eq_of_var,
            partnerLit_involutive] at h1
          exact h1.resolve_left hlv
        have hvt : σ v = true := hv σ hσ
        cases hlb : l.2
        · apply hnand_ex (coordOf v)
          intro τ hτ
          have hτv : τ v = true := hv τ hτ
          have hτp : τ (partnerLit v) = false := by
            have := CNF.eval_of_reach hτ (CNF.reach_negate hreach.1)
              (by simpa [Std.Sat.Literal.negate, hl_eq, hlb] using hτv)
            simpa [Std.Sat.Literal.negate] using this
          rw [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
            Literal.eval, Literal.eval]
          by_cases hvlt : v.1 < n
          · have hv_eq : Fin.castAdd n (coordOf v) = v := by ext; simp [coordOf_eq_dite, hvlt]
            have hp_eq : Fin.natAdd n (coordOf v) = partnerLit v := by
              rw [← partnerLit_castAdd, hv_eq]
            rw [hv_eq, hp_eq, hτp]; simp
          · have hv_eq : Fin.natAdd n (coordOf v) = v := by
              ext; simp [coordOf_eq_dite, hvlt, Fin.natAdd]; omega
            have hp_eq : Fin.castAdd n (coordOf v) = partnerLit v := by
              rw [← partnerLit_natAdd, hv_eq]
            rw [hv_eq, hp_eq, hτp]; simp
        · have := CNF.eval_of_reach hσ hreach.2 (by simpa [hl_eq, hlb] using hvt)
          simp [hf] at this
      · push Not at hbi
        have hscc : ∀ ℓ : Literal (Fin (n + n)),
            Relation.ReflTransGen φ.Implies (partnerLit v, true) ℓ →
            Relation.ReflTransGen φ.Implies ℓ (partnerLit v, true) → ℓ.1 = partnerLit v := by
          intro ℓ h1 h2; by_contra hne'; exact hbi ℓ hne' ⟨h1, h2⟩
        rcases singleton_scc_implies hφ hsat (partnerLit v) hscc with hnand | himp
        · rw [partnerLit_involutive] at hnand
          apply hnand_ex (coordOf v)
          intro τ hτ
          have h0 := hnand τ hτ
          rw [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
            Literal.eval, Literal.eval] at h0 ⊢
          by_cases hvlt : v.1 < n
          · have hv_eq : Fin.castAdd n (coordOf v) = v := by ext; simp [coordOf_eq_dite, hvlt]
            have hp_eq : Fin.natAdd n (coordOf v) = partnerLit v := by
              rw [← partnerLit_castAdd, hv_eq]
            rw [hv_eq, hp_eq]; exact h0
          · have hv_eq : Fin.natAdd n (coordOf v) = v := by
              ext; simp [coordOf_eq_dite, hvlt, Fin.natAdd]; omega
            have hp_eq : Fin.castAdd n (coordOf v) = partnerLit v := by
              rw [← partnerLit_natAdd, hv_eq]
            rw [hv_eq, hp_eq]
            simpa [Bool.or_comm, Bool.or_false] using h0
        · rw [partnerLit_involutive] at himp
          have h0 := himp σ hσ
          have hvt : σ v = true := hv σ hσ
          simp [CNF.eval, Clause.eval, Literal.eval, hvt, hf] at h0
    rcases hfix with hx | hy
    · intro σ hσ
      have h1 := h_other (Fin.castAdd n i) hx σ hσ
      rw [partnerLit_castAdd] at h1
      exact ⟨hx σ hσ, h1⟩
    · intro σ hσ
      have h1 := h_other (Fin.natAdd n i) hy σ hσ
      rw [partnerLit_natAdd] at h1
      exact ⟨h1, hy σ hσ⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  by_cases hboth :
      (∀ σ, φ.eval σ = true → σ (Fin.castAdd n i0) = true ∧ σ (Fin.natAdd n i0) = true) ∧
      (∀ σ, φ.eval σ = true → σ (Fin.castAdd n i1) = true ∧ σ (Fin.natAdd n i1) = true)
  · let ψ : StructuredFormula n :=
      ⟨⟨Equiv.refl _, fun _ => false⟩,
        .ladder 2 le_rfl hn .pos .pos (fun _ => true) (fun _ => true)
          (Sum.inr 0) (by simp) (Sum.inl 0) (by simp)⟩
    refine ⟨ψ, Or.inr rfl, fun σ hσ => ?_⟩
    have h0 := hboth.1 σ hσ
    have h1 := hboth.2 σ hσ
    have hid : (⟨Equiv.refl _, fun _ => false⟩ : IPSymmetry n).toPerm = Equiv.refl _ := by
      ext v
      by_cases hv : v.1 < n
      · have hv' : v = Fin.castAdd n ⟨v.1, hv⟩ := Fin.ext rfl
        rw [hv', IPSymmetry.toPerm_castAdd]; rfl
      · have hv' : v = Fin.natAdd n ⟨v.1 - n, by omega⟩ := by
          ext; simp [Fin.natAdd]; omega
        rw [hv', IPSymmetry.toPerm_natAdd]; rfl
    dsimp only [ψ]
    rw [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_ladder]
    rw [hid, CNF.eval_relabel,
      show (σ ∘ ⇑(Equiv.refl (Fin (n + n)))) = σ from funext fun _ => rfl]
    rw [show List.finRange (2 - 1) = [0] by decide, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, CNF.eval_append, CNF.eval_append]
    dsimp only [templateLit_inl, templateLit_inr, Sum.elim_inl, Sum.elim_inr, equivCNF_eq_clauses]
    rw [CNF.eval_cons, CNF.eval_cons, CNF.eval_nil, CNF.eval_cons, CNF.eval_nil,
      CNF.eval_cons, CNF.eval_nil]
    simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Std.Sat.Literal.negate]
    have hx0 : σ (Fin.castAdd n ⟨0, by omega⟩) = true := h0.1
    have hy0 : σ (Fin.natAdd n ⟨0, by omega⟩) = true := h0.2
    have hx1 : σ (Fin.castAdd n ⟨1, by omega⟩) = true := h1.1
    have hy1 : σ (Fin.natAdd n ⟨1, by omega⟩) = true := h1.2
    have hy0' : σ (Fin.natAdd n ⟨(0 : Fin 1).1, by omega⟩) = true := h0.2
    have hx1' : σ (Fin.castAdd n ⟨(0 : Fin 1).1 + 1, by omega⟩) = true := h1.1
    rw [hy0', hx1', hx0, hy0, hx1, hy1]
    decide
  · exfalso
    have hex_unfixed : ∃ i : Fin n,
        ¬ (∀ σ, φ.eval σ = true → σ (Fin.castAdd n i) = true) ∧
        ¬ (∀ σ, φ.eval σ = true → σ (Fin.natAdd n i) = true) := by
      by_cases h0x : ∀ σ, φ.eval σ = true → σ (Fin.castAdd n i0) = true
      · by_cases h1x : ∀ σ, φ.eval σ = true → σ (Fin.castAdd n i1) = true
        · exact False.elim (hboth ⟨hfixed_both i0 (Or.inl h0x), hfixed_both i1 (Or.inl h1x)⟩)
        · by_cases h1y : ∀ σ, φ.eval σ = true → σ (Fin.natAdd n i1) = true
          · exact False.elim (hboth ⟨hfixed_both i0 (Or.inl h0x), hfixed_both i1 (Or.inr h1y)⟩)
          · exact ⟨i1, h1x, h1y⟩
      · by_cases h0y : ∀ σ, φ.eval σ = true → σ (Fin.natAdd n i0) = true
        · by_cases h1x : ∀ σ, φ.eval σ = true → σ (Fin.castAdd n i1) = true
          · exact False.elim (hboth ⟨hfixed_both i0 (Or.inr h0y), hfixed_both i1 (Or.inl h1x)⟩)
          · by_cases h1y : ∀ σ, φ.eval σ = true → σ (Fin.natAdd n i1) = true
            · exact False.elim (hboth ⟨hfixed_both i0 (Or.inr h0y), hfixed_both i1 (Or.inr h1y)⟩)
            · exact ⟨i1, h1x, h1y⟩
        · exact ⟨i0, h0x, h0y⟩
    obtain ⟨i, hux, huy⟩ := hex_unfixed
    let xi : Fin (n + n) := Fin.castAdd n i
    let yi : Fin (n + n) := Fin.natAdd n i
    have htp_x : ¬ Relation.ReflTransGen φ.Implies (xi, false) (xi, true) := fun h =>
      hux fun σ hσ => by
        by_contra hne
        have hf : σ xi = false := Bool.eq_false_iff.2 hne
        have ht := CNF.eval_of_reach hσ h hf
        rw [hf] at ht; exact Bool.noConfusion ht
    have htp_y : ¬ Relation.ReflTransGen φ.Implies (yi, false) (yi, true) := fun h =>
      huy fun σ hσ => by
        by_contra hne
        have hf : σ yi = false := Bool.eq_false_iff.2 hne
        have ht := CNF.eval_of_reach hσ h hf
        rw [hf] at ht; exact Bool.noConfusion ht
    have hni := hnand_ex i
    simp only [entails_iff_forall, not_forall, Bool.not_eq_true] at hni
    obtain ⟨z, hzφ, hznand⟩ := hni
    have hzx : z xi = true := by
      by_contra h
      have hf : z xi = false := Bool.eq_false_iff.2 h
      have hev : CNF.eval z [[(xi, false), (yi, false)]] = true := by
        simp [CNF.eval, Clause.eval, hf]
      rw [hev] at hznand; exact Bool.noConfusion hznand
    have hzy : z yi = true := by
      by_contra h
      have hf : z yi = false := Bool.eq_false_iff.2 h
      have hev : CNF.eval z [[(xi, false), (yi, false)]] = true := by
        simp [CNF.eval, Clause.eval, hf]
      rw [hev] at hznand; exact Bool.noConfusion hznand
    have hreach_xy : Relation.ReflTransGen φ.Implies (xi, true) (yi, true) ∧
        Relation.ReflTransGen φ.Implies (yi, true) (xi, true) := by
      have h_imp (u w : Fin (n + n)) (huw : w = partnerLit u)
          (hzu : z u = true) (hzw : z w = true)
          (huf : ¬ Relation.ReflTransGen φ.Implies (u, true) (u, false))
          (hwt : ¬ Relation.ReflTransGen φ.Implies (w, false) (w, true)) :
          Relation.ReflTransGen φ.Implies (u, true) (w, true) := by
        by_contra hno
        by_cases hbi_w : ∃ l : Literal (Fin (n + n)), l.1 ≠ w ∧ BiReach φ (w, true) l
        · obtain ⟨l, hlw, hreach⟩ := hbi_w
          have hsame : coordOf l.1 = coordOf w := by
            by_contra hdiff; exact hcross w l hdiff hreach
          have hl_eq : l.1 = u := by
            have h1 := eq_coordEntry_or_coordExit_of_coordOf_eq
              (v := l.1) (c := (coordOf w, isYVar w)) hsame
            rw [coordEntry_eq_of_var, ← partnerLit_coordEntry, coordEntry_eq_of_var] at h1
            have h2 := h1.resolve_left hlw
            rwa [huw, partnerLit_involutive] at h2
          cases hlb : l.2
          · have := CNF.eval_of_reach hzφ hreach.1 hzw
            simp [hl_eq, hlb, hzu] at this
          · have hreq : l = (u, true) := Prod.ext hl_eq hlb
            have hr2 := hreach.2
            rw [hreq] at hr2
            exact hno hr2
        · have hnil : [] ∉ φ := fun hm => CNF.not_satisfiable_of_nil_mem hm hsat
          let φUW : CNF (Fin (n + n)) := [(u, true)] :: [(w, false)] :: φ
          have hsat' : φUW.Satisfiable := by
            refine CNF.satisfiable_of_width_le_two (fun c hc => ?_) ?_ ?_
            · rcases List.mem_cons.1 hc with rfl | hc1
              · simp
              · rcases List.mem_cons.1 hc1 with rfl | hc2
                · simp
                · exact hφ.1 c hc2
            · intro hm
              rcases List.mem_cons.1 hm with h | hm1
              · cases h
              · rcases List.mem_cons.1 hm1 with h | hm2
                · cases h
                · exact hnil hm2
            · intro t ⟨h1, h2⟩
              have hstep : ∀ {a b : Literal (Fin (n + n))},
                  φUW.Implies a b →
                  φ.Implies a b ∨ (a = (u, false) ∧ b = (u, true)) ∨
                    (a = (w, true) ∧ b = (w, false)) := by
                intro a b ⟨c, hc, ha, hb, hall⟩
                rcases List.mem_cons.1 hc with rfl | hc1
                · right; left
                  simp only [List.mem_singleton] at ha hb
                  exact ⟨by rw [← negate_negate a, ha]; rfl, hb⟩
                · rcases List.mem_cons.1 hc1 with rfl | hc2
                  · right; right
                    simp only [List.mem_singleton] at ha hb
                    exact ⟨by rw [← negate_negate a, ha]; rfl, hb⟩
                  · exact Or.inl ⟨c, hc2, ha, hb, hall⟩
              have hdecomp : ∀ {a b : Literal (Fin (n + n))},
                  Relation.ReflTransGen φUW.Implies a b →
                  Relation.ReflTransGen φ.Implies a b ∨
                    (Relation.ReflTransGen φ.Implies a (u, false) ∧
                      Relation.ReflTransGen φ.Implies (u, true) b) ∨
                    (Relation.ReflTransGen φ.Implies a (w, true) ∧
                      Relation.ReflTransGen φ.Implies (w, false) b) := by
                intro a b hr
                induction hr with
                | refl => exact Or.inl .refl
                | tail _ hbc ih =>
                  rcases hstep hbc with hφbc | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rcases ih with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                    · exact Or.inl (h.tail hφbc)
                    · exact Or.inr (Or.inl ⟨h1', h2'.tail hφbc⟩)
                    · exact Or.inr (Or.inr ⟨h1', h2'.tail hφbc⟩)
                  · rcases ih with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                    · exact Or.inr (Or.inl ⟨h, .refl⟩)
                    · exact Or.inr (Or.inl ⟨h1', .refl⟩)
                    · exfalso
                      exact hno (by simpa [Std.Sat.Literal.negate] using CNF.reach_negate h2')
                  · rcases ih with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                    · exact Or.inr (Or.inr ⟨h, .refl⟩)
                    · exfalso; exact hno h2'
                    · exact Or.inr (Or.inr ⟨h1', .refl⟩)
              have hnot_loop (a : Literal (Fin (n + n))) :
                  ¬ (Relation.ReflTransGen φ.Implies a a.negate ∧
                    Relation.ReflTransGen φ.Implies a.negate a) := fun ⟨p1, p2⟩ =>
                CNF.not_satisfiable_of_reach p1 p2 hsat
              rcases hdecomp h1 with d1 | ⟨d1a, d1b⟩ | ⟨d1a, d1b⟩ <;>
                rcases hdecomp h2 with d2 | ⟨d2a, d2b⟩ | ⟨d2a, d2b⟩
              · exact hnot_loop (t, true) ⟨d1, d2⟩
              · exact huf (d2b.trans (d1.trans d2a))
              · exact hwt (d2b.trans (d1.trans d2a))
              · exact huf (d1b.trans (d2.trans d1a))
              · exact huf (d1b.trans d2a)
              · exact hno (d1b.trans d2a)
              · exact hwt (d1b.trans (d2.trans d1a))
              · exact hno (by simpa [Std.Sat.Literal.negate] using CNF.reach_negate (d1b.trans d2a))
              · exact hwt (d1b.trans d2a)
          obtain ⟨σ, hσ'⟩ := hsat'
          simp only [φUW, CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Literal.eval,
            Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hσ'
          push Not at hbi_w
          have hscc_w : ∀ ℓ : Literal (Fin (n + n)),
              Relation.ReflTransGen φ.Implies (w, true) ℓ →
              Relation.ReflTransGen φ.Implies ℓ (w, true) → ℓ.1 = w := by
            intro ℓ h1 h2; by_contra hne'; exact hbi_w ℓ hne' ⟨h1, h2⟩
          rcases singleton_scc_implies hφ hsat w hscc_w with hnand | himp
          · have hpw : partnerLit w = u := by rw [huw, partnerLit_involutive]
            rw [hpw] at hnand
            have h0 := hnand z hzφ
            simp [CNF.eval, Clause.eval, Literal.eval, hzu, hzw] at h0
          · have hpw : partnerLit w = u := by rw [huw, partnerLit_involutive]
            rw [hpw] at himp
            have h0 := himp σ hσ'.2.2
            simp [CNF.eval, Clause.eval, Literal.eval, hσ'.1, hσ'.2.1] at h0
      exact ⟨h_imp xi yi (partnerLit_castAdd i).symm hzx hzy (hfixF xi) htp_y,
        h_imp yi xi (partnerLit_natAdd i).symm hzy hzx (hfixF yi) htp_x⟩
    have hxi_ne_yi : xi ≠ yi := by
      intro h
      have h1 := partnerLit_ne xi
      rw [partnerLit_castAdd] at h1
      exact h1 h.symm
    have hreach_neg : ∀ ℓ : Literal (Fin (n + n)),
        Relation.ReflTransGen φ.Implies ℓ (xi, true) →
        Relation.ReflTransGen φ.Implies ℓ.negate (xi, true) → False := by
      intro ℓ h1 h2
      have h1' : Relation.ReflTransGen φ.Implies (xi, false) ℓ.negate := by
        simpa [Std.Sat.Literal.negate] using CNF.reach_negate h1
      exact htp_x (h1'.trans h2)
    let N_in (ℓ : Literal (Fin (n + n))) : Prop := Relation.ReflTransGen φ.Implies ℓ (xi, true)
    let z'' : BitString (n + n) := fun w =>
      if w = xi ∨ w = yi then true else if N_in (w, z w) then !(z w) else z w
    have hz''_of_not_in : ∀ ℓ : Literal (Fin (n + n)), ℓ.1 ≠ xi → ℓ.1 ≠ yi →
        ¬ N_in ℓ → ¬ N_in ℓ.negate → z'' ℓ.1 = z ℓ.1 := by
      intro ⟨w, b⟩ hwx hwy h1 h2
      have hnot : ¬ N_in (w, z w) := by
        cases b <;> cases hzw : z w
        · exact h1
        · exact h2
        · exact h2
        · exact h1
      have hnor : ¬ (w = xi ∨ w = yi) := fun h => h.elim hwx hwy
      simp only [z'', ite_eq_right hnor, ite_eq_right hnot]
    have hz''_of_in : ∀ ℓ : Literal (Fin (n + n)), ℓ.1 ≠ xi → ℓ.1 ≠ yi →
        N_in ℓ → z'' ℓ.1 = !ℓ.2 := by
      intro ⟨w, b⟩ hwx hwy hN
      have hnor : ¬ (w = xi ∨ w = yi) := fun h => h.elim hwx hwy
      simp only [z'', ite_eq_right hnor]
      by_cases hzw : z w = b
      · have hNzw : N_in (w, z w) := by simpa [hzw] using hN
        rw [ite_eq_left hNzw, hzw]
      · have hzw_eq : z w = !b := by
          cases b <;> cases h : z w
          · exact False.elim (hzw h)
          · rfl
          · rfl
          · exact False.elim (hzw h)
        have hnot : ¬ N_in (w, z w) := fun hNneg =>
          hreach_neg (w, b) hN (by simpa [Std.Sat.Literal.negate, hzw_eq] using hNneg)
        rw [ite_eq_right hnot, hzw_eq]
    have hnot_bi_out : ∀ ℓ : Literal (Fin (n + n)), ℓ.1 ≠ xi → ℓ.1 ≠ yi →
        Relation.ReflTransGen φ.Implies (xi, true) ℓ → ¬ N_in ℓ := by
      intro ℓ hwx hwy hout hin
      have hdiff : coordOf ℓ.1 ≠ coordOf xi := by
        intro hsame
        have h1 := eq_coordEntry_or_coordExit_of_coordOf_eq
          (v := ℓ.1) (c := (i, false)) (by simpa [xi, coordOf_castAdd] using hsame)
        exact h1.elim hwx hwy
      exact hcross xi ℓ hdiff ⟨hout, hin⟩
    let setPair (b : Bool) : BitString (n + n) :=
      Function.update (Function.update z'' xi b) yi b
    have heval_both (b_xy : Bool) : φ.eval (setPair b_xy) = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      have hcz := (CNF.eval_eq_true_iff z φ).1 hzφ c hc
      have hc_len : c.length ≤ 2 := hφ.1 c hc
      have hsat_out (m : Literal (Fin (n + n))) (hx : m.1 ≠ xi) (hy : m.1 ≠ yi)
          (hs : z'' m.1 = m.2) : setPair b_xy m.1 = m.2 := by
        simp only [setPair, Function.update_of_ne hy, Function.update_of_ne hx, hs]
      have hmem_pair (m : Literal (Fin (n + n))) (hm : m.1 = xi ∨ m.1 = yi) :
          setPair b_xy m.1 = b_xy := by
        rcases hm with hx | hy
        · simp [setPair, hx, hxi_ne_yi]
        · simp [setPair, hy]
      have hreach_from_pair (m : Literal (Fin (n + n))) (hm : m.1 = xi ∨ m.1 = yi) :
          Relation.ReflTransGen φ.Implies (xi, true) (m.1, true) ∧
          Relation.ReflTransGen φ.Implies (m.1, true) (xi, true) := by
        rcases hm with hx | hy
        · rw [hx]; exact ⟨.refl, .refl⟩
        · rw [hy]; exact hreach_xy
      rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
      · simp [Clause.eval] at hcz
      · have ha_arc : φ.Implies a.negate a :=
          ⟨[a], hc, by simp, by simp, fun y hy => Or.inr (List.mem_singleton.1 hy)⟩
        have ha_not_pair : a.1 ≠ xi ∧ a.1 ≠ yi := by
          constructor <;> intro h <;> rcases a with ⟨av, ab⟩ <;> dsimp at h <;> rw [h] at ha_arc <;>
            cases ab
          · exact hfixF xi (.single ha_arc)
          · exact htp_x (.single ha_arc)
          · exact hfixF yi (.single ha_arc)
          · exact htp_y (.single ha_arc)
        have ha_not_in : ¬ N_in a := fun hN => hreach_neg a hN (.head ha_arc hN)
        have haz : z a.1 = a.2 := by simpa [Clause.eval] using hcz
        refine (Clause.eval_eq_true_iff _ _).2
          ⟨a, by simp, hsat_out a ha_not_pair.1 ha_not_pair.2 ?_⟩
        by_cases hNa_neg : N_in a.negate
        · simpa [Std.Sat.Literal.negate] using
            hz''_of_in a.negate (show a.negate.1 ≠ xi from ha_not_pair.1)
              (show a.negate.1 ≠ yi from ha_not_pair.2) hNa_neg
        · rwa [hz''_of_not_in a ha_not_pair.1 ha_not_pair.2 ha_not_in hNa_neg]
      · have harc_ab : φ.Implies a.negate b := ⟨[a, b], hc, by simp, by simp, by simp⟩
        have harc_ba : φ.Implies b.negate a := ⟨[a, b], hc, by simp, by simp, by simp [or_comm]⟩
        have hcz' : z a.1 = a.2 ∨ z b.1 = b.2 := by
          rcases (Clause.eval_eq_true_iff z [a, b]).1 hcz with ⟨m, hm, hmz⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact Or.inl hmz
          · exact Or.inr hmz
        have hcase_in (p q : Literal (Fin (n + n))) (hpq : φ.Implies p.negate q)
            (hzpq : z p.1 = p.2 ∨ z q.1 = q.2) (hNp : N_in p.negate) :
            setPair b_xy p.1 = p.2 ∨ setPair b_xy q.1 = q.2 := by
          by_cases hp : p.1 = xi ∨ p.1 = yi
          · rcases p with ⟨pv, pb⟩
            dsimp at hp
            cases pb
            · have hqz : z q.1 = q.2 := by
                rcases hzpq with hpz | hqz
                · rcases hp with rfl | rfl <;> simp [hzx, hzy] at hpz
                · exact hqz
              by_cases hq : q.1 = xi ∨ q.1 = yi
              · rcases q with ⟨qv, qb⟩
                dsimp at hq
                cases qb
                · rcases hq with rfl | rfl <;> simp [hzx, hzy] at hqz
                · cases b_xy
                  · exact Or.inl (hmem_pair (pv, false) hp)
                  · exact Or.inr (hmem_pair (qv, true) hq)
              · push Not at hq
                have hxp : Relation.ReflTransGen φ.Implies (xi, true) (pv, true) :=
                  (hreach_from_pair (pv, false) hp).1
                have hNq : ¬ N_in q :=
                  hnot_bi_out q hq.1 hq.2 (hxp.tail (by simpa [Std.Sat.Literal.negate] using hpq))
                right
                refine hsat_out q hq.1 hq.2 ?_
                by_cases hNq_neg : N_in q.negate
                · simpa [Std.Sat.Literal.negate] using
                    hz''_of_in q.negate (show q.negate.1 ≠ xi from hq.1)
                      (show q.negate.1 ≠ yi from hq.2) hNq_neg
                · rwa [hz''_of_not_in q hq.1 hq.2 hNq hNq_neg]
            · exfalso
              have hpx : Relation.ReflTransGen φ.Implies (xi, false) (pv, false) := by
                have := CNF.reach_negate (hreach_from_pair (pv, true) hp).2
                simpa [Std.Sat.Literal.negate] using this
              exact htp_x (hpx.trans (by simpa [Std.Sat.Literal.negate] using hNp))
          · push Not at hp
            left
            refine hsat_out p hp.1 hp.2 ?_
            simpa [Std.Sat.Literal.negate] using
              hz''_of_in p.negate (show p.negate.1 ≠ xi from hp.1)
                (show p.negate.1 ≠ yi from hp.2) hNp
        by_cases hNa_neg : N_in a.negate
        · rcases hcase_in a b harc_ab hcz' hNa_neg with ha | hb
          · exact (Clause.eval_eq_true_iff _ _).2 ⟨a, by simp, ha⟩
          · exact (Clause.eval_eq_true_iff _ _).2 ⟨b, by simp, hb⟩
        · by_cases hNb_neg : N_in b.negate
          · rcases hcase_in b a harc_ba hcz'.symm hNb_neg with hb | ha
            · exact (Clause.eval_eq_true_iff _ _).2 ⟨b, by simp, hb⟩
            · exact (Clause.eval_eq_true_iff _ _).2 ⟨a, by simp, ha⟩
          · have hNa : ¬ N_in a := fun h => hNb_neg (.head harc_ba h)
            have hNb : ¬ N_in b := fun h => hNa_neg (.head harc_ab h)
            have ha_not_true : a.1 = xi ∨ a.1 = yi → a.2 = true → False := fun hpa hat => by
              have h1 := (hreach_from_pair a hpa).2
              have haeq : a = (a.1, true) := Prod.ext rfl hat
              exact hNa (haeq ▸ h1)
            have hb_not_true : b.1 = xi ∨ b.1 = yi → b.2 = true → False := fun hpb hbt => by
              have h1 := (hreach_from_pair b hpb).2
              have hbeq : b = (b.1, true) := Prod.ext rfl hbt
              exact hNb (hbeq ▸ h1)
            rcases hcz' with haz | hbz
            · have ha_out : a.1 ≠ xi ∧ a.1 ≠ yi := by
                have hnot : ¬ (a.1 = xi ∨ a.1 = yi) := fun hpa => by
                  cases hab : a.2
                  · rcases hpa with h1 | h1 <;> simp [h1, hab, hzx, hzy] at haz
                  · exact ha_not_true hpa hab
                exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
              refine (Clause.eval_eq_true_iff _ _).2 ⟨a, by simp, hsat_out a ha_out.1 ha_out.2 ?_⟩
              rwa [hz''_of_not_in a ha_out.1 ha_out.2 hNa hNa_neg]
            · have hb_out : b.1 ≠ xi ∧ b.1 ≠ yi := by
                have hnot : ¬ (b.1 = xi ∨ b.1 = yi) := fun hpb => by
                  cases hbb : b.2
                  · rcases hpb with h1 | h1 <;> simp [h1, hbb, hzx, hzy] at hbz
                  · exact hb_not_true hpb hbb
                exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
              refine (Clause.eval_eq_true_iff _ _).2 ⟨b, by simp, hsat_out b hb_out.1 hb_out.2 ?_⟩
              rwa [hz''_of_not_in b hb_out.1 hb_out.2 hNb hNb_neg]
      · simp at hc_len
    have h1 := heval_both true
    have h0 := heval_both false
    have hsame_ip : ipFun n (setPair true) = ipFun n (setPair false) := by
      rcases hφ.2 with hcons | hcons
      · rw [hcons _ h1, hcons _ h0]
      · rw [Eq.mp (Bool.not_eq_true' _) (hcons _ h1), Eq.mp (Bool.not_eq_true' _) (hcons _ h0)]
    have hdiff_ip : ipFun n (setPair true) ≠ ipFun n (setPair false) := by
      have hfst (b : Bool) : fstBits (setPair b) = Function.update (fstBits z'') i b := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [setPair, fstBits_apply, xi, hxi_ne_yi]
        · have hne1 : Fin.castAdd n j ≠ xi := fun h => hji (Fin.ext (by
            have := congrArg Fin.val h; simpa [xi] using this))
          have hne2 : Fin.castAdd n j ≠ yi := fun h => by
            have := congrArg Fin.val h; simp [yi] at this; omega
          dsimp only [setPair]
          rw [fstBits_apply, Function.update_of_ne hne2, Function.update_of_ne hne1,
            Function.update_of_ne hji, fstBits_apply]
      have hsnd (b : Bool) : sndBits (setPair b) = Function.update (sndBits z'') i b := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [setPair, sndBits_apply, yi]
        · have hne1 : Fin.natAdd n j ≠ xi := fun h => by
            have := congrArg Fin.val h; simp [xi, Fin.natAdd] at this; omega
          have hne2 : Fin.natAdd n j ≠ yi := fun h => hji (Fin.ext (by
            have := congrArg Fin.val h; simp [yi, Fin.natAdd] at this; omega))
          dsimp only [setPair]
          rw [sndBits_apply, Function.update_of_ne hne2, Function.update_of_ne hne1,
            Function.update_of_ne hji, sndBits_apply]
      have hfst1 := hfst true
      have hsnd1 := hsnd true
      have hfst0 := hfst false
      have hsnd0 := hsnd false
      simp only [ipFun_eq_dotProduct, hfst1, hsnd1, hfst0, hsnd0, dotProduct]
      rw [← Finset.add_sum_erase univ _ (mem_univ i),
        ← Finset.add_sum_erase univ (fun j => Function.update (fstBits z'') i false j *
          Function.update (sndBits z'') i false j) (mem_univ i)]
      have hrest :
          ∑ j ∈ univ.erase i,
              Function.update (fstBits z'') i true j * Function.update (sndBits z'') i true j =
            ∑ j ∈ univ.erase i,
              Function.update (fstBits z'') i false j *
                Function.update (sndBits z'') i false j := by
        refine sum_congr rfl fun j hj => ?_
        have hne := (mem_erase.1 hj).1
        simp [Function.update_of_ne hne]
      rw [hrest, Function.update_self, Function.update_self, Function.update_self,
        Function.update_self]
      cases (∑ j ∈ univ.erase i,
        Function.update (fstBits z'') i false j * Function.update (sndBits z'') i false j) <;>
        decide
    exact hdiff_ip hsame_ip

end Papers.lipics_mfcs_2023_51
