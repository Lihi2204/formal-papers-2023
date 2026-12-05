module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonielly Garcia Rodrigues, Eduardo Mario
   Dias, "Proofs of valid categorical syllogisms in one diagrammatic and two symbolic axiomatic
   systems", arXiv:2308.12973 (v1), https://arxiv.org/abs/2308.12973v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12973.EulerDiagrams
public import Papers.arxiv_2308_12973.LeibnizCayleySyllogisms
public import Papers.arxiv_2308_12973.McCollLaddSyllogisms

/-!
# Connection Between the Symbolic Axiomatic Systems and Expressiveness Hierarchy

This module formalizes Section 8 ("Connection between the symbolic axiomatic systems",
Subsections 8.1 and 8.2, and Figure 9) of Antonielly Garcia Rodrigues and Eduardo Mario Dias,
*"Proofs of valid categorical syllogisms in one diagrammatic and two symbolic axiomatic systems"*
(`arXiv:2308.12973v1`), under standard Lean axioms:

1. **Deriving McColl–Ladd from Leibniz–Cayley and strictness $\mathrm{ML} < \mathrm{LC}$
   (Section 8.1)**:
   - Bridge definitions `lcToMlSub` (`bc = b`) and `lcToMlConj` (`bc ≠ empty`), equivalence of
     categorical forms `A`, `E`, `I`, `O` under `LeibnizCayleyAlgebra.toMcCollLaddAlgebra`
     (`mlA_toMcCollLadd_iff_lcA`..`mlO_toMcCollLadd_iff_lcO`), and equivalence of `*` under
     multiplicative idempotence (`mlStar_toMcCollLadd_iff_lcStar_of_idem`).
   - Explicit derivations `lc_derives_ml1`..`lc_derives_ml5` of the five McColl–Ladd axioms from
     the Leibniz–Cayley axioms.
   - Inhabitation step `ml_inhabitation_step` (`S1`), unconditional inhabitation monotonicity
     `ml_inhabitation_mono` (`S2`), conditional form `ml_inhabitation_mono_of_right`,
     unprovability of `mlI b c → mlStar c` (`ml_not_provable_conj_self_right` from
     `McCollLaddSyllogisms`), the `Fin 4` witness `ml_inhabitation_mono_without_ml4_and_right`,
     unconditional inhabitation monotonicity `lc_inhabitation_mono` and greatest lower bound
     composition `lc_glb` in `LeibnizCayleyAlgebra`, and strictness
     `ml_strictly_weaker_than_lc`.
2. **Boolean lattices and their derived calculus (Section 8.2.1)**:
   - The 14-axiom complemented distributive lattice class `BooleanLattice` (`inf`, `sup`, `compl`,
     `bot`, `top`), all derived lattice and De Morgan theorems (`bl_inf_bot`, `bl_sup_top`,
     `bl_inf_eq_left_iff_sup_eq_right`, `bl_antisymm`, `bl_compl_compl`, `bl_eq_iff_compl_eq`,
     `bl_unique_compl_1`, `bl_unique_compl_2`, `bl_compl_inf`, `bl_compl_sup`, `bl_compl_top`,
     `bl_compl_bot`), and the canonical bridge `BooleanAlgebra.toBooleanLattice` (plus
     `Set.instBooleanLattice`).
3. **Deriving Leibniz–Cayley from Boolean lattices, strictness $\mathrm{LC} < \mathrm{BL}$,
   Leibniz's *est Ens* system, and Figure 9 (Section 8.2.2)**:
   - Explicit derivations `bl_derives_lc1`..`bl_derives_lc5` and the bridge
     `BooleanLattice.toLeibnizCayleyAlgebra`.
   - Strictness `lc_strictly_weaker_than_bl`, including `lc_not_provable_mul_mul_left_eq`
     refuting `(bc)b = cb` on `Option ℕ` at `b = some 1, c = some 0` alongside failures of
     involution, idempotence, and non-contradiction.
   - Leibniz's *est Ens* algebra `LeibnizEnsAlgebra` (without `empty` or `≠`), categorical forms
     `ensA`, `ensE`, `ensI`, `ensO`, `ensStar`, mutual interpretability bridges
     `leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra` and `leibnizCayleyAlgebra_toLeibnizEnsAlgebra`,
     round-trip correspondence `ens b ↔ b ≠ empty`, and all 24 categorical syllogisms
     `ens_barbara1`..`ens_calemos4`.
   - The full expressiveness hierarchy theorem `hierarchy_ML_lt_LC_lt_BL` (Figure 9) and joint
     non-vacuity `set_fin3_nonvacuous_hierarchy` on `Set (Fin 3)` with `s = {0}`, `m = {0, 1}`,
     `p = {0, 1, 2}`.

## Main declarations

- `Papers.arxiv_2308_12973.lcToMlSub`, `Papers.arxiv_2308_12973.lcToMlConj`,
  `Papers.arxiv_2308_12973.mlA_toMcCollLadd_iff_lcA` ..
  `Papers.arxiv_2308_12973.mlStar_toMcCollLadd_iff_lcStar_of_idem`,
  `Papers.arxiv_2308_12973.lc_derives_ml1` .. `Papers.arxiv_2308_12973.lc_derives_ml5`,
  `Papers.arxiv_2308_12973.ml_inhabitation_step`,
  `Papers.arxiv_2308_12973.ml_inhabitation_mono`,
  `Papers.arxiv_2308_12973.ml_inhabitation_mono_of_right`,
  `Papers.arxiv_2308_12973.ml_inhabitation_mono_without_ml4_and_right`,
  `Papers.arxiv_2308_12973.lc_inhabitation_mono`, `Papers.arxiv_2308_12973.lc_glb`,
  `Papers.arxiv_2308_12973.ml_strictly_weaker_than_lc`.
- `Papers.arxiv_2308_12973.BooleanLattice`,
  `Papers.arxiv_2308_12973.BooleanAlgebra.toBooleanLattice`,
  `Papers.arxiv_2308_12973.bl_inf_bot`, `Papers.arxiv_2308_12973.bl_sup_top`,
  `Papers.arxiv_2308_12973.bl_inf_eq_left_iff_sup_eq_right`,
  `Papers.arxiv_2308_12973.bl_antisymm`, `Papers.arxiv_2308_12973.bl_compl_compl`,
  `Papers.arxiv_2308_12973.bl_eq_iff_compl_eq`,
  `Papers.arxiv_2308_12973.bl_unique_compl_1`,
  `Papers.arxiv_2308_12973.bl_unique_compl_2`,
  `Papers.arxiv_2308_12973.bl_compl_inf`, `Papers.arxiv_2308_12973.bl_compl_sup`,
  `Papers.arxiv_2308_12973.bl_compl_top`, `Papers.arxiv_2308_12973.bl_compl_bot`.
- `Papers.arxiv_2308_12973.BooleanLattice.toLeibnizCayleyAlgebra`,
  `Papers.arxiv_2308_12973.bl_derives_lc1` .. `Papers.arxiv_2308_12973.bl_derives_lc5`,
  `Papers.arxiv_2308_12973.lc_not_provable_mul_mul_left_eq`,
  `Papers.arxiv_2308_12973.lc_strictly_weaker_than_bl`.
- `Papers.arxiv_2308_12973.LeibnizEnsAlgebra`,
  `Papers.arxiv_2308_12973.ensA`, `Papers.arxiv_2308_12973.ensE`,
  `Papers.arxiv_2308_12973.ensI`, `Papers.arxiv_2308_12973.ensO`,
  `Papers.arxiv_2308_12973.ensStar`,
  `Papers.arxiv_2308_12973.leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra`,
  `Papers.arxiv_2308_12973.leibnizCayleyAlgebra_toLeibnizEnsAlgebra`,
  `Papers.arxiv_2308_12973.ens_barbara1` .. `Papers.arxiv_2308_12973.ens_calemos4`.
- `Papers.arxiv_2308_12973.hierarchy_ML_lt_LC_lt_BL`,
  `Papers.arxiv_2308_12973.set_fin3_nonvacuous_hierarchy`.

## Source correspondence

- `arXiv:2308.12973v1`, Section 8.1: bridge definitions `D1` and `D2`, translation of
  categorical forms, derivations of `(ML1)`–`(ML5)` from `(LC1)`–`(LC5)`, inhabitation
  monotonicity `S1`/`S2`, greatest lower bound in LC, and strictness `ML < LC`.
- `arXiv:2308.12973v1`, Section 8.2.1: Boolean lattice axioms and derived theorems.
- `arXiv:2308.12973v1`, Section 8.2.2 and Figure 9: derivations of `(LC1)`–`(LC5)` from BL,
  strictness `LC < BL` (including `(bc)b = cb`), equivalence of Leibniz's *est Ens* system with
  LC, and the expressiveness hierarchy `ML < LC < BL`.

## Formalization Notes

- In `arXiv:2308.12973v1`, Section 8.1 (p. 21, footnote), it is claimed that proving covariance of
  inhabitation `S2` (`b ⋓ b, b ⊆ c ⊢ c ⋓ c`) in ML requires `(ML4)` and the extra assumption
  `b ⋓ c ⊢ c ⋓ c`. While `b ⋓ c ⊢ c ⋓ c` is indeed unprovable in `McCollLaddAlgebra`
  (`ml_not_provable_conj_self_right`), `S2` (`ml_inhabitation_mono : mlStar b → mlA b c →
  mlStar c`) holds unconditionally in every `McCollLaddAlgebra` from `(ML1)` and `(ML5)` alone via
  `mlStar b → mlI b c → mlI c b → mlStar c`, without using `(ML4)` or `b ⋓ c ⊢ c ⋓ c` (witnessed
  on `Fin 4` in `ml_inhabitation_mono_without_ml4_and_right`).
-/

@[expose] public section

namespace Papers.arxiv_2308_12973

open PaperLib
open TermLogic

/-! ### Section 8.1: Deriving ML from LC and Strictness `ML < LC` -/

section DerivingMLFromLC

variable {α : Type*}

/-- Bridge definition `D1` interpreting McColl–Ladd subclass inclusion `b ⊆ c` in a
`LeibnizCayleyAlgebra` as `mul b c = b`. -/
def lcToMlSub [LeibnizCayleyAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyAlgebra.mul b c = b

/-- Bridge definition `D2` interpreting McColl–Ladd conjointness `b ⋓ c` in a
`LeibnizCayleyAlgebra` as `mul b c ≠ empty`. -/
def lcToMlConj [LeibnizCayleyAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyAlgebra.mul b c ≠ LeibnizCayleyAlgebra.empty

/-- Definitional expansion of `lcToMlSub`. -/
lemma lcToMlSub_def [LeibnizCayleyAlgebra α] (b c : α) :
    lcToMlSub b c = (LeibnizCayleyAlgebra.mul b c = b) := rfl

/-- Definitional expansion of `lcToMlConj`. -/
lemma lcToMlConj_def [LeibnizCayleyAlgebra α] (b c : α) :
    lcToMlConj b c = (LeibnizCayleyAlgebra.mul b c ≠ LeibnizCayleyAlgebra.empty) := rfl

/-- Equational characterization of `lcToMlSub`. -/
@[simp, grind =]
theorem lcToMlSub_iff [LeibnizCayleyAlgebra α] (b c : α) :
    lcToMlSub b c ↔ LeibnizCayleyAlgebra.mul b c = b := Iff.rfl

/-- Inequality characterization of `lcToMlConj`. -/
@[simp, grind =]
theorem lcToMlConj_iff [LeibnizCayleyAlgebra α] (b c : α) :
    lcToMlConj b c ↔ LeibnizCayleyAlgebra.mul b c ≠ LeibnizCayleyAlgebra.empty := Iff.rfl

/-- Under `LeibnizCayleyAlgebra.toMcCollLaddAlgebra`, `mlA b c` coincides with `lcA b c`. -/
theorem mlA_toMcCollLadd_iff_lcA [LeibnizCayleyAlgebra α] (b c : α) :
    @mlA α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c ↔ lcA b c := Iff.rfl

/-- Under `LeibnizCayleyAlgebra.toMcCollLaddAlgebra`, `mlE b c` coincides with `lcE b c`. -/
theorem mlE_toMcCollLadd_iff_lcE [LeibnizCayleyAlgebra α] (b c : α) :
    @mlE α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c ↔ lcE b c := Iff.rfl

/-- Under `LeibnizCayleyAlgebra.toMcCollLaddAlgebra`, `mlI b c` coincides with `lcI b c`. -/
theorem mlI_toMcCollLadd_iff_lcI [LeibnizCayleyAlgebra α] (b c : α) :
    @mlI α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c ↔ lcI b c := Iff.rfl

/-- Under `LeibnizCayleyAlgebra.toMcCollLaddAlgebra`, `mlO b c` coincides with `lcO b c`. -/
theorem mlO_toMcCollLadd_iff_lcO [LeibnizCayleyAlgebra α] (b c : α) :
    @mlO α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c ↔ lcO b c := Iff.rfl

/-- Under `LeibnizCayleyAlgebra.toMcCollLaddAlgebra`, `mlStar b` (`mul b b ≠ empty`) coincides
with `lcStar b` (`b ≠ empty`) whenever `b` is multiplicatively idempotent (`mul b b = b`). -/
theorem mlStar_toMcCollLadd_iff_lcStar_of_idem [LeibnizCayleyAlgebra α] {b : α}
    (hidem : LeibnizCayleyAlgebra.mul b b = b) :
    @mlStar α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b ↔ lcStar b := by
  rw [@mlStar_iff α LeibnizCayleyAlgebra.toMcCollLaddAlgebra,
    LeibnizCayleyAlgebra.toMcCollLaddAlgebra_conj, hidem, lcStar_iff]

/-- Derivation of `(ML1)` (I-conversion) from `(D2)` and `(LC1)`. -/
theorem lc_derives_ml1 [LeibnizCayleyAlgebra α] (b c : α) :
    lcToMlConj b c ↔ lcToMlConj c b := by
  rw [lcToMlConj_iff, lcToMlConj_iff, LeibnizCayleyAlgebra.mul_comm]

/-- Derivation of `(ML2)` (A-transposition) from `(D1)` and `(LC4)`. -/
theorem lc_derives_ml2 [LeibnizCayleyAlgebra α] (b c : α) :
    lcToMlSub b c ↔
      lcToMlSub (LeibnizCayleyAlgebra.compl c) (LeibnizCayleyAlgebra.compl b) :=
  LeibnizCayleyAlgebra.mul_eq_self_iff_compl b c

/-- Derivation of `(ML3)` (E-transposition) from `(D1)` and `(LC5)`. -/
theorem lc_derives_ml3 [LeibnizCayleyAlgebra α] (b c : α) :
    lcToMlSub b (LeibnizCayleyAlgebra.compl c) ↔
      lcToMlSub c (LeibnizCayleyAlgebra.compl b) :=
  LeibnizCayleyAlgebra.mul_compl_eq_self_iff b c

/-- Derivation of `(ML4)` (Barbara-1) from `(D1)` and `(LC2)`. -/
theorem lc_derives_ml4 [LeibnizCayleyAlgebra α] {b c d : α}
    (hbc : lcToMlSub b c) (hcd : lcToMlSub c d) : lcToMlSub b d := by
  rw [lcToMlSub_iff] at hbc hcd ⊢
  calc
    LeibnizCayleyAlgebra.mul b d
      = LeibnizCayleyAlgebra.mul (LeibnizCayleyAlgebra.mul b c) d := by rw [hbc]
    _ = LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.mul c d) :=
      (LeibnizCayleyAlgebra.mul_assoc b c d).symm
    _ = LeibnizCayleyAlgebra.mul b c := by rw [hcd]
    _ = b := hbc

/-- Derivation of `(ML5)` (Darii-1) from `(D2)`, `(D1)`, `(LC1)`, `(LC2)`, and `(LC3)`. -/
theorem lc_derives_ml5 [LeibnizCayleyAlgebra α] {b c d : α}
    (hbc : lcToMlConj b c) (hcd : lcToMlSub c d) : lcToMlConj b d := by
  rw [lcToMlConj_iff] at hbc ⊢
  rw [lcToMlSub_iff] at hcd
  have h1 : LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.mul c d) ≠
      LeibnizCayleyAlgebra.empty := by
    rwa [hcd]
  have h2 : LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.mul d c) ≠
      LeibnizCayleyAlgebra.empty := by
    rwa [LeibnizCayleyAlgebra.mul_comm c d] at h1
  have h3 : LeibnizCayleyAlgebra.mul (LeibnizCayleyAlgebra.mul b d) c ≠
      LeibnizCayleyAlgebra.empty := by
    rwa [LeibnizCayleyAlgebra.mul_assoc b d c] at h2
  rw [LeibnizCayleyAlgebra.mul_comm (LeibnizCayleyAlgebra.mul b d) c] at h3
  exact LeibnizCayleyAlgebra.mul_ne_empty_right h3

/-- Inhabitation step `S1` in `McCollLaddAlgebra`: `mlStar b → mlA b c → mlI b c`, derived by
instantiating `(ML5)` with `(b, b, c)`. -/
theorem ml_inhabitation_step [McCollLaddAlgebra α] {b c : α}
    (hb : mlStar b) (hbc : mlA b c) : mlI b c :=
  ml5_darii1 hb hbc

/-- Unconditional covariance of inhabitation `S2` in `McCollLaddAlgebra`: `mlStar b → mlA b c →
mlStar c`, proved from `(ML1)` and `(ML5)` alone via `mlStar b → mlI b c → mlI c b → mlStar c`. -/
theorem ml_inhabitation_mono [McCollLaddAlgebra α] {b c : α}
    (hb : mlStar b) (hbc : mlA b c) : mlStar c :=
  ml5_darii1 ((ml1_iconversion b c).mp (ml5_darii1 hb hbc)) hbc

/-- Conditional covariance of inhabitation `S2` in `McCollLaddAlgebra`: assuming right-factor
inhabitation `∀ x y, mlI x y → mlStar y`, `mlStar b` and `mlA b c` imply `mlStar c`. -/
theorem ml_inhabitation_mono_of_right [McCollLaddAlgebra α]
    (hright : ∀ x y : α, mlI x y → mlStar y) {b c : α}
    (hb : mlStar b) (hbc : mlA b c) : mlStar c :=
  hright b c (ml_inhabitation_step hb hbc)

/-- Unprovability of `mlI b c → mlStar c` in `McCollLaddAlgebra`, restated in terms of `mlI` and
`mlStar` from `ml_not_provable_conj_self_right`. -/
theorem ml_not_provable_mlI_imp_mlStar :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α), mlI b c → mlStar c :=
  ml_not_provable_conj_self_right

/-- Finite witness on `Fin 4` refuting the claim that covariance of inhabitation `S2` requires
`(ML4)` and `b ⋓ c ⊢ c ⋓ c`: `(Fin 4, sub, conj)` satisfies `(ML1)`, `(ML5)`, and non-vacuous
`S2` (`conj 0 0 ∧ sub 0 1 ∧ conj 1 1` with `0 ≠ 1`) while failing both `(ML4)` (`sub 2 3 ∧
sub 3 1 ∧ ¬ sub 2 1`) and right-factor inhabitation (`conj 1 2 ∧ ¬ conj 2 2`). -/
theorem ml_inhabitation_mono_without_ml4_and_right :
    ∃ (sub conj : Fin 4 → Fin 4 → Prop),
      (∀ b c, conj b c → conj c b) ∧
      (∀ b c d, conj b c → sub c d → conj b d) ∧
      (∀ b c, conj b b → sub b c → conj c c) ∧
      ((0 : Fin 4) ≠ 1 ∧ conj 0 0 ∧ sub 0 1 ∧ conj 1 1) ∧
      (sub 2 3 ∧ sub 3 1 ∧ ¬ sub 2 1) ∧
      (conj 1 2 ∧ ¬ conj 2 2) := by
  let sub : Fin 4 → Fin 4 → Prop := fun b c ↦
    ((b == 0 && c == 0) || (b == 0 && c == 1) ||
      (b == 2 && c == 3) || (b == 3 && c == 1)) = true
  let conj : Fin 4 → Fin 4 → Prop := fun b c ↦
    ((b == 0 && c == 0) || (b == 0 && c == 1) || (b == 1 && c == 0) ||
      (b == 1 && c == 1) || (b == 1 && c == 2) || (b == 2 && c == 1) ||
      (b == 1 && c == 3) || (b == 3 && c == 1)) = true
  refine ⟨sub, conj, ?_⟩
  decide

/-- Unconditional covariance of inhabitation in `LeibnizCayleyAlgebra`: if `lcStar b`
(`b ≠ empty`) and `lcA b c` (`mul b c = b`), then `lcStar c` (`c ≠ empty`). -/
theorem lc_inhabitation_mono [LeibnizCayleyAlgebra α] {b c : α}
    (hb : lcStar b) (hbc : lcA b c) : lcStar c :=
  LeibnizCayleyAlgebra.ne_empty_of_mul_eq_self hb hbc

/-- Greatest lower bound property in `LeibnizCayleyAlgebra`: if `lcA b c` (`mul b c = b`) and
`lcA b d` (`mul b d = b`), then `lcA b (mul c d)` (`mul b (mul c d) = b`). -/
theorem lc_glb [LeibnizCayleyAlgebra α] {b c d : α}
    (hbc : lcA b c) (hbd : lcA b d) : lcA b (LeibnizCayleyAlgebra.mul c d) :=
  LeibnizCayleyAlgebra.mul_mul_eq_self hbc hbd

/-- Strictness `ML < LC`: every `LeibnizCayleyAlgebra` induces a `McCollLaddAlgebra` via
`LeibnizCayleyAlgebra.toMcCollLaddAlgebra` preserving `A`, `E`, `I`, `O` and deriving
`(ML1)`–`(ML5)` while unconditionally satisfying `lcI b c → lcStar c`, whereas
`McCollLaddAlgebra` cannot prove `mlI b c → mlStar c`
(`exists_mcCollLaddAlgebra_not_conj_self_right`) and admits models on `Bool` not induced by any
`LeibnizCayleyAlgebra Bool`. -/
theorem ml_strictly_weaker_than_lc :
    (∀ (α : Type) [LeibnizCayleyAlgebra α] (b c : α),
      (@mlA α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c ↔ lcA b c) ∧
      (@mlE α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c ↔ lcE b c) ∧
      (@mlI α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c ↔ lcI b c) ∧
      (@mlO α LeibnizCayleyAlgebra.toMcCollLaddAlgebra b c ↔ lcO b c)) ∧
    (∀ (α : Type) [LeibnizCayleyAlgebra α] (b c : α), lcI b c → lcStar c) ∧
    (∃ (α : Type) (M : McCollLaddAlgebra α) (b c : α),
      @mlI α M b c ∧ ¬ @mlStar α M c) ∧
    (∃ M : McCollLaddAlgebra Bool,
      ∀ L : LeibnizCayleyAlgebra Bool,
        @LeibnizCayleyAlgebra.toMcCollLaddAlgebra Bool L ≠ M) := by
  refine ⟨fun α _ b c ↦ ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩,
    fun α _ b c h ↦ LeibnizCayleyAlgebra.mul_ne_empty_right h, ?_, ?_⟩
  · obtain ⟨M, b, c, hbc, hcc⟩ := TermLogic.exists_mcCollLaddAlgebra_not_conj_self_right
    exact ⟨Bool, M, b, c, hbc, hcc⟩
  · obtain ⟨M, b, c, hbc, hcc⟩ := TermLogic.exists_mcCollLaddAlgebra_not_conj_self_right
    refine ⟨M, fun L hEq ↦ ?_⟩
    have hmul : @LeibnizCayleyAlgebra.mul Bool L b c ≠ @LeibnizCayleyAlgebra.empty Bool L := by
      have hconj : @McCollLaddAlgebra.conj Bool
          (@LeibnizCayleyAlgebra.toMcCollLaddAlgebra Bool L) b c := by
        rw [hEq]
        exact hbc
      exact hconj
    have hb : b ≠ @LeibnizCayleyAlgebra.empty Bool L :=
      @LeibnizCayleyAlgebra.mul_ne_empty_left Bool L b c hmul
    have hc : c ≠ @LeibnizCayleyAlgebra.empty Bool L :=
      @LeibnizCayleyAlgebra.mul_ne_empty_right Bool L b c hmul
    cases b <;> cases c <;> cases h_emp : @LeibnizCayleyAlgebra.empty Bool L <;> simp_all

end DerivingMLFromLC

/-! ### Section 8.2.1: Boolean Lattice Axioms and Derived Theorems -/

section BooleanLatticeTheory

/-- A complemented distributive bounded lattice `(α, inf, sup, compl, bot, top)` axiomatized by
the 14 Boolean lattice laws: idempotence, commutativity, and associativity of `inf` and `sup`,
absorption, mutual distributivity, identity elements `top` and `bot`, and complementarity. -/
@[ext]
class BooleanLattice (α : Type*) where
  /-- Lattice meet (conjunction / intersection) operation on `α`. -/
  inf : α → α → α
  /-- Lattice join (disjunction / union) operation on `α`. -/
  sup : α → α → α
  /-- Complement (negation) operation on `α`. -/
  compl : α → α
  /-- Least (bottom / empty) element of `α`. -/
  bot : α
  /-- Greatest (top / universal) element of `α`. -/
  top : α
  /-- Idempotence of meet: `inf b b = b`. -/
  inf_idem : ∀ b : α, inf b b = b
  /-- Idempotence of join: `sup b b = b`. -/
  sup_idem : ∀ b : α, sup b b = b
  /-- Commutativity of meet: `inf b c = inf c b`. -/
  inf_comm : ∀ b c : α, inf b c = inf c b
  /-- Commutativity of join: `sup b c = sup c b`. -/
  sup_comm : ∀ b c : α, sup b c = sup c b
  /-- Associativity of meet: `inf (inf b c) d = inf b (inf c d)`. -/
  inf_assoc : ∀ b c d : α, inf (inf b c) d = inf b (inf c d)
  /-- Associativity of join: `sup (sup b c) d = sup b (sup c d)`. -/
  sup_assoc : ∀ b c d : α, sup (sup b c) d = sup b (sup c d)
  /-- Absorption of join into meet: `inf b (sup b c) = b`. -/
  inf_sup_self : ∀ b c : α, inf b (sup b c) = b
  /-- Absorption of meet into join: `sup b (inf b c) = b`. -/
  sup_inf_self : ∀ b c : α, sup b (inf b c) = b
  /-- Distributivity of meet over join: `inf b (sup c d) = sup (inf b c) (inf b d)`. -/
  inf_sup_left : ∀ b c d : α, inf b (sup c d) = sup (inf b c) (inf b d)
  /-- Distributivity of join over meet: `sup b (inf c d) = inf (sup b c) (sup b d)`. -/
  sup_inf_left : ∀ b c d : α, sup b (inf c d) = inf (sup b c) (sup b d)
  /-- Identity law for meet with top: `inf b top = b`. -/
  inf_top_eq : ∀ b : α, inf b top = b
  /-- Identity law for join with bottom: `sup b bot = b`. -/
  sup_bot_eq : ∀ b : α, sup b bot = b
  /-- Complementarity law for meet: `inf b (compl b) = bot`. -/
  inf_compl_eq_bot : ∀ b : α, inf b (compl b) = bot
  /-- Complementarity law for join: `sup b (compl b) = top`. -/
  sup_compl_eq_top : ∀ b : α, sup b (compl b) = top

section DerivedTheorems

variable {α : Type*} [BooleanLattice α]

/-- Dominating element for meet / least element: `inf b bot = bot`. -/
@[simp]
theorem bl_inf_bot (b : α) :
    BooleanLattice.inf b BooleanLattice.bot = BooleanLattice.bot := by
  calc
    BooleanLattice.inf b BooleanLattice.bot
      = BooleanLattice.inf b (BooleanLattice.inf b (BooleanLattice.compl b)) := by
        rw [BooleanLattice.inf_compl_eq_bot]
    _ = BooleanLattice.inf (BooleanLattice.inf b b) (BooleanLattice.compl b) :=
      (BooleanLattice.inf_assoc b b (BooleanLattice.compl b)).symm
    _ = BooleanLattice.inf b (BooleanLattice.compl b) := by
      rw [BooleanLattice.inf_idem]
    _ = BooleanLattice.bot := BooleanLattice.inf_compl_eq_bot b

/-- Dominating element for join / greatest element: `sup b top = top`. -/
@[simp]
theorem bl_sup_top (b : α) :
    BooleanLattice.sup b BooleanLattice.top = BooleanLattice.top := by
  calc
    BooleanLattice.sup b BooleanLattice.top
      = BooleanLattice.sup b (BooleanLattice.sup b (BooleanLattice.compl b)) := by
        rw [BooleanLattice.sup_compl_eq_top]
    _ = BooleanLattice.sup (BooleanLattice.sup b b) (BooleanLattice.compl b) :=
      (BooleanLattice.sup_assoc b b (BooleanLattice.compl b)).symm
    _ = BooleanLattice.sup b (BooleanLattice.compl b) := by
      rw [BooleanLattice.sup_idem]
    _ = BooleanLattice.top := BooleanLattice.sup_compl_eq_top b

/-- Subsumption equivalence with meet and join: `inf b c = b ↔ sup b c = c`. -/
theorem bl_inf_eq_left_iff_sup_eq_right (b c : α) :
    BooleanLattice.inf b c = b ↔ BooleanLattice.sup b c = c := by
  constructor
  · intro h
    calc
      BooleanLattice.sup b c
        = BooleanLattice.sup (BooleanLattice.inf b c) c := by rw [h]
      _ = BooleanLattice.sup c (BooleanLattice.inf b c) :=
        BooleanLattice.sup_comm (BooleanLattice.inf b c) c
      _ = BooleanLattice.sup c (BooleanLattice.inf c b) := by
        rw [BooleanLattice.inf_comm b c]
      _ = c := BooleanLattice.sup_inf_self c b
  · intro h
    calc
      BooleanLattice.inf b c
        = BooleanLattice.inf b (BooleanLattice.sup b c) := by rw [h]
      _ = b := BooleanLattice.inf_sup_self b c

/-- Subsumption and supersumption antisymmetry: if `inf b c = b` and `sup b c = b`, then
`b = c`. -/
theorem bl_antisymm {b c : α}
    (hinf : BooleanLattice.inf b c = b) (hsup : BooleanLattice.sup b c = b) : b = c := by
  calc
    b = BooleanLattice.sup b c := hsup.symm
    _ = BooleanLattice.sup (BooleanLattice.inf b c) c := by rw [hinf]
    _ = BooleanLattice.sup (BooleanLattice.inf c b) c := by
      rw [BooleanLattice.inf_comm b c]
    _ = BooleanLattice.sup c (BooleanLattice.inf c b) :=
      BooleanLattice.sup_comm (BooleanLattice.inf c b) c
    _ = c := BooleanLattice.sup_inf_self c b

/-- Involution of complementation: `compl (compl b) = b`. -/
@[simp]
theorem bl_compl_compl (b : α) :
    BooleanLattice.compl (BooleanLattice.compl b) = b := by
  have hinf : BooleanLattice.inf (BooleanLattice.compl (BooleanLattice.compl b)) b =
      BooleanLattice.compl (BooleanLattice.compl b) := by
    calc
      BooleanLattice.inf (BooleanLattice.compl (BooleanLattice.compl b)) b
        = BooleanLattice.sup
            (BooleanLattice.inf (BooleanLattice.compl (BooleanLattice.compl b)) b)
            BooleanLattice.bot := (BooleanLattice.sup_bot_eq _).symm
      _ = BooleanLattice.sup
            (BooleanLattice.inf (BooleanLattice.compl (BooleanLattice.compl b)) b)
            (BooleanLattice.inf (BooleanLattice.compl b)
              (BooleanLattice.compl (BooleanLattice.compl b))) := by
        rw [BooleanLattice.inf_compl_eq_bot]
      _ = BooleanLattice.sup
            (BooleanLattice.inf (BooleanLattice.compl (BooleanLattice.compl b)) b)
            (BooleanLattice.inf (BooleanLattice.compl (BooleanLattice.compl b))
              (BooleanLattice.compl b)) := by
        rw [BooleanLattice.inf_comm (BooleanLattice.compl b)
          (BooleanLattice.compl (BooleanLattice.compl b))]
      _ = BooleanLattice.inf (BooleanLattice.compl (BooleanLattice.compl b))
            (BooleanLattice.sup b (BooleanLattice.compl b)) :=
        (BooleanLattice.inf_sup_left _ _ _).symm
      _ = BooleanLattice.inf (BooleanLattice.compl (BooleanLattice.compl b))
            BooleanLattice.top := by
        rw [BooleanLattice.sup_compl_eq_top]
      _ = BooleanLattice.compl (BooleanLattice.compl b) := BooleanLattice.inf_top_eq _
  have hsup : BooleanLattice.sup (BooleanLattice.compl (BooleanLattice.compl b)) b =
      BooleanLattice.compl (BooleanLattice.compl b) := by
    calc
      BooleanLattice.sup (BooleanLattice.compl (BooleanLattice.compl b)) b
        = BooleanLattice.inf
            (BooleanLattice.sup (BooleanLattice.compl (BooleanLattice.compl b)) b)
            BooleanLattice.top := (BooleanLattice.inf_top_eq _).symm
      _ = BooleanLattice.inf
            (BooleanLattice.sup (BooleanLattice.compl (BooleanLattice.compl b)) b)
            (BooleanLattice.sup (BooleanLattice.compl b)
              (BooleanLattice.compl (BooleanLattice.compl b))) := by
        rw [BooleanLattice.sup_compl_eq_top]
      _ = BooleanLattice.inf
            (BooleanLattice.sup (BooleanLattice.compl (BooleanLattice.compl b)) b)
            (BooleanLattice.sup (BooleanLattice.compl (BooleanLattice.compl b))
              (BooleanLattice.compl b)) := by
        rw [BooleanLattice.sup_comm (BooleanLattice.compl b)
          (BooleanLattice.compl (BooleanLattice.compl b))]
      _ = BooleanLattice.sup (BooleanLattice.compl (BooleanLattice.compl b))
            (BooleanLattice.inf b (BooleanLattice.compl b)) :=
        (BooleanLattice.sup_inf_left _ _ _).symm
      _ = BooleanLattice.sup (BooleanLattice.compl (BooleanLattice.compl b))
            BooleanLattice.bot := by
        rw [BooleanLattice.inf_compl_eq_bot]
      _ = BooleanLattice.compl (BooleanLattice.compl b) := BooleanLattice.sup_bot_eq _
  exact bl_antisymm hinf hsup

/-- Complementation of equivalent terms: `b = c ↔ compl b = compl c`. -/
theorem bl_eq_iff_compl_eq (b c : α) :
    b = c ↔ BooleanLattice.compl b = BooleanLattice.compl c := by
  constructor
  · intro h
    rw [h]
  · intro h
    calc
      b = BooleanLattice.compl (BooleanLattice.compl b) := (bl_compl_compl b).symm
      _ = BooleanLattice.compl (BooleanLattice.compl c) := by rw [h]
      _ = c := bl_compl_compl c

/-- Unique complementation (form 1): if `inf b c = bot` and `sup b c = top`, then
`c = compl b`. -/
theorem bl_unique_compl_1 {b c : α}
    (hinf : BooleanLattice.inf b c = BooleanLattice.bot)
    (hsup : BooleanLattice.sup b c = BooleanLattice.top) :
    c = BooleanLattice.compl b := by
  calc
    c = BooleanLattice.inf c BooleanLattice.top := (BooleanLattice.inf_top_eq c).symm
    _ = BooleanLattice.inf c (BooleanLattice.sup b (BooleanLattice.compl b)) := by
      rw [BooleanLattice.sup_compl_eq_top]
    _ = BooleanLattice.sup (BooleanLattice.inf c b)
          (BooleanLattice.inf c (BooleanLattice.compl b)) :=
      BooleanLattice.inf_sup_left c b (BooleanLattice.compl b)
    _ = BooleanLattice.sup (BooleanLattice.inf b c)
          (BooleanLattice.inf c (BooleanLattice.compl b)) := by
      rw [BooleanLattice.inf_comm c b]
    _ = BooleanLattice.sup BooleanLattice.bot
          (BooleanLattice.inf c (BooleanLattice.compl b)) := by
      rw [hinf]
    _ = BooleanLattice.sup (BooleanLattice.inf b (BooleanLattice.compl b))
          (BooleanLattice.inf c (BooleanLattice.compl b)) := by
      rw [BooleanLattice.inf_compl_eq_bot]
    _ = BooleanLattice.sup (BooleanLattice.inf (BooleanLattice.compl b) b)
          (BooleanLattice.inf (BooleanLattice.compl b) c) := by
      rw [BooleanLattice.inf_comm b (BooleanLattice.compl b),
        BooleanLattice.inf_comm c (BooleanLattice.compl b)]
    _ = BooleanLattice.inf (BooleanLattice.compl b) (BooleanLattice.sup b c) :=
      (BooleanLattice.inf_sup_left (BooleanLattice.compl b) b c).symm
    _ = BooleanLattice.inf (BooleanLattice.compl b) BooleanLattice.top := by
      rw [hsup]
    _ = BooleanLattice.compl b := BooleanLattice.inf_top_eq (BooleanLattice.compl b)

/-- Unique complementation (form 2): if `inf b (compl c) = bot` and
`sup b (compl c) = top`, then `c = b`. -/
theorem bl_unique_compl_2 {b c : α}
    (hinf : BooleanLattice.inf b (BooleanLattice.compl c) = BooleanLattice.bot)
    (hsup : BooleanLattice.sup b (BooleanLattice.compl c) = BooleanLattice.top) :
    c = b :=
  (bl_eq_iff_compl_eq c b).mpr (bl_unique_compl_1 hinf hsup)

/-- De Morgan's law for meet: `compl (inf b c) = sup (compl b) (compl c)`. -/
theorem bl_compl_inf (b c : α) :
    BooleanLattice.compl (BooleanLattice.inf b c) =
      BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c) := by
  have h1 : BooleanLattice.inf
      (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c))
      (BooleanLattice.compl (BooleanLattice.compl (BooleanLattice.inf b c))) =
      BooleanLattice.bot := by
    calc
      BooleanLattice.inf
          (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c))
          (BooleanLattice.compl (BooleanLattice.compl (BooleanLattice.inf b c)))
        = BooleanLattice.inf
            (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c))
            (BooleanLattice.inf b c) := by
          rw [bl_compl_compl]
      _ = BooleanLattice.inf (BooleanLattice.inf b c)
            (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c)) :=
        BooleanLattice.inf_comm _ _
      _ = BooleanLattice.sup
            (BooleanLattice.inf (BooleanLattice.inf b c) (BooleanLattice.compl b))
            (BooleanLattice.inf (BooleanLattice.inf b c) (BooleanLattice.compl c)) :=
        BooleanLattice.inf_sup_left _ _ _
      _ = BooleanLattice.sup
            (BooleanLattice.inf (BooleanLattice.inf c b) (BooleanLattice.compl b))
            (BooleanLattice.inf (BooleanLattice.inf b c) (BooleanLattice.compl c)) := by
        rw [BooleanLattice.inf_comm b c]
      _ = BooleanLattice.sup
            (BooleanLattice.inf c (BooleanLattice.inf b (BooleanLattice.compl b)))
            (BooleanLattice.inf b (BooleanLattice.inf c (BooleanLattice.compl c))) := by
        rw [BooleanLattice.inf_assoc, BooleanLattice.inf_assoc]
      _ = BooleanLattice.sup
            (BooleanLattice.inf c BooleanLattice.bot)
            (BooleanLattice.inf b BooleanLattice.bot) := by
        rw [BooleanLattice.inf_compl_eq_bot, BooleanLattice.inf_compl_eq_bot]
      _ = BooleanLattice.sup BooleanLattice.bot BooleanLattice.bot := by
        rw [bl_inf_bot, bl_inf_bot]
      _ = BooleanLattice.bot := BooleanLattice.sup_idem BooleanLattice.bot
  have h2 : BooleanLattice.sup
      (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c))
      (BooleanLattice.compl (BooleanLattice.compl (BooleanLattice.inf b c))) =
      BooleanLattice.top := by
    calc
      BooleanLattice.sup
          (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c))
          (BooleanLattice.compl (BooleanLattice.compl (BooleanLattice.inf b c)))
        = BooleanLattice.sup
            (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c))
            (BooleanLattice.inf b c) := by
          rw [bl_compl_compl]
      _ = BooleanLattice.inf
            (BooleanLattice.sup
              (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c)) b)
            (BooleanLattice.sup
              (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c)) c) :=
        BooleanLattice.sup_inf_left _ _ _
      _ = BooleanLattice.inf
            (BooleanLattice.sup b
              (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c)))
            (BooleanLattice.sup
              (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c)) c) := by
        rw [BooleanLattice.sup_comm
          (BooleanLattice.sup (BooleanLattice.compl b) (BooleanLattice.compl c)) b]
      _ = BooleanLattice.inf
            (BooleanLattice.sup
              (BooleanLattice.sup b (BooleanLattice.compl b)) (BooleanLattice.compl c))
            (BooleanLattice.sup (BooleanLattice.compl b)
              (BooleanLattice.sup (BooleanLattice.compl c) c)) := by
        rw [BooleanLattice.sup_assoc b (BooleanLattice.compl b) (BooleanLattice.compl c),
          BooleanLattice.sup_assoc (BooleanLattice.compl b) (BooleanLattice.compl c) c]
      _ = BooleanLattice.inf
            (BooleanLattice.sup BooleanLattice.top (BooleanLattice.compl c))
            (BooleanLattice.sup (BooleanLattice.compl b)
              (BooleanLattice.sup c (BooleanLattice.compl c))) := by
        rw [BooleanLattice.sup_compl_eq_top,
          BooleanLattice.sup_comm (BooleanLattice.compl c) c]
      _ = BooleanLattice.inf
            (BooleanLattice.sup (BooleanLattice.compl c) BooleanLattice.top)
            (BooleanLattice.sup (BooleanLattice.compl b) BooleanLattice.top) := by
        rw [BooleanLattice.sup_comm BooleanLattice.top (BooleanLattice.compl c),
          BooleanLattice.sup_compl_eq_top]
      _ = BooleanLattice.inf BooleanLattice.top BooleanLattice.top := by
        rw [bl_sup_top, bl_sup_top]
      _ = BooleanLattice.top := BooleanLattice.inf_idem BooleanLattice.top
  exact bl_unique_compl_2 h1 h2

/-- De Morgan's law for join: `compl (sup b c) = inf (compl b) (compl c)`. -/
theorem bl_compl_sup (b c : α) :
    BooleanLattice.compl (BooleanLattice.sup b c) =
      BooleanLattice.inf (BooleanLattice.compl b) (BooleanLattice.compl c) := by
  have h : BooleanLattice.compl
      (BooleanLattice.inf (BooleanLattice.compl b) (BooleanLattice.compl c)) =
      BooleanLattice.sup b c := by
    rw [bl_compl_inf, bl_compl_compl, bl_compl_compl]
  calc
    BooleanLattice.compl (BooleanLattice.sup b c)
      = BooleanLattice.compl (BooleanLattice.compl
          (BooleanLattice.inf (BooleanLattice.compl b) (BooleanLattice.compl c))) := by
        rw [h]
    _ = BooleanLattice.inf (BooleanLattice.compl b) (BooleanLattice.compl c) :=
      bl_compl_compl _

/-- Complement of top equals bottom: `compl top = bot`. -/
@[simp]
theorem bl_compl_top :
    BooleanLattice.compl (BooleanLattice.top : α) = BooleanLattice.bot := by
  calc
    BooleanLattice.compl (BooleanLattice.top : α)
      = BooleanLattice.compl
          (BooleanLattice.sup BooleanLattice.bot (BooleanLattice.compl BooleanLattice.bot)) := by
        rw [BooleanLattice.sup_compl_eq_top]
    _ = BooleanLattice.inf
          (BooleanLattice.compl BooleanLattice.bot)
          (BooleanLattice.compl (BooleanLattice.compl BooleanLattice.bot)) :=
      bl_compl_sup BooleanLattice.bot (BooleanLattice.compl BooleanLattice.bot)
    _ = BooleanLattice.inf (BooleanLattice.compl BooleanLattice.bot) BooleanLattice.bot := by
      rw [bl_compl_compl]
    _ = BooleanLattice.bot := bl_inf_bot (BooleanLattice.compl BooleanLattice.bot)

/-- Complement of bottom equals top: `compl bot = top`. -/
@[simp]
theorem bl_compl_bot :
    BooleanLattice.compl (BooleanLattice.bot : α) = BooleanLattice.top := by
  calc
    BooleanLattice.compl (BooleanLattice.bot : α)
      = BooleanLattice.compl (BooleanLattice.compl (BooleanLattice.top : α)) := by
        rw [bl_compl_top]
    _ = BooleanLattice.top := bl_compl_compl BooleanLattice.top

/-- Three-variable Boolean absorption identity from Section 8.2.2:
`inf (inf b c) b = inf c b`. -/
theorem bl_inf_inf_left (b c : α) :
    BooleanLattice.inf (BooleanLattice.inf b c) b = BooleanLattice.inf c b := by
  calc
    BooleanLattice.inf (BooleanLattice.inf b c) b
      = BooleanLattice.inf (BooleanLattice.inf c b) b := by
        rw [BooleanLattice.inf_comm b c]
    _ = BooleanLattice.inf c (BooleanLattice.inf b b) :=
      BooleanLattice.inf_assoc c b b
    _ = BooleanLattice.inf c b := by
      rw [BooleanLattice.inf_idem]

end DerivedTheorems

/-- Canonical `BooleanLattice` structure on any Mathlib `BooleanAlgebra B`. Exposed as an
`@[instance_reducible] def` rather than a global instance to avoid typeclass diamonds. -/
@[instance_reducible]
def BooleanAlgebra.toBooleanLattice {B : Type*} [_root_.BooleanAlgebra B] :
    BooleanLattice B where
  inf := (· ⊓ ·)
  sup := (· ⊔ ·)
  compl := compl
  bot := ⊥
  top := ⊤
  inf_idem := inf_idem
  sup_idem := sup_idem
  inf_comm := inf_comm
  sup_comm := sup_comm
  inf_assoc := inf_assoc
  sup_assoc := sup_assoc
  inf_sup_self := fun _ _ ↦ _root_.inf_sup_self
  sup_inf_self := fun _ _ ↦ _root_.sup_inf_self
  inf_sup_left := inf_sup_left
  sup_inf_left := sup_inf_left
  inf_top_eq := inf_top_eq
  sup_bot_eq := sup_bot_eq
  inf_compl_eq_bot := fun _ ↦ _root_.inf_compl_eq_bot
  sup_compl_eq_top := fun _ ↦ _root_.sup_compl_eq_top

/-- Evaluation of `BooleanLattice.inf` on `BooleanAlgebra.toBooleanLattice`. -/
@[simp]
theorem BooleanAlgebra.toBooleanLattice_inf {B : Type*} [_root_.BooleanAlgebra B] (b c : B) :
    @BooleanLattice.inf B BooleanAlgebra.toBooleanLattice b c = b ⊓ c := rfl

/-- Evaluation of `BooleanLattice.sup` on `BooleanAlgebra.toBooleanLattice`. -/
@[simp]
theorem BooleanAlgebra.toBooleanLattice_sup {B : Type*} [_root_.BooleanAlgebra B] (b c : B) :
    @BooleanLattice.sup B BooleanAlgebra.toBooleanLattice b c = b ⊔ c := rfl

/-- Evaluation of `BooleanLattice.compl` on `BooleanAlgebra.toBooleanLattice`. -/
@[simp]
theorem BooleanAlgebra.toBooleanLattice_compl {B : Type*} [_root_.BooleanAlgebra B] (b : B) :
    @BooleanLattice.compl B BooleanAlgebra.toBooleanLattice b = bᶜ := rfl

/-- Evaluation of `BooleanLattice.bot` on `BooleanAlgebra.toBooleanLattice`. -/
@[simp]
theorem BooleanAlgebra.toBooleanLattice_bot {B : Type*} [_root_.BooleanAlgebra B] :
    @BooleanLattice.bot B BooleanAlgebra.toBooleanLattice = (⊥ : B) := rfl

/-- Evaluation of `BooleanLattice.top` on `BooleanAlgebra.toBooleanLattice`. -/
@[simp]
theorem BooleanAlgebra.toBooleanLattice_top {B : Type*} [_root_.BooleanAlgebra B] :
    @BooleanLattice.top B BooleanAlgebra.toBooleanLattice = (⊤ : B) := rfl

/-- Canonical `BooleanLattice` instance on the power-set Boolean algebra `Set α`. -/
instance Set.instBooleanLattice {α : Type*} : BooleanLattice (Set α) :=
  BooleanAlgebra.toBooleanLattice

end BooleanLatticeTheory

/-! ### Section 8.2.2: Deriving LC from BL, Strictness `LC < BL`, Leibniz *est Ens*, and
Figure 9 -/

section DerivingLCFromBL

section BLToLC

variable {α : Type*} [BooleanLattice α]

/-- Derivation of `(LC1)` (commutativity) in `BooleanLattice`. -/
theorem bl_derives_lc1 (b c : α) :
    BooleanLattice.inf b c = BooleanLattice.inf c b :=
  BooleanLattice.inf_comm b c

/-- Derivation of `(LC2)` (associativity) in `BooleanLattice`. -/
theorem bl_derives_lc2 (b c d : α) :
    BooleanLattice.inf b (BooleanLattice.inf c d) =
      BooleanLattice.inf (BooleanLattice.inf b c) d :=
  (BooleanLattice.inf_assoc b c d).symm

/-- Derivation of `(LC3)` (predicative inhabitation) in `BooleanLattice` from `bl_inf_bot`. -/
theorem bl_derives_lc3 {b c : α}
    (h : BooleanLattice.inf b c ≠ BooleanLattice.bot) : c ≠ BooleanLattice.bot := by
  intro hc
  apply h
  rw [hc, bl_inf_bot]

private lemma bl_inf_eq_left_imp_compl {b c : α}
    (h : BooleanLattice.inf b c = b) :
    BooleanLattice.inf (BooleanLattice.compl c) (BooleanLattice.compl b) =
      BooleanLattice.compl c := by
  have h1 : BooleanLattice.compl (BooleanLattice.inf b c) = BooleanLattice.compl b :=
    (bl_eq_iff_compl_eq _ _).mp h
  rw [bl_compl_inf, BooleanLattice.sup_comm] at h1
  exact (bl_inf_eq_left_iff_sup_eq_right _ _).mpr h1

/-- Derivation of `(LC4)` (subsumption contraposition) in `BooleanLattice`. -/
theorem bl_derives_lc4 (b c : α) :
    BooleanLattice.inf b c = b ↔
      BooleanLattice.inf (BooleanLattice.compl c) (BooleanLattice.compl b) =
        BooleanLattice.compl c := by
  constructor
  · exact bl_inf_eq_left_imp_compl
  · intro h
    have h' := bl_inf_eq_left_imp_compl h
    rwa [bl_compl_compl, bl_compl_compl] at h'

private lemma bl_inf_compl_eq_left_imp {b c : α}
    (h : BooleanLattice.inf b (BooleanLattice.compl c) = b) :
    BooleanLattice.inf c (BooleanLattice.compl b) = c := by
  have h1 := bl_inf_eq_left_imp_compl h
  rwa [bl_compl_compl] at h1

/-- Derivation of `(LC5)` (disjointness conversion) in `BooleanLattice`. -/
theorem bl_derives_lc5 (b c : α) :
    BooleanLattice.inf b (BooleanLattice.compl c) = b ↔
      BooleanLattice.inf c (BooleanLattice.compl b) = c :=
  ⟨bl_inf_compl_eq_left_imp, bl_inf_compl_eq_left_imp⟩

end BLToLC

/-- Canonical `TermLogic.LeibnizCayleyAlgebra` structure induced by a `BooleanLattice α`,
interpreting multiplication as `BooleanLattice.inf`, complementation as `BooleanLattice.compl`,
and the empty term as `BooleanLattice.bot`. Exposed as an `@[instance_reducible] def` rather than
a global instance to avoid typeclass diamonds. -/
@[instance_reducible]
def BooleanLattice.toLeibnizCayleyAlgebra {α : Type*} [BooleanLattice α] :
    TermLogic.LeibnizCayleyAlgebra α where
  mul := BooleanLattice.inf
  compl := BooleanLattice.compl
  empty := BooleanLattice.bot
  mul_comm := bl_derives_lc1
  mul_assoc := bl_derives_lc2
  mul_ne_empty_right := bl_derives_lc3
  mul_eq_self_iff_compl := bl_derives_lc4
  mul_compl_eq_self_iff := bl_derives_lc5

/-- Evaluation of `LeibnizCayleyAlgebra.mul` on `BooleanLattice.toLeibnizCayleyAlgebra`. -/
@[simp]
theorem BooleanLattice.toLeibnizCayleyAlgebra_mul {α : Type*} [BooleanLattice α] (b c : α) :
    @LeibnizCayleyAlgebra.mul α BooleanLattice.toLeibnizCayleyAlgebra b c =
      BooleanLattice.inf b c := rfl

/-- Evaluation of `LeibnizCayleyAlgebra.compl` on `BooleanLattice.toLeibnizCayleyAlgebra`. -/
@[simp]
theorem BooleanLattice.toLeibnizCayleyAlgebra_compl {α : Type*} [BooleanLattice α] (b : α) :
    @LeibnizCayleyAlgebra.compl α BooleanLattice.toLeibnizCayleyAlgebra b =
      BooleanLattice.compl b := rfl

/-- Evaluation of `LeibnizCayleyAlgebra.empty` on `BooleanLattice.toLeibnizCayleyAlgebra`. -/
@[simp]
theorem BooleanLattice.toLeibnizCayleyAlgebra_empty {α : Type*} [BooleanLattice α] :
    @LeibnizCayleyAlgebra.empty α BooleanLattice.toLeibnizCayleyAlgebra =
      BooleanLattice.bot := rfl

/-- On any Mathlib `BooleanAlgebra B`, `BooleanLattice.toLeibnizCayleyAlgebra` composed with
`BooleanAlgebra.toBooleanLattice` coincides definitionally on operations with
`TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra`. -/
theorem booleanAlgebra_toBooleanLattice_toLeibnizCayleyAlgebra_eq {B : Type*}
    [_root_.BooleanAlgebra B] :
    @BooleanLattice.toLeibnizCayleyAlgebra B BooleanAlgebra.toBooleanLattice =
      TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra := by
  ext <;> rfl

/-! #### Strictness `LC < BL` -/

private def optAddMul : Option ℕ → Option ℕ → Option ℕ
  | some m, some n => some (m + n)
  | _, _ => none

private def optAddCompl : Option ℕ → Option ℕ
  | none => some 0
  | some 0 => none
  | some (_ + 1) => some 1

private lemma optAddMul_eq_self_iff (b c : Option ℕ) :
    optAddMul b c = b ↔ b = none ∨ c = some 0 := by
  rcases b with _ | b <;> rcases c with _ | c <;> simp [optAddMul]

private lemma optAddCompl_eq_none_iff (b : Option ℕ) :
    optAddCompl b = none ↔ b = some 0 := by
  rcases b with _ | (_ | b) <;> simp [optAddCompl]

private lemma optAddCompl_eq_some_zero_iff (b : Option ℕ) :
    optAddCompl b = some 0 ↔ b = none := by
  rcases b with _ | (_ | b) <;> simp [optAddCompl]

@[instance_reducible]
private def optAddLeibnizCayleyAlgebra : LeibnizCayleyAlgebra (Option ℕ) where
  mul := optAddMul
  compl := optAddCompl
  empty := none
  mul_comm b c := by
    rcases b with _ | b <;> rcases c with _ | c <;> simp [optAddMul, Nat.add_comm]
  mul_assoc b c d := by
    rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d <;>
      simp [optAddMul, Nat.add_assoc]
  mul_ne_empty_right {b c} h hc := by
    subst hc
    cases b <;> exact h rfl
  mul_eq_self_iff_compl b c := by
    rw [optAddMul_eq_self_iff, optAddMul_eq_self_iff, optAddCompl_eq_none_iff,
      optAddCompl_eq_some_zero_iff, or_comm]
  mul_compl_eq_self_iff b c := by
    rw [optAddMul_eq_self_iff, optAddMul_eq_self_iff, optAddCompl_eq_some_zero_iff,
      optAddCompl_eq_some_zero_iff, or_comm]

/-- Non-derivability in `LeibnizCayleyAlgebra` of the three-variable Boolean law
`(bc)b = cb`, witnessed in `optAddLeibnizCayleyAlgebra` on `Option ℕ` at `b = some 1, c = some 0`,
where `mul (mul (some 1) (some 0)) (some 1) = some 2 ≠ some 1 = mul (some 0) (some 1)`. -/
theorem lc_not_provable_mul_mul_left_eq :
    ¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b c : α),
      LeibnizCayleyAlgebra.mul (LeibnizCayleyAlgebra.mul b c) b =
        LeibnizCayleyAlgebra.mul c b := by
  intro h
  have hne : @LeibnizCayleyAlgebra.mul (Option ℕ) optAddLeibnizCayleyAlgebra
      (@LeibnizCayleyAlgebra.mul (Option ℕ) optAddLeibnizCayleyAlgebra (some 1) (some 0))
      (some 1) ≠
      @LeibnizCayleyAlgebra.mul (Option ℕ) optAddLeibnizCayleyAlgebra (some 0) (some 1) := by
    decide
  exact hne (@h (Option ℕ) optAddLeibnizCayleyAlgebra (some 1) (some 0))

/-- Strictness `LC < BL`: every `BooleanLattice` induces a `LeibnizCayleyAlgebra` via
`BooleanLattice.toLeibnizCayleyAlgebra` in which involution, idempotence, non-contradiction, and
`(bc)b = cb` all hold, whereas all four laws fail in general `LeibnizCayleyAlgebra`s. -/
theorem lc_strictly_weaker_than_bl :
    (∀ (α : Type) [BooleanLattice α] (b c : α),
      BooleanLattice.compl (BooleanLattice.compl b) = b ∧
      BooleanLattice.inf b b = b ∧
      BooleanLattice.inf b (BooleanLattice.compl b) = BooleanLattice.bot ∧
      BooleanLattice.inf (BooleanLattice.inf b c) b = BooleanLattice.inf c b) ∧
    (¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
      LeibnizCayleyAlgebra.compl (LeibnizCayleyAlgebra.compl b) = b) ∧
    (¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
      LeibnizCayleyAlgebra.mul b b = b) ∧
    (¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
      LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl b) =
        LeibnizCayleyAlgebra.empty) ∧
    (¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b c : α),
      LeibnizCayleyAlgebra.mul (LeibnizCayleyAlgebra.mul b c) b =
        LeibnizCayleyAlgebra.mul c b) :=
  ⟨fun _ _ b c ↦ ⟨bl_compl_compl b, BooleanLattice.inf_idem b,
      BooleanLattice.inf_compl_eq_bot b, bl_inf_inf_left b c⟩,
    TermLogic.not_forall_compl_compl_eq,
    TermLogic.not_forall_mul_self_eq,
    TermLogic.not_forall_mul_compl_eq_empty,
    lc_not_provable_mul_mul_left_eq⟩

/-! #### Leibniz's Pure *est Ens* Calculus and Equivalence with LC -/

/-- Leibniz's pure *est Ens* term-logic algebra `(α, mul, compl, ens)` without postulating an
empty element `empty` or non-equality `≠`. Particular assertions are expressed via the monadic
predicate `ens b` (`b ∈ ensSet`, "`b` is an entity", `I⟨b⟩`), and universal assertions via `mul`
and `compl`. -/
@[ext]
class LeibnizEnsAlgebra (α : Type*) where
  /-- Term multiplication (conjunction / juxtaposition) on `α`. -/
  mul : α → α → α
  /-- Term complementation (negation) on `α`. -/
  compl : α → α
  /-- Set of entities satisfying Leibniz's monadic inhabitation predicate *est Ens* (`I⟨b⟩`). -/
  ensSet : Set α
  /-- Commutativity of term multiplication: `mul b c = mul c b`. -/
  mul_comm : ∀ b c : α, mul b c = mul c b
  /-- Associativity of term multiplication: `mul b (mul c d) = mul (mul b c) d`. -/
  mul_assoc : ∀ b c d : α, mul b (mul c d) = mul (mul b c) d
  /-- Right factor *est Ens* inheritance: if `mul b c ∈ ensSet`, then `c ∈ ensSet`. -/
  mul_ens_right : ∀ {b c : α}, mul b c ∈ ensSet → c ∈ ensSet
  /-- Contraposition for universal affirmative propositions:
  `mul b c = b ↔ mul (compl c) (compl b) = compl c`. -/
  mul_eq_self_iff_compl : ∀ b c : α, mul b c = b ↔ mul (compl c) (compl b) = compl c
  /-- Conversion for universal negative propositions:
  `mul b (compl c) = b ↔ mul c (compl b) = c`. -/
  mul_compl_eq_self_iff : ∀ b c : α, mul b (compl c) = b ↔ mul c (compl b) = c

/-- Leibniz's monadic inhabitation predicate *est Ens* (`I⟨b⟩`), defined as `b ∈ ensSet`. -/
abbrev LeibnizEnsAlgebra.ens {α : Type*} [LeibnizEnsAlgebra α] (b : α) : Prop :=
  b ∈ LeibnizEnsAlgebra.ensSet

section EnsCategoricalForms

variable {α : Type*} [LeibnizEnsAlgebra α]

/-- Universal affirmative categorical proposition `A(b, c)` in a `LeibnizEnsAlgebra`:
`mul b c = b`. -/
def ensA (b c : α) : Prop :=
  LeibnizEnsAlgebra.mul b c = b

/-- Universal negative categorical proposition `E(b, c)` in a `LeibnizEnsAlgebra`:
`mul b (compl c) = b`. -/
def ensE (b c : α) : Prop :=
  LeibnizEnsAlgebra.mul b (LeibnizEnsAlgebra.compl c) = b

/-- Particular affirmative categorical proposition `I(b, c)` in a `LeibnizEnsAlgebra`:
`ens (mul b c)`. -/
def ensI (b c : α) : Prop :=
  LeibnizEnsAlgebra.ens (LeibnizEnsAlgebra.mul b c)

/-- Particular negative categorical proposition `O(b, c)` in a `LeibnizEnsAlgebra`:
`ens (mul b (compl c))`. -/
def ensO (b c : α) : Prop :=
  LeibnizEnsAlgebra.ens (LeibnizEnsAlgebra.mul b (LeibnizEnsAlgebra.compl c))

/-- Existential import assertion `*(b)` in a `LeibnizEnsAlgebra`: `ens b`. -/
def ensStar (b : α) : Prop :=
  LeibnizEnsAlgebra.ens b

/-- Definitional expansion of `ensA`. -/
lemma ensA_def (b c : α) :
    ensA b c = (LeibnizEnsAlgebra.mul b c = b) := rfl

/-- Definitional expansion of `ensE`. -/
lemma ensE_def (b c : α) :
    ensE b c = (LeibnizEnsAlgebra.mul b (LeibnizEnsAlgebra.compl c) = b) := rfl

/-- Definitional expansion of `ensI`. -/
lemma ensI_def (b c : α) :
    ensI b c = LeibnizEnsAlgebra.ens (LeibnizEnsAlgebra.mul b c) := rfl

/-- Definitional expansion of `ensO`. -/
lemma ensO_def (b c : α) :
    ensO b c = LeibnizEnsAlgebra.ens (LeibnizEnsAlgebra.mul b (LeibnizEnsAlgebra.compl c)) := rfl

/-- Definitional expansion of `ensStar`. -/
lemma ensStar_def (b : α) :
    ensStar b = LeibnizEnsAlgebra.ens b := rfl

/-- Equational characterization of `ensA`. -/
@[simp, grind =]
theorem ensA_iff (b c : α) :
    ensA b c ↔ LeibnizEnsAlgebra.mul b c = b := Iff.rfl

/-- Equational characterization of `ensE`. -/
@[simp, grind =]
theorem ensE_iff (b c : α) :
    ensE b c ↔ LeibnizEnsAlgebra.mul b (LeibnizEnsAlgebra.compl c) = b := Iff.rfl

/-- Predicative characterization of `ensI`. -/
@[simp, grind =]
theorem ensI_iff (b c : α) :
    ensI b c ↔ LeibnizEnsAlgebra.ens (LeibnizEnsAlgebra.mul b c) := Iff.rfl

/-- Predicative characterization of `ensO`. -/
@[simp, grind =]
theorem ensO_iff (b c : α) :
    ensO b c ↔ LeibnizEnsAlgebra.ens (LeibnizEnsAlgebra.mul b (LeibnizEnsAlgebra.compl c)) :=
  Iff.rfl

/-- Predicative characterization of `ensStar`. -/
@[simp, grind =]
theorem ensStar_iff (b : α) :
    ensStar b ↔ LeibnizEnsAlgebra.ens b := Iff.rfl

end EnsCategoricalForms

/-- Interpretability from Leibniz's *est Ens* system to `LeibnizCayleyRelAlgebra`: given any
reference element `e : α`, a `LeibnizEnsAlgebra α` induces a `LeibnizCayleyRelAlgebra α` with
`empty := e` and `relSet := {p | LeibnizEnsAlgebra.ens p.1}`. Exposed as an `@[instance_reducible]
def` rather than a global instance to avoid typeclass diamonds. -/
@[instance_reducible]
def leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra {α : Type*} [LeibnizEnsAlgebra α] (e : α) :
    TermLogic.LeibnizCayleyRelAlgebra α where
  mul := LeibnizEnsAlgebra.mul
  compl := LeibnizEnsAlgebra.compl
  empty := e
  relSet := {p | LeibnizEnsAlgebra.ens p.1}
  mul_comm := LeibnizEnsAlgebra.mul_comm
  mul_assoc := LeibnizEnsAlgebra.mul_assoc
  mul_rel_right := LeibnizEnsAlgebra.mul_ens_right
  mul_eq_self_iff_compl := LeibnizEnsAlgebra.mul_eq_self_iff_compl
  mul_compl_eq_self_iff := LeibnizEnsAlgebra.mul_compl_eq_self_iff

/-- Interpretability from `LeibnizCayleyAlgebra` to Leibniz's *est Ens* system: every
`LeibnizCayleyAlgebra α` induces a `LeibnizEnsAlgebra α` by setting `ensSet := {b | b ≠ empty}`.
Exposed as an `@[instance_reducible] def` rather than a global instance to avoid typeclass
diamonds. -/
@[instance_reducible]
def leibnizCayleyAlgebra_toLeibnizEnsAlgebra {α : Type*} [LeibnizCayleyAlgebra α] :
    LeibnizEnsAlgebra α where
  mul := LeibnizCayleyAlgebra.mul
  compl := LeibnizCayleyAlgebra.compl
  ensSet := {b | b ≠ LeibnizCayleyAlgebra.empty}
  mul_comm := LeibnizCayleyAlgebra.mul_comm
  mul_assoc := LeibnizCayleyAlgebra.mul_assoc
  mul_ens_right := LeibnizCayleyAlgebra.mul_ne_empty_right
  mul_eq_self_iff_compl := LeibnizCayleyAlgebra.mul_eq_self_iff_compl
  mul_compl_eq_self_iff := LeibnizCayleyAlgebra.mul_compl_eq_self_iff

/-- Every `LeibnizCayleyRelAlgebra α` induces a `LeibnizEnsAlgebra α` by setting
`ensSet := {b | rel b empty}`. Exposed as an `@[instance_reducible] def` rather than a global
instance to avoid typeclass diamonds. -/
@[instance_reducible]
def leibnizCayleyRelAlgebra_toLeibnizEnsAlgebra {α : Type*} [LeibnizCayleyRelAlgebra α] :
    LeibnizEnsAlgebra α where
  mul := LeibnizCayleyRelAlgebra.mul
  compl := LeibnizCayleyRelAlgebra.compl
  ensSet := {b | LeibnizCayleyRelAlgebra.rel b LeibnizCayleyRelAlgebra.empty}
  mul_comm := LeibnizCayleyRelAlgebra.mul_comm
  mul_assoc := LeibnizCayleyRelAlgebra.mul_assoc
  mul_ens_right := LeibnizCayleyRelAlgebra.mul_rel_right
  mul_eq_self_iff_compl := LeibnizCayleyRelAlgebra.mul_eq_self_iff_compl
  mul_compl_eq_self_iff := LeibnizCayleyRelAlgebra.mul_compl_eq_self_iff

/-- Canonical `LeibnizEnsAlgebra` structure on any Mathlib `BooleanAlgebra B` with
`ens b := (b ≠ ⊥)`. Exposed as an `@[instance_reducible] def` rather than a global instance to
avoid typeclass diamonds. -/
@[instance_reducible]
def BooleanAlgebra.toLeibnizEnsAlgebra {B : Type*} [_root_.BooleanAlgebra B] :
    LeibnizEnsAlgebra B :=
  @leibnizCayleyAlgebra_toLeibnizEnsAlgebra B TermLogic.BooleanAlgebra.toLeibnizCayleyAlgebra

/-- Canonical `LeibnizEnsAlgebra` instance on the power-set Boolean algebra `Set α`, with
`ens s := (s ≠ ∅)`. -/
instance Set.instLeibnizEnsAlgebra {α : Type*} : LeibnizEnsAlgebra (Set α) :=
  BooleanAlgebra.toLeibnizEnsAlgebra

/-- In `Set α`, `LeibnizEnsAlgebra.ens s` holds if and only if `s ≠ ∅`. -/
@[simp]
theorem Set.leibnizEns_ens {α : Type*} (s : Set α) :
    LeibnizEnsAlgebra.ens s ↔ s ≠ ∅ := Iff.rfl

/-- Fundamental correspondence between Leibniz's *est Ens* predicate and Cayley's non-emptiness
relation (`main.tex` line 3782): under `leibnizCayleyAlgebra_toLeibnizEnsAlgebra`,
`ens b ↔ b ≠ empty`. -/
theorem leibnizCayleyAlgebra_toLeibnizEnsAlgebra_ens {α : Type*} [LeibnizCayleyAlgebra α]
    (b : α) :
    @LeibnizEnsAlgebra.ens α leibnizCayleyAlgebra_toLeibnizEnsAlgebra b ↔
      b ≠ LeibnizCayleyAlgebra.empty :=
  Iff.rfl

/-- Mutual interpretability equivalence between `LeibnizCayleyAlgebra` and `LeibnizEnsAlgebra`
(together with `LeibnizCayleyRelAlgebra`):
1. Any `LeibnizCayleyAlgebra` maps to `LeibnizEnsAlgebra` preserving `A`, `E`, `I`, `O`, `*` and
   satisfying `ens b ↔ b ≠ empty`.
2. Any `LeibnizEnsAlgebra` with a witness `e : α` maps to `LeibnizCayleyRelAlgebra` preserving
   `A`, `E`, `I`, `O`, `*`, and its round-trip to `LeibnizEnsAlgebra` recovers the original
   `LeibnizEnsAlgebra` definitionally. -/
theorem leibnizEns_lc_equivalence :
    (∀ (α : Type) [LeibnizCayleyAlgebra α] (b c : α),
      (@LeibnizEnsAlgebra.ens α leibnizCayleyAlgebra_toLeibnizEnsAlgebra b ↔
        b ≠ LeibnizCayleyAlgebra.empty) ∧
      (@ensA α leibnizCayleyAlgebra_toLeibnizEnsAlgebra b c ↔ lcA b c) ∧
      (@ensE α leibnizCayleyAlgebra_toLeibnizEnsAlgebra b c ↔ lcE b c) ∧
      (@ensI α leibnizCayleyAlgebra_toLeibnizEnsAlgebra b c ↔ lcI b c) ∧
      (@ensO α leibnizCayleyAlgebra_toLeibnizEnsAlgebra b c ↔ lcO b c) ∧
      (@ensStar α leibnizCayleyAlgebra_toLeibnizEnsAlgebra b ↔ lcStar b)) ∧
    (∀ (α : Type) [LeibnizEnsAlgebra α] (e b c : α),
      (@lcRelA α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra e) b c ↔ ensA b c) ∧
      (@lcRelE α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra e) b c ↔ ensE b c) ∧
      (@lcRelI α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra e) b c ↔ ensI b c) ∧
      (@lcRelO α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra e) b c ↔ ensO b c) ∧
      (@lcRelStar α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra e) b ↔ ensStar b)) ∧
    (∀ (α : Type) (E : LeibnizEnsAlgebra α) (e : α),
      @leibnizCayleyRelAlgebra_toLeibnizEnsAlgebra α
        (@leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra α E e) = E) :=
  ⟨fun _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩,
    fun _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩,
    fun _ _ _ ↦ rfl⟩

/-! #### All 24 Classic Categorical Syllogisms in `LeibnizEnsAlgebra` -/

section EnsSyllogisms

variable {α : Type*} [LeibnizEnsAlgebra α]

/-- **Barbara-1** in `LeibnizEnsAlgebra`: `ensA s m → ensA m p → ensA s p`. -/
theorem ens_barbara1 {s m p : α} (hsm : ensA s m) (hmp : ensA m p) : ensA s p :=
  @lcRel_barbara1 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hmp

/-- **Barbari-1** in `LeibnizEnsAlgebra`:
`ensA s m → ensA m p → ensStar s → ensA s p ∧ ensI s p`. -/
theorem ens_barbari1 {s m p : α} (hsm : ensA s m) (hmp : ensA m p) (hs : ensStar s) :
    ensA s p ∧ ensI s p :=
  @lcRel_barbari1 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hmp hs

/-- **Celarent-1** in `LeibnizEnsAlgebra`: `ensA s m → ensE m p → ensE s p`. -/
theorem ens_celarent1 {s m p : α} (hsm : ensA s m) (hmp : ensE m p) : ensE s p :=
  @lcRel_celarent1 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hmp

/-- **Celaront-1** in `LeibnizEnsAlgebra`:
`ensA s m → ensE m p → ensStar s → ensE s p ∧ ensO s p`. -/
theorem ens_celaront1 {s m p : α} (hsm : ensA s m) (hmp : ensE m p) (hs : ensStar s) :
    ensE s p ∧ ensO s p :=
  @lcRel_celaront1 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hmp hs

/-- **Camestres-2** in `LeibnizEnsAlgebra`: `ensE s m → ensA p m → ensE s p`. -/
theorem ens_camestres2 {s m p : α} (hsm : ensE s m) (hpm : ensA p m) : ensE s p :=
  @lcRel_camestres2 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hpm

/-- **Camestros-2** in `LeibnizEnsAlgebra`:
`ensE s m → ensA p m → ensStar s → ensE s p ∧ ensO s p`. -/
theorem ens_camestros2 {s m p : α} (hsm : ensE s m) (hpm : ensA p m) (hs : ensStar s) :
    ensE s p ∧ ensO s p :=
  @lcRel_camestros2 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hpm hs

/-- **Bamalip-4** in `LeibnizEnsAlgebra`:
`ensA m s → ensA p m → ensStar p → ensI s p`. -/
theorem ens_bamalip4 {s m p : α} (hms : ensA m s) (hpm : ensA p m) (hp : ensStar p) :
    ensI s p :=
  @lcRel_bamalip4 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hpm hp

/-- **Darapti-3** in `LeibnizEnsAlgebra`:
`ensA m s → ensA m p → ensStar m → ensI s p`. -/
theorem ens_darapti3 {s m p : α} (hms : ensA m s) (hmp : ensA m p) (hm : ensStar m) :
    ensI s p :=
  @lcRel_darapti3 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hmp hm

/-- **Felapton-3** in `LeibnizEnsAlgebra`:
`ensA m s → ensE m p → ensStar m → ensO s p`. -/
theorem ens_felapton3 {s m p : α} (hms : ensA m s) (hmp : ensE m p) (hm : ensStar m) :
    ensO s p :=
  @lcRel_felapton3 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hmp hm

/-- **Disamis-3** in `LeibnizEnsAlgebra`: `ensA m s → ensI m p → ensI s p`. -/
theorem ens_disamis3 {s m p : α} (hms : ensA m s) (hmp : ensI m p) : ensI s p :=
  @lcRel_disamis3 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hmp

/-- **Bokardo-3** in `LeibnizEnsAlgebra`: `ensA m s → ensO m p → ensO s p`. -/
theorem ens_bokardo3 {s m p : α} (hms : ensA m s) (hmp : ensO m p) : ensO s p :=
  @lcRel_bokardo3 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hmp

/-- **Darii-1** in `LeibnizEnsAlgebra`: `ensI s m → ensA m p → ensI s p`. -/
theorem ens_darii1 {s m p : α} (hsm : ensI s m) (hmp : ensA m p) : ensI s p :=
  @lcRel_darii1 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hmp

/-- **Ferio-1** in `LeibnizEnsAlgebra`: `ensI s m → ensE m p → ensO s p`. -/
theorem ens_ferio1 {s m p : α} (hsm : ensI s m) (hmp : ensE m p) : ensO s p :=
  @lcRel_ferio1 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hmp

/-- **Baroko-2** in `LeibnizEnsAlgebra`: `ensO s m → ensA p m → ensO s p`. -/
theorem ens_baroko2 {s m p : α} (hsm : ensO s m) (hpm : ensA p m) : ensO s p :=
  @lcRel_baroko2 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hpm

/-- **Dimatis-4** in `LeibnizEnsAlgebra`: `ensA m s → ensI p m → ensI s p`. -/
theorem ens_dimatis4 {s m p : α} (hms : ensA m s) (hpm : ensI p m) : ensI s p :=
  @lcRel_dimatis4 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hpm

/-- **Datisi-3** in `LeibnizEnsAlgebra`: `ensI m s → ensA m p → ensI s p`. -/
theorem ens_datisi3 {s m p : α} (hms : ensI m s) (hmp : ensA m p) : ensI s p :=
  @lcRel_datisi3 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hmp

/-- **Ferison-3** in `LeibnizEnsAlgebra`: `ensI m s → ensE m p → ensO s p`. -/
theorem ens_ferison3 {s m p : α} (hms : ensI m s) (hmp : ensE m p) : ensO s p :=
  @lcRel_ferison3 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hmp

/-- **Festino-2** in `LeibnizEnsAlgebra`: `ensI s m → ensE p m → ensO s p`. -/
theorem ens_festino2 {s m p : α} (hsm : ensI s m) (hpm : ensE p m) : ensO s p :=
  @lcRel_festino2 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hpm

/-- **Fresison-4** in `LeibnizEnsAlgebra`: `ensI m s → ensE p m → ensO s p`. -/
theorem ens_fresison4 {s m p : α} (hms : ensI m s) (hpm : ensE p m) : ensO s p :=
  @lcRel_fresison4 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hpm

/-- **Fesapo-4** in `LeibnizEnsAlgebra`:
`ensA m s → ensE p m → ensStar m → ensO s p`. -/
theorem ens_fesapo4 {s m p : α} (hms : ensA m s) (hpm : ensE p m) (hm : ensStar m) :
    ensO s p :=
  @lcRel_fesapo4 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hpm hm

/-- **Cesare-2** in `LeibnizEnsAlgebra`: `ensA s m → ensE p m → ensE s p`. -/
theorem ens_cesare2 {s m p : α} (hsm : ensA s m) (hpm : ensE p m) : ensE s p :=
  @lcRel_cesare2 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hpm

/-- **Cesaro-2** in `LeibnizEnsAlgebra`:
`ensA s m → ensE p m → ensStar s → ensE s p ∧ ensO s p`. -/
theorem ens_cesaro2 {s m p : α} (hsm : ensA s m) (hpm : ensE p m) (hs : ensStar s) :
    ensE s p ∧ ensO s p :=
  @lcRel_cesaro2 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hsm hpm hs

/-- **Calemes-4** in `LeibnizEnsAlgebra`: `ensE m s → ensA p m → ensE s p`. -/
theorem ens_calemes4 {s m p : α} (hms : ensE m s) (hpm : ensA p m) : ensE s p :=
  @lcRel_calemes4 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hpm

/-- **Calemos-4** in `LeibnizEnsAlgebra`:
`ensE m s → ensA p m → ensStar s → ensE s p ∧ ensO s p`. -/
theorem ens_calemos4 {s m p : α} (hms : ensE m s) (hpm : ensA p m) (hs : ensStar s) :
    ensE s p ∧ ensO s p :=
  @lcRel_calemos4 α (leibnizEnsAlgebra_toLeibnizCayleyRelAlgebra s) s m p hms hpm hs

end EnsSyllogisms

/-! #### Figure 9 Expressiveness Hierarchy `ML < LC < BL` and Joint Non-Vacuity -/

/-- Full strict expressiveness hierarchy theorem (`ML < LC < BL`, Figure 9):
1. **Interpretability chain (`BL ⊢ LC ⊢ ML`)**: every `BooleanLattice α` induces a
   `LeibnizCayleyAlgebra α` (`BooleanLattice.toLeibnizCayleyAlgebra`) and hence a
   `McCollLaddAlgebra α` (`@LeibnizCayleyAlgebra.toMcCollLaddAlgebra α
   BooleanLattice.toLeibnizCayleyAlgebra`) preserving all five categorical assertions `A`, `E`,
   `I`, `O`, `*`.
2. **Strictness `ML < LC`**: right-factor inhabitation `lcI b c → lcStar c` (and inhabitation
   monotonicity `lcStar b → lcA b c → lcStar c`) holds in every `LeibnizCayleyAlgebra`, whereas
   `mlI b c → mlStar c` fails in general `McCollLaddAlgebra`s.
3. **Strictness `LC < BL`**: involution `(b')' = b`, idempotence `bb = b`, non-contradiction
   `bb' = bot`, and `(bc)b = cb` hold in every `BooleanLattice`, whereas all four fail in general
   `LeibnizCayleyAlgebra`s. -/
theorem hierarchy_ML_lt_LC_lt_BL :
    (∀ (α : Type) [BooleanLattice α] (b c : α),
      (@mlA α (@LeibnizCayleyAlgebra.toMcCollLaddAlgebra α
        BooleanLattice.toLeibnizCayleyAlgebra) b c ↔
        @lcA α BooleanLattice.toLeibnizCayleyAlgebra b c) ∧
      (@mlE α (@LeibnizCayleyAlgebra.toMcCollLaddAlgebra α
        BooleanLattice.toLeibnizCayleyAlgebra) b c ↔
        @lcE α BooleanLattice.toLeibnizCayleyAlgebra b c) ∧
      (@mlI α (@LeibnizCayleyAlgebra.toMcCollLaddAlgebra α
        BooleanLattice.toLeibnizCayleyAlgebra) b c ↔
        @lcI α BooleanLattice.toLeibnizCayleyAlgebra b c) ∧
      (@mlO α (@LeibnizCayleyAlgebra.toMcCollLaddAlgebra α
        BooleanLattice.toLeibnizCayleyAlgebra) b c ↔
        @lcO α BooleanLattice.toLeibnizCayleyAlgebra b c) ∧
      (@mlStar α (@LeibnizCayleyAlgebra.toMcCollLaddAlgebra α
        BooleanLattice.toLeibnizCayleyAlgebra) b ↔
        @lcStar α BooleanLattice.toLeibnizCayleyAlgebra b)) ∧
    ((∀ (α : Type) [LeibnizCayleyAlgebra α] (b c : α), lcStar b → lcA b c → lcStar c) ∧
      (¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α), mlI b c → mlStar c)) ∧
    ((∀ (α : Type) [BooleanLattice α] (b c : α),
        BooleanLattice.compl (BooleanLattice.compl b) = b ∧
        BooleanLattice.inf b b = b ∧
        BooleanLattice.inf b (BooleanLattice.compl b) = BooleanLattice.bot ∧
        BooleanLattice.inf (BooleanLattice.inf b c) b = BooleanLattice.inf c b) ∧
      (¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
        LeibnizCayleyAlgebra.compl (LeibnizCayleyAlgebra.compl b) = b) ∧
      (¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
        LeibnizCayleyAlgebra.mul b b = b) ∧
      (¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b : α),
        LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl b) =
          LeibnizCayleyAlgebra.empty) ∧
      (¬ ∀ (α : Type) [LeibnizCayleyAlgebra α] (b c : α),
        LeibnizCayleyAlgebra.mul (LeibnizCayleyAlgebra.mul b c) b =
          LeibnizCayleyAlgebra.mul c b)) := by
  refine ⟨fun α _ b c ↦ ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_⟩,
    ⟨fun α _ b c hb hbc ↦ lc_inhabitation_mono hb hbc, ml_not_provable_conj_self_right⟩,
    lc_strictly_weaker_than_bl⟩
  exact @mlStar_toMcCollLadd_iff_lcStar_of_idem α
    BooleanLattice.toLeibnizCayleyAlgebra b (BooleanLattice.inf_idem b)

/-- Joint non-vacuity witness on `Set (Fin 3)` with non-degenerate terms `s = {0}`, `m = {0, 1}`,
and `p = {0, 1, 2}`:
- `s`, `m`, `p` are pairwise distinct, nonempty, and properly nested (`s ⊂ m ⊂ p`);
- `Set (Fin 3)` satisfies all `BooleanLattice`, `LeibnizCayleyAlgebra`, `McCollLaddAlgebra`, and
  `LeibnizEnsAlgebra` axioms;
- Euler diagrams, LC, ML, and Leibniz's *est Ens* system agree on `A(s, m)`, `A(m, p)`, `*(s)`,
  `A(s, p)`, `I(s, p)`, and `O(p, s)`. -/
theorem set_fin3_nonvacuous_hierarchy :
    let s : Set (Fin 3) := {0}
    let m : Set (Fin 3) := {0, 1}
    let p : Set (Fin 3) := {0, 1, 2}
    s ≠ ∅ ∧ m ≠ ∅ ∧ p ≠ ∅ ∧ s ≠ m ∧ m ≠ p ∧ s ≠ p ∧
    BooleanLattice.inf s m = s ∧ BooleanLattice.sup m p = p ∧
    BooleanLattice.compl (BooleanLattice.compl s) = s ∧
    (eulerA .subject .middle).Satisfies s m p ∧
    (eulerA .middle .predicate).Satisfies s m p ∧
    (eulerStar .subject).Satisfies s m p ∧
    (eulerA .subject .predicate).Satisfies s m p ∧
    (eulerI .subject .predicate).Satisfies s m p ∧
    (eulerO .predicate .subject).Satisfies s m p ∧
    lcA s m ∧ lcA m p ∧ lcStar s ∧ lcA s p ∧ lcI s p ∧ lcO p s ∧
    mlA s m ∧ mlA m p ∧ mlStar s ∧ mlA s p ∧ mlI s p ∧ mlO p s ∧
    ensA s m ∧ ensA m p ∧ ensStar s ∧ ensA s p ∧ ensI s p ∧ ensO p s := by
  intro s m p
  have hs0 : s ≠ ∅ := _root_.Set.singleton_ne_empty 0
  have hm0 : m ≠ ∅ := (_root_.Set.insert_nonempty 0 {1}).ne_empty
  have hp0 : p ≠ ∅ := (_root_.Set.insert_nonempty 0 {1, 2}).ne_empty
  have hsm_ne : s ≠ m := by
    intro h
    have h1 : (1 : Fin 3) ∈ s := h ▸ (by simp [m])
    simp [s] at h1
  have hmp_ne : m ≠ p := by
    intro h
    have h2 : (2 : Fin 3) ∈ m := h ▸ (by simp [p])
    simp [m] at h2
  have hsp_ne : s ≠ p := by
    intro h
    have h1 : (1 : Fin 3) ∈ s := h ▸ (by simp [p])
    simp [s] at h1
  have hinf_sm : BooleanLattice.inf s m = s := by
    ext x
    fin_cases x <;> simp [s, m]
  have hinf_mp : m ∩ p = m := by
    ext x
    fin_cases x <;> simp [m, p]
  have hinf_sp : s ∩ p = s := by
    ext x
    fin_cases x <;> simp [s, p]
  have hsup_mp : BooleanLattice.sup m p = p := by
    ext x
    fin_cases x <;> simp [m, p]
  have hcc_s : BooleanLattice.compl (BooleanLattice.compl s) = s :=
    bl_compl_compl s
  have hsm_sub : s ⊆ m := _root_.Set.inter_eq_left.mp hinf_sm
  have hmp_sub : m ⊆ p := _root_.Set.inter_eq_left.mp hinf_mp
  have hsp_sub : s ⊆ p := hsm_sub.trans hmp_sub
  have hsp_inter : (s ∩ p).Nonempty := ⟨0, by simp [s, p]⟩
  have hps_diff : (p \ s).Nonempty := ⟨1, by simp [s, p]⟩
  have hps_compl : p ∩ sᶜ ≠ ∅ := by
    rw [← _root_.Set.sdiff_eq]
    exact hps_diff.ne_empty
  refine ⟨hs0, hm0, hp0, hsm_ne, hmp_ne, hsp_ne, hinf_sm, hsup_mp, hcc_s, ?_⟩
  refine ⟨(satisfies_eulerA s m p .subject .middle).mpr (TermLogic.catA_iff_le.mpr hsm_sub),
    (satisfies_eulerA s m p .middle .predicate).mpr (TermLogic.catA_iff_le.mpr hmp_sub),
    (satisfies_eulerStar_ne_empty s m p .subject).mpr hs0,
    (satisfies_eulerA s m p .subject .predicate).mpr (TermLogic.catA_iff_le.mpr hsp_sub),
    (satisfies_eulerI s m p .subject .predicate).mpr (PaperLib.Set.catI_iff.mpr hsp_inter),
    (satisfies_eulerO s m p .predicate .subject).mpr
      (PaperLib.Set.catO_iff_diff_nonempty.mpr hps_diff), ?_⟩
  refine ⟨hinf_sm, hinf_mp, hs0, hinf_sp, hsp_inter.ne_empty, hps_compl, ?_⟩
  refine ⟨hsm_sub, hmp_sub, by simpa [set_mlStar] using ⟨0, rfl⟩, hsp_sub, hsp_inter,
    (TermLogic.Set.mcCollLadd_conj_compl_iff p s).mpr hps_diff, ?_⟩
  exact ⟨hinf_sm, hinf_mp, hs0, hinf_sp, hsp_inter.ne_empty, hps_compl⟩

end DerivingLCFromBL

end Papers.arxiv_2308_12973
