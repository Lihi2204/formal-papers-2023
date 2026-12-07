module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Davis, Sophie Huczynska, Laura
   Johnson, John Polhill, "Denniston partial difference sets exist in the odd prime case",
   arXiv:2311.00512, https://arxiv.org/abs/2311.00512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00512.MainConstruction

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Joint Non-Vacuity Witnesses and Formal Errata Disproofs (`arXiv:2311.00512v3`)

This module provides, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Joint non-vacuity witnesses**: explicit realization of all standing hypotheses of the paper
   at `p = 3, m = 2` (`F = 𝔽₉`, `E = 𝔽₈₁`, `|F × E| = 729`) and `p = 3, m = 3` (`F = 𝔽₂₇`,
   `E = 𝔽₇₂₉`, `|F × E| = 19683`), instantiating `xSet`, `traceHyperplaneSingerDiffSet`,
   `dennistonSet`, the `-√Δ` Delsarte dual `Finset.dualPDSNeg` (`r = m - 1`), and the `+√Δ`
   Delsarte dual `Finset.dualPDSPos`.
2. **Erratum 1 (`main.tex:70`)**: formal refutations (concrete `(n = 9, r = 2)` and universal for
   all `2 ≤ r`) of the literal Negative Latin Square formula `λ = -n + r + 3r^2` (repaired to
   `r^2 + 3r - n`).
3. **Erratum 2 (`main.tex:285-290`, `\label{dualPDS}`)**: formal refutations (both on
   `{1, 3} ⊆ ZMod 4` and on the `(729, 168, 27, 42)` Denniston PDS) of the literal Delsarte
   dual parameter formulas (`γ = k - λ`, `v^2 / √Δ`, and unparenthesized `√Δ / √Δ` in `λ*`).
4. **Erratum 3 (`main.tex:283, 298-301, 410-413`)**: universal and concrete refutations showing
   that the positive-eigenvalue dual `Finset.dualPDSPos` (`+√Δ`) never yields the `r = m - 1`
   Denniston parameters (which are realized instead by `Finset.dualPDSNeg`, `-√Δ`).
-/

public section

namespace Papers.arxiv_2311_00512

open Finset

/-! ### 1. Parameter Uniqueness and Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma isRegularPDS_params_unique {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {v k₁ l₁ m₁ k₂ l₂ m₂ : ℕ}
    (h₁ : D.IsRegularPDS v k₁ l₁ m₁) (h₂ : D.IsRegularPDS v k₂ l₂ m₂)
    (hk : 0 < k₁) (hkv : k₁ < v - 1) :
    k₁ = k₂ ∧ l₁ = l₂ ∧ m₁ = m₂ := by
  have hk_eq : k₁ = k₂ := h₁.1.2.1.symm.trans h₂.1.2.1
  obtain ⟨d₁, hd₁⟩ := Finset.card_pos.mp (h₁.1.2.1 ▸ hk)
  have hd₁0 : d₁ ≠ 0 := fun h0 ↦ h₁.2.1 (h0 ▸ hd₁)
  have hl_eq : l₁ = l₂ :=
    ((h₁.1.2.2 d₁ hd₁0).1 hd₁).symm.trans ((h₂.1.2.2 d₁ hd₁0).1 hd₁)
  have hcompl : ((Finset.univ : Finset G).erase 0 \ D).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
    have hle := Finset.card_le_card h0
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ,
      h₁.1.1, h₁.1.2.1] at hle
    omega
  obtain ⟨d₂, hd₂⟩ := hcompl
  rw [Finset.mem_sdiff, Finset.mem_erase] at hd₂
  have hm_eq : m₁ = m₂ :=
    ((h₁.1.2.2 d₂ hd₂.1.1).2 hd₂.2).symm.trans ((h₂.1.2.2 d₂ hd₂.1.1).2 hd₂.2)
  exact ⟨hk_eq, hl_eq, hm_eq⟩

private lemma exists_tower_witness {p m : ℕ} [hpFact : Fact p.Prime] (hm : 1 ≤ m) :
    ∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F p)
      (_ : Algebra (ZMod p) F) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : CharP E p) (_ : Algebra F E) (_ : Algebra (ZMod p) E)
      (_ : IsScalarTower (ZMod p) F E) (_ : Fintype.card F = p ^ m)
      (_ : Fintype.card E = Fintype.card F ^ 2) (α : E),
      IsPrimitiveElement α := by
  classical
  let E : Type := GaloisField p (2 * m)
  let instFintypeE : Fintype E := Fintype.ofFinite E
  let instDecE : DecidableEq E := Classical.decEq E
  have hE_card : Fintype.card E = p ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * m) (by omega)]
  have hfin_E : Module.finrank (ZMod p) E = 2 * m := GaloisField.finrank p (by omega)
  let F : Type := IntermediateField.frobeniusPow (ZMod p) E m
  let instFintypeF : Fintype F := Fintype.ofFinite F
  let instDecF : DecidableEq F := Classical.decEq F
  have hF_card : Fintype.card F = p ^ m := by
    have hdvd : m ∣ Module.finrank (ZMod p) E := by rw [hfin_E]; exact dvd_mul_left m 2
    have hnat := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod p) (L := E) hdvd
    rw [← Nat.card_eq_fintype_card, hnat, Nat.card_zmod]
  have instCharF : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have instCharE : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have hE_sq : Fintype.card E = Fintype.card F ^ 2 := by
    rw [hE_card, hF_card, ← pow_mul, mul_comm m 2]
  obtain ⟨α, hα⟩ := exists_isPrimitiveElement E
  exact ⟨F, E, inferInstance, instFintypeF, instDecF, instCharF, inferInstance,
    inferInstance, instFintypeE, instDecE, instCharE, inferInstance, inferInstance,
    inferInstance, hF_card, hE_sq, α, hα⟩

/-- **Joint non-vacuity witness (`p = 3, m = 2`)**:
simultaneously inhabits all standing assumptions of the paper with `F = 𝔽₉`, `E = 𝔽₈₁`,
`|F × E| = 729`, verifying:
- `xSet` is a Type II `(81, 20, 1, 6)`-PDS with Negative Latin Square parameters `(n = 9, r = 2)`;
- `traceHyperplaneSingerDiffSet` is a `(4, 1, 0)`-Singer difference set in `ZMod 4`;
- `dennistonSet` is a Type II `(729, 168, 27, 42)`-PDS (`r = 1`);
- the `-√Δ` Delsarte dual transported back to `F × E` is a Type II `(729, 168, 27, 42)`-PDS
  (`r = m - 1 = 1`);
- the `+√Δ` Delsarte dual `Finset.dualPDSPos` is a Type II `(729, 560, 433, 420)`-PDS. -/
theorem nonvacuity_denniston_m2 :
    ∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 3)
      (_ : Algebra (ZMod 3) F) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : CharP E 3) (_ : Algebra F E) (_ : Algebra (ZMod 3) E)
      (_ : IsScalarTower (ZMod 3) F E) (_ : Fintype.card F = 3 ^ 2)
      (hE : Fintype.card E = Fintype.card F ^ 2) (α : E),
      IsPrimitiveElement α ∧
        (xSet 3 F E hE).IsTypeIIPDS 81 20 1 6 ∧
        IsNegativeLatinSquareParams 9 2 81 20 1 6 ∧
        (traceHyperplaneSingerDiffSet 3 4 F (Algebra.norm F α)).IsDifferenceSet 4 1 0 ∧
        (dennistonSet 3 F E α).IsTypeIIPDS 729 168 27 42 ∧
        ((Finset.dualPDSNeg (dennistonSet 3 F E α) 168 27 42).map
          (prodFieldTraceAddCharEquiv 3 F E).symm.toEmbedding).IsTypeIIPDS 729 168 27 42 ∧
        (Finset.dualPDSPos (dennistonSet 3 F E α) 168 27 42).IsTypeIIPDS 729 560 433 420 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, E, _, _, _, _, _, _, _, _, _, _, _, _, hF, hE, α, hα⟩ :=
    exists_tower_witness (p := 3) (m := 2) (by omega)
  have hp3 : Odd 3 := by decide
  have hm2 : 2 ≤ 2 := le_rfl
  have hx := xSet_isNegativeLatinSquare hp3 hm2 hF hE
  have hs := isDifferenceSet_traceHyperplaneSingerDiffSet 3 (isPrimitiveElement_norm hE hα)
    (e := 4) hF (by norm_num)
  have hm_denn := mainresultsmallcase hp3 hm2 hF hE hα
  have hneg_denn := finalTheorem_dualPDSNeg_in_prod hp3 hm2 hF hE hα
  have hpos_denn := dualDennistonPos_isTypeIIPDS hp3 hm2 hF hE hα
  dsimp only at hpos_denn
  exact ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hF, hE, α, hα, hx.1, hx.2, hs, hm_denn, hneg_denn, hpos_denn⟩

/-- **Joint non-vacuity witness (`p = 3, m = 3`)**:
distinguishes `r = 1` from `r = m - 1 = 2` on `F = 𝔽₂₇`, `E = 𝔽₇₂₉`, `|F × E| = 19683`,
verifying:
- `xSet` is a Type II `(729, 224, 61, 72)`-PDS with Negative Latin Square parameters `(27, 8)`;
- `traceHyperplaneSingerDiffSet` is a `(13, 4, 1)`-Singer difference set in `ZMod 13`;
- `dennistonSet` is a Type II `(19683, 1482, 81, 114)`-PDS (`r = 1`);
- the `-√Δ` Delsarte dual transported to `F × E` is a Type II `(19683, 5850, 1593, 1800)`-PDS
  (`r = 2`);
- the `+√Δ` Delsarte dual `Finset.dualPDSPos` is a Type II `(19683, 13832, 9781, 9576)`-PDS. -/
theorem nonvacuity_denniston_m3 :
    ∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 3)
      (_ : Algebra (ZMod 3) F) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : CharP E 3) (_ : Algebra F E) (_ : Algebra (ZMod 3) E)
      (_ : IsScalarTower (ZMod 3) F E) (_ : Fintype.card F = 3 ^ 3)
      (hE : Fintype.card E = Fintype.card F ^ 2) (α : E),
      IsPrimitiveElement α ∧
        (xSet 3 F E hE).IsTypeIIPDS 729 224 61 72 ∧
        IsNegativeLatinSquareParams 27 8 729 224 61 72 ∧
        (traceHyperplaneSingerDiffSet 3 13 F (Algebra.norm F α)).IsDifferenceSet 13 4 1 ∧
        (dennistonSet 3 F E α).IsTypeIIPDS 19683 1482 81 114 ∧
        ((Finset.dualPDSNeg (dennistonSet 3 F E α) 1482 81 114).map
          (prodFieldTraceAddCharEquiv 3 F E).symm.toEmbedding).IsTypeIIPDS
            19683 5850 1593 1800 ∧
        (Finset.dualPDSPos (dennistonSet 3 F E α) 1482 81 114).IsTypeIIPDS
          19683 13832 9781 9576 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨F, E, _, _, _, _, _, _, _, _, _, _, _, _, hF, hE, α, hα⟩ :=
    exists_tower_witness (p := 3) (m := 3) (by omega)
  have hp3 : Odd 3 := by decide
  have hm3 : 2 ≤ 3 := by omega
  have hx := xSet_isNegativeLatinSquare hp3 hm3 hF hE
  have hs := isDifferenceSet_traceHyperplaneSingerDiffSet 3 (isPrimitiveElement_norm hE hα)
    (e := 13) hF (by norm_num)
  have hm_denn := mainresultsmallcase hp3 hm3 hF hE hα
  have hneg_denn := finalTheorem_dualPDSNeg_in_prod hp3 hm3 hF hE hα
  have hpos_denn := dualDennistonPos_isTypeIIPDS hp3 hm3 hF hE hα
  dsimp only at hpos_denn
  exact ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hF, hE, α, hα, hx.1, hx.2, hs, hm_denn, hneg_denn, hpos_denn⟩

end NonVacuity

/-! ### 2. Erratum 1: Literal Negative Latin Square Formula (`main.tex:70`) -/

section Erratum1

/-- **Erratum 1 concrete disproof (`main.tex:70`, `arXiv:2311.00512v3`)**:
for `n = 9, r = 2` (realized by `xSet` on `𝔽₈₁` with `v = 81, k = 20, l = 1, μ = 6`), the
literal formula `-n + r + 3 * r^2` evaluates to `5` (`≠ 1`), and no regular PDS in any finite
additive group can have parameters `(81, 20, 5, 6)`. -/
theorem erratum1_nls_formula_false_concrete :
    (-(9 : ℤ) + 2 + 3 * 2 ^ 2 = 5) ∧
      ¬ ∃ (G : Type) (_ : AddGroup G) (_ : Fintype G) (_ : DecidableEq G) (D : Finset G),
        D.IsRegularPDS (9 ^ 2) (2 * (9 + 1)) ((-(9 : ℤ) + 2 + 3 * 2 ^ 2).toNat) (2 ^ 2 + 2) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨G, _, _, _, D, hD⟩
  have hcnt := hD.counting_eq
  norm_num at hcnt

/-- **Erratum 1 general disproof (`main.tex:70`, `arXiv:2311.00512v3`)**:
for all `n : ℕ` and `2 ≤ r`, any regular PDS with parameters `(n^2, r*(n+1), l, r^2 + r)`
in a finite additive group must satisfy `(l : ℤ) = r^2 + 3*r - n`, and in particular
`(l : ℤ) ≠ -n + r + 3*r^2` (since the two formulas differ by `2 * r * (r - 1) > 0`). -/
theorem erratum1_nls_formula_false_for_all_ge_two {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {n r l : ℕ} {D : Finset G} (hr : 2 ≤ r)
    (hD : D.IsRegularPDS (n ^ 2) (r * (n + 1)) l (r ^ 2 + r)) :
    (l : ℤ) = (r : ℤ) ^ 2 + 3 * r - n ∧
      (l : ℤ) ≠ -(n : ℤ) + r + 3 * r ^ 2 := by
  have hk_le : r * (n + 1) ≤ n ^ 2 - 1 := by
    have hsub : D ⊆ (Finset.univ : Finset G).erase 0 :=
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hD.2.1 (h ▸ hx), Finset.mem_univ x⟩
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ,
      hD.1.1, hD.1.2.1] at hc
  have hk_ge : 1 ≤ r * (n + 1) := by nlinarith only [hr]
  have hv_ge : 1 ≤ n ^ 2 := by omega
  have hcnt := hD.counting_eq
  have hcntZ := congrArg (Nat.cast (R := ℤ)) hcnt
  push_cast [hk_ge, hv_ge, hk_le] at hcntZ
  have hfac :
      ((r : ℤ) * ((n : ℤ) + 1)) * ((l : ℤ) - ((r : ℤ) ^ 2 + 3 * r - n)) = 0 := by
    linear_combination -hcntZ
  have hkposZ : (r : ℤ) * ((n : ℤ) + 1) ≠ 0 := by
    have : (0 : ℤ) < (r : ℤ) * ((n : ℤ) + 1) := by nlinarith only [hr]
    exact this.ne'
  have hl_true : (l : ℤ) = (r : ℤ) ^ 2 + 3 * r - n :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hkposZ)
  refine ⟨hl_true, fun hlit ↦ ?_⟩
  have hdiff : (-(n : ℤ) + r + 3 * r ^ 2) - ((r : ℤ) ^ 2 + 3 * r - n) =
      2 * (r : ℤ) * ((r : ℤ) - 1) := by ring
  have hpos : (0 : ℤ) < 2 * (r : ℤ) * ((r : ℤ) - 1) := by
    have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr
    nlinarith only [hrZ]
  linarith [hl_true, hlit, hdiff, hpos]

end Erratum1

/-! ### 3. Erratum 2: Literal Delsarte Dual Formulas (`main.tex:281-292`, `\label{dualPDS}`) -/

section Erratum2

/-- **Erratum 2 concrete disproof on `ZMod 4` (`main.tex:285-290`, `arXiv:2311.00512v3`)**:
for `D = {1, 3} ⊆ ZMod 4` (`(4, 2, 0, 2)`-Type II PDS), `Finset.dualPDSPos D 2 0 2` is uniquely a
`(4, 2, 0, 2)`-PDS, refuting both:
1. the literal `k*` value using `γ = k - λ` (`Δ_lit = 12`,
   giving `k*_lit = (3*√12 + 2)/(2*√12) ≠ 2`), and
2. the literal `λ*` value even under repaired `γ = k - μ` (`Δ = 4`, where `v^2 / √Δ` and the
   missing parentheses `(v - 2k + β - √Δ / √Δ)^2` yield `λ*_partial_lit = 1/4 ≠ 0`). -/
theorem erratum2_dualPDS_literal_false_zmod_four :
    let D : Finset (ZMod 4) := {1, 3}
    let v : ℝ := 4
    let k : ℝ := 2
    let l : ℝ := 0
    let μ : ℝ := 2
    let β : ℝ := l - μ
    let γ_lit : ℝ := k - l
    let Δ_lit : ℝ := β ^ 2 + 4 * γ_lit
    let kStar_lit : ℝ := ((Real.sqrt Δ_lit - β) * (v - 1) - 2 * k) / (2 * Real.sqrt Δ_lit)
    let Δ_true : ℝ := β ^ 2 + 4 * (k - μ)
    let kStar_true : ℝ := ((Real.sqrt Δ_true - β) * (v - 1) - 2 * k) / (2 * Real.sqrt Δ_true)
    let lStar_partial_lit : ℝ :=
      (v - 2 * k + β - Real.sqrt Δ_true) / Real.sqrt Δ_true +
        (4 * kStar_true - v ^ 2 / Real.sqrt Δ_true +
          (v - 2 * k + β - Real.sqrt Δ_true / Real.sqrt Δ_true) ^ 2) / 4
    D.IsRegularPDS 4 2 0 2 ∧
      ∀ k' l' m' : ℕ, (Finset.dualPDSPos D 2 0 2).IsRegularPDS 4 k' l' m' →
        (k' : ℝ) ≠ kStar_lit ∧ (l' : ℝ) ≠ lStar_partial_lit := by
  dsimp only
  refine ⟨Finset.isTypeIIPDS_zmod_four.1, fun k' l' m' hreg ↦ ?_⟩
  obtain ⟨hk_eq, hl_eq, _⟩ := isRegularPDS_params_unique
    Finset.dualPDSPos_isTypeIIPDS_zmod_four.1 hreg (by norm_num) (by norm_num)
  subst hk_eq hl_eq
  have hsqrt12_pos : 0 < Real.sqrt 12 := by positivity
  have hsqrt12_sq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hk_ne : ((2 : ℕ) : ℝ) ≠
      ((Real.sqrt ((0 - 2) ^ 2 + 4 * (2 - 0)) - (0 - 2)) * (4 - 1) - 2 * 2) /
        (2 * Real.sqrt ((0 - 2) ^ 2 + 4 * (2 - 0))) := by
    have hnorm : ((0 : ℝ) - 2) ^ 2 + 4 * ((2 : ℝ) - 0) = 12 := by norm_num
    rw [hnorm]
    intro heq
    have hmul := (eq_div_iff (mul_ne_zero two_ne_zero hsqrt12_pos.ne')).mp heq
    norm_num at hmul
    have hsqrt_eq : Real.sqrt 12 = 2 := by linarith
    have hsq := congrArg (· ^ 2) hsqrt_eq
    rw [hsqrt12_sq] at hsq
    norm_num at hsq
  have hΔ4 : ((0 : ℝ) - 2) ^ 2 + 4 * ((2 : ℝ) - 2) = 4 := by norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hk_ne, ?_⟩
  rw [hΔ4, hsqrt4]
  norm_num

/-- **Erratum 2 concrete disproof on the paper's `p = 3, m = 2` Denniston PDS
(`main.tex:285-290`, `arXiv:2311.00512v3`)**:
for `D = dennistonSet 3 F E α` (`v = 729, k = 168, l = 27, μ = 42`), `Finset.dualPDSPos` is
uniquely a `(729, 560, 433, 420)`-PDS, refuting both the literal `k*` formula (`Δ_lit = 789`)
and the literal `λ*` formula (`v^2 / √Δ` and missing parentheses even with `Δ = 729`). -/
theorem erratum2_dualPDS_literal_false_denniston {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [CharP F 3] [Algebra (ZMod 3) F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E] [Algebra (ZMod 3) E] [IsScalarTower (ZMod 3) F E]
    (hF : Fintype.card F = 3 ^ 2) (hE : Fintype.card E = Fintype.card F ^ 2) {α : E}
    (hα : IsPrimitiveElement α) :
    let D := dennistonSet 3 F E α
    let v : ℝ := 729
    let k : ℝ := 168
    let l : ℝ := 27
    let μ : ℝ := 42
    let β : ℝ := l - μ
    let γ_lit : ℝ := k - l
    let Δ_lit : ℝ := β ^ 2 + 4 * γ_lit
    let kStar_lit : ℝ := ((Real.sqrt Δ_lit - β) * (v - 1) - 2 * k) / (2 * Real.sqrt Δ_lit)
    let Δ_true : ℝ := β ^ 2 + 4 * (k - μ)
    let kStar_true : ℝ := ((Real.sqrt Δ_true - β) * (v - 1) - 2 * k) / (2 * Real.sqrt Δ_true)
    let lStar_partial_lit : ℝ :=
      (v - 2 * k + β - Real.sqrt Δ_true) / Real.sqrt Δ_true +
        (4 * kStar_true - v ^ 2 / Real.sqrt Δ_true +
          (v - 2 * k + β - Real.sqrt Δ_true / Real.sqrt Δ_true) ^ 2) / 4
    D.IsRegularPDS 729 168 27 42 ∧
      ∀ k' l' m' : ℕ, (Finset.dualPDSPos D 168 27 42).IsRegularPDS 729 k' l' m' →
        (k' : ℝ) ≠ kStar_lit ∧ (l' : ℝ) ≠ lStar_partial_lit := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp3 : Odd 3 := by decide
  have hm2 : 2 ≤ 2 := le_rfl
  have hmain := mainresultsmallcase hp3 hm2 hF hE hα
  have hpos := dualDennistonPos_isTypeIIPDS hp3 hm2 hF hE hα
  dsimp only at hpos
  refine ⟨hmain.1, fun k' l' m' hreg ↦ ?_⟩
  obtain ⟨hk_eq, hl_eq, _⟩ := isRegularPDS_params_unique
    hpos.1 hreg (by norm_num) (by norm_num)
  subst hk_eq hl_eq
  have hnorm : ((27 : ℝ) - 42) ^ 2 + 4 * ((168 : ℝ) - 27) = 789 := by norm_num
  have hsqrt789_pos : 0 < Real.sqrt 789 := by positivity
  have hsqrt789_sq : Real.sqrt 789 ^ 2 = 789 := Real.sq_sqrt (by norm_num)
  have hk_ne : ((560 : ℕ) : ℝ) ≠
      ((Real.sqrt ((27 - 42) ^ 2 + 4 * (168 - 27)) - (27 - 42)) * (729 - 1) - 2 * 168) /
        (2 * Real.sqrt ((27 - 42) ^ 2 + 4 * (168 - 27))) := by
    rw [hnorm]
    intro heq
    have hmul := (eq_div_iff (mul_ne_zero two_ne_zero hsqrt789_pos.ne')).mp heq
    norm_num at hmul
    have hsqrt_eq : Real.sqrt 789 = 27 := by linarith
    have hsq := congrArg (· ^ 2) hsqrt_eq
    rw [hsqrt789_sq] at hsq
    norm_num at hsq
  have hΔ729 : ((27 : ℝ) - 42) ^ 2 + 4 * ((168 : ℝ) - 42) = 729 := by norm_num
  have hsqrt729 : Real.sqrt 729 = 27 := by
    rw [show (729 : ℝ) = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hk_ne, ?_⟩
  rw [hΔ729, hsqrt729]
  norm_num

end Erratum2

/-! ### 4. Erratum 3: Positive Dual vs. Negative Dual (`main.tex:283, 298-301, 410-413`) -/

section Erratum3

/-- **Erratum 3 universal disproof (`main.tex:283, 298-301, 410-413`, `arXiv:2311.00512v3`)**:
for every odd prime `p` and `m ≥ 2`, the literal positive-eigenvalue dual `Finset.dualPDSPos`
(`+√Δ` in `main.tex:283`) NEVER realizes the `r = m - 1` Denniston PDS parameters claimed in
`main.tex:298-301, 410-413` (it is the `-√Δ` branch `Finset.dualPDSNeg` that yields them, per
`dualDennistonNeg_isTypeIIPDS` and `finalTheorem_dualPDSNeg_in_prod`). -/
theorem erratum3_pos_dual_not_denniston_r_sub_one {p m : ℕ} [Fact p.Prime] {F E : Type*}
    [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] [Field E] [Fintype E]
    [DecidableEq E] [Algebra F E] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) F E] (hp : Odd p)
    (hm : 2 ≤ m) (hF : Fintype.card F = p ^ m) (hE : Fintype.card E = Fintype.card F ^ 2)
    {α : E} (hα : IsPrimitiveElement α) :
    ¬ ∃ l' m' : ℕ,
      (Finset.dualPDSPos (dennistonSet p F E α)
        ((p ^ (m + 1) - p ^ m + p) * (p ^ m - 1))
        (p ^ m - p + (p ^ (m + 1) - p ^ m + p) * (p - 2))
        ((p ^ (m + 1) - p ^ m + p) * (p - 1))).IsRegularPDS
          (p ^ (3 * m))
          ((p ^ (2 * m - 1) - p ^ m + p ^ (m - 1)) * (p ^ m - 1))
          l' m' := by
  rintro ⟨l', m', hreg⟩
  exact card_dualDennistonPos_ne_denniston_r_sub_one hp hm hF hE hα hreg.1.2.1

/-- **Erratum 3 concrete witness (`p = 3, m = 2` and `p = 3, m = 3`)**:
at `p = 3, m = 2`, `#dualPDSPos = 560 ≠ 168`, and at `p = 3, m = 3`,
`#dualPDSPos = 13832 ≠ 5850`, whereas `dualPDSNeg` has the exact Denniston `r = m - 1`
parameters. -/
theorem erratum3_pos_dual_concrete_m2_and_m3 :
    (∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 3)
      (_ : Algebra (ZMod 3) F) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : CharP E 3) (_ : Algebra F E) (_ : Algebra (ZMod 3) E)
      (_ : IsScalarTower (ZMod 3) F E) (α : E),
      IsPrimitiveElement α ∧
        #(Finset.dualPDSPos (dennistonSet 3 F E α) 168 27 42) = 560 ∧
        ¬ ∃ l' m' : ℕ, (Finset.dualPDSPos (dennistonSet 3 F E α) 168 27 42).IsRegularPDS
          729 168 l' m') ∧
    (∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 3)
      (_ : Algebra (ZMod 3) F) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : CharP E 3) (_ : Algebra F E) (_ : Algebra (ZMod 3) E)
      (_ : IsScalarTower (ZMod 3) F E) (α : E),
      IsPrimitiveElement α ∧
        #(Finset.dualPDSPos (dennistonSet 3 F E α) 1482 81 114) = 13832 ∧
        ¬ ∃ l' m' : ℕ, (Finset.dualPDSPos (dennistonSet 3 F E α) 1482 81 114).IsRegularPDS
          19683 5850 l' m') := by
  constructor
  · obtain ⟨F, E, _, _, _, _, _, _, _, _, _, _, _, _, hF, hE, α, hα, _, _, _, _, _, hpos⟩ :=
      nonvacuity_denniston_m2
    exact ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, α, hα, hpos.1.1.2.1, fun ⟨l', m', h⟩ ↦ by
        have hc := h.1.2.1
        rw [hpos.1.1.2.1] at hc
        norm_num at hc⟩
  · obtain ⟨F, E, _, _, _, _, _, _, _, _, _, _, _, _, hF, hE, α, hα, _, _, _, _, _, hpos⟩ :=
      nonvacuity_denniston_m3
    exact ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, α, hα, hpos.1.1.2.1, fun ⟨l', m', h⟩ ↦ by
        have hc := h.1.2.1
        rw [hpos.1.1.2.1] at hc
        norm_num at hc⟩

end Erratum3

end Papers.arxiv_2311_00512

end
