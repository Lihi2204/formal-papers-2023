module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum forgery attacks against OTR structures based on Simon's algorithm",
   arXiv:2310.02924, https://arxiv.org/abs/2310.02924, DOI:
   https://doi.org/10.1142/s021773232350092x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02924.Defs
public import Papers.arxiv_2310_02924.SimonSubroutine
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Forgery Attack on OTR Structures (Section 3)

This module formalizes Section 3 (Attack 1, Eqs. (8)–(16), lines 123–235) of Liu–Wang–Li
(`arXiv:2310.02924`), together with compiling counterexamples to the specific GF(2ⁿ) mask and
decoupling slips in the paper's literal formulas and complete proofs of their sharp repairs:

* **Compiling counterexamples on `𝔽₃₂ = 𝔽₂[X] / (X⁵ + X² + 1)` with `E(x) = x³`** (Section 3
  discrepancies documented in `README.md` under `## Formalization Notes`):
  * `counterexample_otrPaperFa_period_13`: disproves Eq. (12) (`f_a(x ⊕ 13δ ⊕ θ) = f_a(x)`), as
    `5δ ⊕ 13δ = 8δ ≠ 9δ` in `𝔽₂ⁿ`.
  * `counterexample_otrPaperFa_period_12`: shows that even replacing `13δ` with `12δ`, `f_a` with
    arbitrary fixed constants `α, β` is not `12δ ⊕ θ`-periodic unless `α ⊕ β = 12δ`.
  * `counterexample_otrPaperFbActual_period_12`: shows that substituting `C[1] = χ, C[3] = ϖ` into
    actual `Tag_OTR` does not produce a shared constant `μ` (`E(5δ ⊕ χ) ≠ E(9δ ⊕ ϖ)` in general),
    so `f_b` fails period `12δ ⊕ τ` unless `E(5δ ⊕ χ) = E(9δ ⊕ ϖ)`.
  * `counterexample_otrPaperForgeGt4` and `counterexample_otrPaperForgeFour`: disprove the literal
    `13δ` ciphertext forgery formulas at lines 224 (`d > 4`) and 234 (`d = 4`).
* **Sharp repaired periodicity and universal OTR ciphertext forgeries**:
  * `otrPaperFa_periodic_of_mask_eq`: `f_a` has period `12δ ⊕ θ` whenever `α ⊕ β = 12δ`.
  * `otrPaperFbEq13_periodic` and `otrPaperFbActual_periodic`: Eq. (13) with shared `μ` has period
    `12δ ⊕ τ`, while actual `Tag_OTR` has exact period `12δ ⊕ E(5δ ⊕ χ) ⊕ E(9δ ⊕ ϖ) ⊕ τ`.
  * `otrSimonFunGt4` (`d > 4`) and `otrSimonFunFour` (`d = 4`): single-oracle-query repaired Simon
    functions with unconditional exact period `12δ ⊕ θ` (`otrSimonFunGt4_periodic`,
    `otrSimonFunFour_periodic`) for every cipher `E`, every `δ`, and every `d ≥ 4`.
  * `otrForgeGt4` (`d > 4`) and `otrForgeFour` (`d = 4`): using `12δ` on all four leading blocks,
    unconditionally preserving `otrTagFromCipher` (`otrTagFromCipher_otrForgeGt4`,
    `otrTagFromCipher_otrForgeFour`) and strictly distinct from `C` off the degenerate fixed-point
    locus (`otrForgeGt4_ne`, `otrForgeFour_ne`).
* **End-to-end quantum forgery attacks & intended-domain non-vacuity witness**:
  * `otr_quantum_forgery_attack_gt4` and `otr_quantum_forgery_attack_four`: combining
    `Cslib.Quantum.simonAlg` (`shiSuccessProb_le_measureProb_simonFound`) with `otrForgeGt4` /
    `otrForgeFour` yields ciphertext forgery with probability `≥ shiSuccessProb n c ≥ 1 - 2^(-n)`
    for `c ≥ 4`.
  * `card_cubic_otr_collisions_le_four` and `otr_quantum_forgery_attack_gt4_witness`: algebraic
    degree-4 polynomial root bound proving `collisionRate ≤ 4 / 2^n = 1/8 ≤ 0.2908` for
    `E(x) = x³` on `𝔽₃₂`, jointly inhabiting all hypotheses of the end-to-end quantum forgery
    theorem.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_02924

open Finset Cslib Cslib.BitString Cslib.QueryComplexity Cslib.Quantum Polynomial

/-! ### Section 3 literal definitions and sharp repairs -/

section OTRAttackDefs

variable {K : Type*} [CommRing K]

/-- The paper's literal function `f_a` (`main.tex` Eq. (10), lines 157–158): evaluates `Tag_OTR`
for `d = 5` at `(x, αC, x ⊕ θ, βC, c5)` with constants `αC = C[2]` and `βC = C[4]`. -/
def otrPaperFa (E : K → K) (α δ θ αC βC c5 : K) (x : K) : K :=
  otrTagFromCipher E α δ ![x, αC, x + θ, βC, c5]

/-- Explicit closed form of `otrPaperFa` matching `main.tex` Eq. (10) & Eq. (11). -/
theorem otrPaperFa_eq [CharP K 2] (E : K → K) (α δ θ αC βC c5 x : K) :
    otrPaperFa E α δ θ αC βC c5 x =
      E (otrTagMask α δ 5 +
        E (gfMask α 4 δ + E (gfMask α 5 δ + x) + αC) +
        E (gfMask α 8 δ + E (gfMask α 9 δ + x + θ) + βC) +
        θ + E (gfMask α 16 δ) + c5) := by
  unfold otrPaperFa
  rw [otrTagFromCipher_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  calc otrTagMask α δ 5 + (E (gfMask α 4 δ + E (gfMask α 5 δ + x) + αC) + x) +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + βC) + (x + θ)) +
          (E (gfMask α 16 δ) + c5)
      = otrTagMask α δ 5 + E (gfMask α 4 δ + E (gfMask α 5 δ + x) + αC) +
          E (gfMask α 8 δ + E (gfMask α 9 δ + x + θ) + βC) +
          θ + E (gfMask α 16 δ) + c5 + (x + x) := by
        rw [add_assoc (gfMask α 9 δ) x θ]
        ring
    _ = otrTagMask α δ 5 + E (gfMask α 4 δ + E (gfMask α 5 δ + x) + αC) +
          E (gfMask α 8 δ + E (gfMask α 9 δ + x + θ) + βC) +
          θ + E (gfMask α 16 δ) + c5 := by
        rw [CharTwo.add_self_eq_zero, add_zero]

/-- The paper's simplified Eq. (13) expression for `f_b` (`main.tex` line 197), where both
`E(5δ ⊕ χ)` and `E(9δ ⊕ ϖ)` are replaced by a single shared constant `μ`. -/
def otrPaperFbEq13 (E : K → K) (α δ μ χ ϖ τ c5 : K) (x : K) : K :=
  E (otrTagMask α δ 5 + E (gfMask α 4 δ + μ + x) + χ +
    E (gfMask α 8 δ + μ + x + τ) + ϖ + E (gfMask α 16 δ) + c5)

/-- The actual OTR tag function `Tag_OTR(χ, x, ϖ, x ⊕ τ, c5)` when `C[1] = χ, C[3] = ϖ` are fixed
and `C[2] = x, C[4] = x ⊕ τ` vary (`main.tex` lines 191–196). -/
def otrPaperFbActual (E : K → K) (α δ χ ϖ τ c5 : K) (x : K) : K :=
  otrTagFromCipher E α δ ![χ, x, ϖ, x + τ, c5]

/-- The paper's literal `d > 4` forgery candidate (`main.tex` line 224), which shifts `C[1], C[3]`
by `13δ` and `C[2], C[4]` by `12δ`. -/
def otrPaperForgeGt4 (α δ : K) {d : ℕ} (hd : 4 < d) (C : Fin d → K) : Fin d → K :=
  fun j =>
    if j.val = 0 then gfMask α 13 δ + C ⟨2, by omega⟩
    else if j.val = 1 then gfMask α 12 δ + C ⟨3, by omega⟩
    else if j.val = 2 then gfMask α 13 δ + C ⟨0, by omega⟩
    else if j.val = 3 then gfMask α 12 δ + C ⟨1, by omega⟩
    else C j

/-- The paper's literal `d = 4` forgery candidate (`main.tex` line 234), which shifts `C[1], C[4]`
by `13δ` and `C[2], C[3]` by `12δ`. -/
def otrPaperForgeFour (α δ : K) (C : Fin 4 → K) : Fin 4 → K :=
  ![gfMask α 13 δ + C 3, gfMask α 12 δ + C 2, gfMask α 12 δ + C 1, gfMask α 13 δ + C 0]

/-- Repaired single-query Simon function for OTR with `d > 4`: couples the first four ciphertext
blocks as `(x, x ⊕ γ, x ⊕ θ, x ⊕ θ ⊕ γ)` while keeping `C[5..d]` unchanged, requiring a single
query to `otrTagFromCipher`. -/
def otrSimonFunGt4 (E : K → K) (α δ : K) {d : ℕ} (C : Fin d → K) (θ γ : K)
    (x : K) : K :=
  otrTagFromCipher E α δ fun j =>
    if j.val = 0 then x
    else if j.val = 1 then x + γ
    else if j.val = 2 then x + θ
    else if j.val = 3 then x + θ + γ
    else C j

/-- Repaired single-query Simon function for OTR with `d = 4`: couples the four ciphertext blocks
as `(x, x ⊕ γ, x ⊕ θ ⊕ γ, x ⊕ θ)` (respecting the `C[3] ↔ C[4]` swap in Eq. (16)). -/
def otrSimonFunFour (E : K → K) (α δ θ γ : K) (x : K) : K :=
  otrTagFromCipher E α δ ![x, x + γ, x + θ + γ, x + θ]

/-- Repaired OTR ciphertext forgery for `d > 4` given the recovered mask `m₁₂` (equal to `12δ`):
`(m₁₂ ⊕ C[3]) ‖ (m₁₂ ⊕ C[4]) ‖ (m₁₂ ⊕ C[1]) ‖ (m₁₂ ⊕ C[2]) ‖ C[5] ‖ ⋯ ‖ C[d]`. -/
def otrForgeGt4FromMask (m₁₂ : K) {d : ℕ} (hd : 4 < d) (C : Fin d → K) : Fin d → K :=
  fun j =>
    if j.val = 0 then m₁₂ + C ⟨2, by omega⟩
    else if j.val = 1 then m₁₂ + C ⟨3, by omega⟩
    else if j.val = 2 then m₁₂ + C ⟨0, by omega⟩
    else if j.val = 3 then m₁₂ + C ⟨1, by omega⟩
    else C j

/-- Repaired OTR ciphertext forgery for `d > 4` with `m₁₂ = 12δ`. -/
def otrForgeGt4 (α δ : K) {d : ℕ} (hd : 4 < d) (C : Fin d → K) : Fin d → K :=
  otrForgeGt4FromMask (gfMask α 12 δ) hd C

/-- Repaired OTR ciphertext forgery for `d = 4` given the recovered mask `m₁₂` (equal to `12δ`):
`(m₁₂ ⊕ C[4]) ‖ (m₁₂ ⊕ C[3]) ‖ (m₁₂ ⊕ C[2]) ‖ (m₁₂ ⊕ C[1])`. -/
def otrForgeFourFromMask (m₁₂ : K) (C : Fin 4 → K) : Fin 4 → K :=
  ![m₁₂ + C 3, m₁₂ + C 2, m₁₂ + C 1, m₁₂ + C 0]

/-- Repaired OTR ciphertext forgery for `d = 4` with `m₁₂ = 12δ`. -/
def otrForgeFour (α δ : K) (C : Fin 4 → K) : Fin 4 → K :=
  otrForgeFourFromMask (gfMask α 12 δ) C

end OTRAttackDefs

/-! ### Universal algebraic periodicity and forgery theorems (Section 3 repairs) -/

section RepairedOTRTheorems

variable {K : Type*} [CommRing K] [CharP K 2]

/-- Core GF(2ⁿ) mask-swap identities for `12δ`: `4δ ⊕ 12δ = 8δ`, `8δ ⊕ 12δ = 4δ`,
`5δ ⊕ 12δ = 9δ`, and `9δ ⊕ 12δ = 5δ`. -/
private theorem gfMask_twelve_swaps (α δ : K) :
    gfMask α 4 δ + gfMask α 12 δ = gfMask α 8 δ ∧
    gfMask α 8 δ + gfMask α 12 δ = gfMask α 4 δ ∧
    gfMask α 5 δ + gfMask α 12 δ = gfMask α 9 δ ∧
    gfMask α 9 δ + gfMask α 12 δ = gfMask α 5 δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gfMask_add]; rfl
  · rw [gfMask_add]; rfl
  · rw [gfMask_add]; rfl
  · rw [gfMask_add]; rfl

omit [CommRing K] [CharP K 2] in
private theorem vec4_eval (a b c d : K) :
    (![a, b, c, d] : Fin 4 → K) 0 = a ∧
    (![a, b, c, d] : Fin 4 → K) 1 = b ∧
    (![a, b, c, d] : Fin 4 → K) 2 = c ∧
    (![a, b, c, d] : Fin 4 → K) 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [CommRing K] [CharP K 2] in
private theorem ite4_beta (a b c e f0 f1 f2 f3 : K) :
    (if (0 : ℕ) = 0 then a else if (0 : ℕ) = 1 then b
      else if (0 : ℕ) = 2 then c else if (0 : ℕ) = 3 then e else f0) = a ∧
    (if (1 : ℕ) = 0 then a else if (1 : ℕ) = 1 then b
      else if (1 : ℕ) = 2 then c else if (1 : ℕ) = 3 then e else f1) = b ∧
    (if (2 : ℕ) = 0 then a else if (2 : ℕ) = 1 then b
      else if (2 : ℕ) = 2 then c else if (2 : ℕ) = 3 then e else f2) = c ∧
    (if (3 : ℕ) = 0 then a else if (3 : ℕ) = 1 then b
      else if (3 : ℕ) = 2 then c else if (3 : ℕ) = 3 then e else f3) = e :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- Sharp repair of Eq. (12) for the original `f_a`: `otrPaperFa` has period `s = 12δ ⊕ θ`
whenever the constants satisfy `αC ⊕ βC = 12δ`. -/
theorem otrPaperFa_periodic_of_mask_eq (E : K → K) (α δ θ αC βC c5 : K)
    (hmask : αC + βC = gfMask α 12 δ) (x : K) :
    otrPaperFa E α δ θ αC βC c5 (x + (gfMask α 12 δ + θ)) =
      otrPaperFa E α δ θ αC βC c5 x := by
  obtain ⟨h4, h8, h5, h9⟩ := gfMask_twelve_swaps α δ
  have hαβ : gfMask α 4 δ + αC = gfMask α 8 δ + βC := by
    calc gfMask α 4 δ + αC
        = gfMask α 8 δ + gfMask α 12 δ + αC := by rw [h8]
      _ = gfMask α 8 δ + (αC + βC) + αC := by rw [← hmask]
      _ = gfMask α 8 δ + βC + (αC + αC) := by ring
      _ = gfMask α 8 δ + βC := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [otrPaperFa_eq, otrPaperFa_eq]
  congr 1
  have ha : gfMask α 5 δ + (x + (gfMask α 12 δ + θ)) = gfMask α 9 δ + x + θ := by
    calc gfMask α 5 δ + (x + (gfMask α 12 δ + θ))
        = (gfMask α 5 δ + gfMask α 12 δ) + x + θ := by ring
      _ = gfMask α 9 δ + x + θ := by rw [h5]
  have hb : gfMask α 9 δ + (x + (gfMask α 12 δ + θ)) + θ = gfMask α 5 δ + x := by
    calc gfMask α 9 δ + (x + (gfMask α 12 δ + θ)) + θ
        = (gfMask α 9 δ + gfMask α 12 δ) + x + (θ + θ) := by ring
      _ = gfMask α 5 δ + x := by rw [h9, CharTwo.add_self_eq_zero, add_zero]
  rw [ha, hb]
  have h1 : gfMask α 4 δ + E (gfMask α 9 δ + x + θ) + αC =
      gfMask α 8 δ + E (gfMask α 9 δ + x + θ) + βC := by
    calc gfMask α 4 δ + E (gfMask α 9 δ + x + θ) + αC
        = (gfMask α 4 δ + αC) + E (gfMask α 9 δ + x + θ) := by ring
      _ = (gfMask α 8 δ + βC) + E (gfMask α 9 δ + x + θ) := by rw [hαβ]
      _ = gfMask α 8 δ + E (gfMask α 9 δ + x + θ) + βC := by ring
  have h2 : gfMask α 8 δ + E (gfMask α 5 δ + x) + βC =
      gfMask α 4 δ + E (gfMask α 5 δ + x) + αC := by
    calc gfMask α 8 δ + E (gfMask α 5 δ + x) + βC
        = (gfMask α 8 δ + βC) + E (gfMask α 5 δ + x) := by ring
      _ = (gfMask α 4 δ + αC) + E (gfMask α 5 δ + x) := by rw [hαβ]
      _ = gfMask α 4 δ + E (gfMask α 5 δ + x) + αC := by ring
  rw [h1, h2]
  ring

/-- Equation (15) of `arXiv:2310.02924` holds for the simplified Eq. (13) expression with shared
constant `μ`: `otrPaperFbEq13` has exact period `12δ ⊕ τ`. -/
theorem otrPaperFbEq13_periodic (E : K → K) (α δ μ χ ϖ τ c5 x : K) :
    otrPaperFbEq13 E α δ μ χ ϖ τ c5 (x + (gfMask α 12 δ + τ)) =
      otrPaperFbEq13 E α δ μ χ ϖ τ c5 x := by
  obtain ⟨h4, h8, _, _⟩ := gfMask_twelve_swaps α δ
  unfold otrPaperFbEq13
  congr 1
  have ha : gfMask α 4 δ + μ + (x + (gfMask α 12 δ + τ)) = gfMask α 8 δ + μ + x + τ := by
    calc gfMask α 4 δ + μ + (x + (gfMask α 12 δ + τ))
        = (gfMask α 4 δ + gfMask α 12 δ) + μ + x + τ := by ring
      _ = gfMask α 8 δ + μ + x + τ := by rw [h4]
  have hb : gfMask α 8 δ + μ + (x + (gfMask α 12 δ + τ)) + τ = gfMask α 4 δ + μ + x := by
    calc gfMask α 8 δ + μ + (x + (gfMask α 12 δ + τ)) + τ
        = (gfMask α 8 δ + gfMask α 12 δ) + μ + x + (τ + τ) := by ring
      _ = gfMask α 4 δ + μ + x := by rw [h8, CharTwo.add_self_eq_zero, add_zero]
  rw [ha, hb]
  ring

/-- Sharp characterization of the true period of `otrPaperFbActual` (actual `Tag_OTR` with fixed
`C[1] = χ, C[3] = ϖ`): its exact period is `12δ ⊕ E(5δ ⊕ χ) ⊕ E(9δ ⊕ ϖ) ⊕ τ` (which reduces to
`12δ ⊕ τ` iff `E(5δ ⊕ χ) = E(9δ ⊕ ϖ)`). -/
theorem otrPaperFbActual_periodic (E : K → K) (α δ χ ϖ τ c5 x : K) :
    otrPaperFbActual E α δ χ ϖ τ c5
        (x + (gfMask α 12 δ + E (gfMask α 5 δ + χ) + E (gfMask α 9 δ + ϖ) + τ)) =
      otrPaperFbActual E α δ χ ϖ τ c5 x := by
  obtain ⟨h4, h8, _, _⟩ := gfMask_twelve_swaps α δ
  unfold otrPaperFbActual
  rw [otrTagFromCipher_five, otrTagFromCipher_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  set μ₁ := E (gfMask α 5 δ + χ)
  set μ₂ := E (gfMask α 9 δ + ϖ)
  have ha : gfMask α 4 δ + μ₁ + (x + (gfMask α 12 δ + μ₁ + μ₂ + τ)) =
      gfMask α 8 δ + μ₂ + (x + τ) := by
    calc gfMask α 4 δ + μ₁ + (x + (gfMask α 12 δ + μ₁ + μ₂ + τ))
        = (gfMask α 4 δ + gfMask α 12 δ) + μ₂ + (x + τ) + (μ₁ + μ₁) := by ring
      _ = gfMask α 8 δ + μ₂ + (x + τ) := by rw [h4, CharTwo.add_self_eq_zero, add_zero]
  have hb : gfMask α 8 δ + μ₂ + (x + (gfMask α 12 δ + μ₁ + μ₂ + τ) + τ) =
      gfMask α 4 δ + μ₁ + x := by
    calc gfMask α 8 δ + μ₂ + (x + (gfMask α 12 δ + μ₁ + μ₂ + τ) + τ)
        = (gfMask α 8 δ + gfMask α 12 δ) + μ₁ + x + (μ₂ + μ₂) + (τ + τ) := by ring
      _ = gfMask α 4 δ + μ₁ + x := by
          rw [h8, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
  rw [ha, hb]
  ring

/-- **Repaired OTR Simon periodicity for `d > 4`**: for every cipher `E`, every `α, δ, θ, γ`, and
every `d > 4` ciphertext `C`, the single-query function `otrSimonFunGt4` has exact period
`s = 12δ ⊕ θ`. -/
theorem otrSimonFunGt4_periodic (E : K → K) (α δ : K) {d : ℕ} (hd : 4 < d) (C : Fin d → K)
    (θ γ x : K) :
    otrSimonFunGt4 E α δ C θ γ (x + (gfMask α 12 δ + θ)) =
      otrSimonFunGt4 E α δ C θ γ x := by
  obtain ⟨h4, h8, h5, h9⟩ := gfMask_twelve_swaps α δ
  unfold otrSimonFunGt4
  refine otrTagFromCipher_eq_of_pair12_sum E α δ hd ?_ ?_
  · intro j hj
    have h0 : j.val ≠ 0 := by omega
    have h1 : j.val ≠ 1 := by omega
    have h2 : j.val ≠ 2 := by omega
    have h3 : j.val ≠ 3 := by omega
    simp [h0, h1, h2, h3]
  · rw [otrDecrypt_block2_gt4 E α δ hd, otrDecrypt_block4_gt4 E α δ hd,
      otrDecrypt_block2_gt4 E α δ hd, otrDecrypt_block4_gt4 E α δ hd]
    dsimp only
    obtain ⟨h0l, h1l, h2l, h3l⟩ := ite4_beta (x + (gfMask α 12 δ + θ))
      (x + (gfMask α 12 δ + θ) + γ) (x + (gfMask α 12 δ + θ) + θ)
      (x + (gfMask α 12 δ + θ) + θ + γ)
      (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) (C ⟨2, by omega⟩) (C ⟨3, by omega⟩)
    obtain ⟨h0r, h1r, h2r, h3r⟩ := ite4_beta x (x + γ) (x + θ) (x + θ + γ)
      (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) (C ⟨2, by omega⟩) (C ⟨3, by omega⟩)
    rw [h0l, h1l, h2l, h3l, h0r, h1r, h2r, h3r]
    have h1a : gfMask α 5 δ + (x + (gfMask α 12 δ + θ)) = gfMask α 9 δ + (x + θ) := by
      calc gfMask α 5 δ + (x + (gfMask α 12 δ + θ))
          = (gfMask α 5 δ + gfMask α 12 δ) + (x + θ) := by ring
        _ = gfMask α 9 δ + (x + θ) := by rw [h5]
    have h1b : gfMask α 4 δ + E (gfMask α 9 δ + (x + θ)) +
          (x + (gfMask α 12 δ + θ) + γ) =
        gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ) := by
      calc gfMask α 4 δ + E (gfMask α 9 δ + (x + θ)) + (x + (gfMask α 12 δ + θ) + γ)
          = (gfMask α 4 δ + gfMask α 12 δ) + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ) := by ring
        _ = gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ) := by rw [h4]
    have h2a : gfMask α 9 δ + (x + (gfMask α 12 δ + θ) + θ) = gfMask α 5 δ + x := by
      calc gfMask α 9 δ + (x + (gfMask α 12 δ + θ) + θ)
          = (gfMask α 9 δ + gfMask α 12 δ) + x + (θ + θ) := by ring
        _ = gfMask α 5 δ + x := by rw [h9, CharTwo.add_self_eq_zero, add_zero]
    have h2b : gfMask α 8 δ + E (gfMask α 5 δ + x) + (x + (gfMask α 12 δ + θ) + θ + γ) =
        gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ) := by
      calc gfMask α 8 δ + E (gfMask α 5 δ + x) + (x + (gfMask α 12 δ + θ) + θ + γ)
          = (gfMask α 8 δ + gfMask α 12 δ) + E (gfMask α 5 δ + x) + (x + γ) + (θ + θ) := by ring
        _ = gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ) := by
            rw [h8, CharTwo.add_self_eq_zero, add_zero]
    rw [h1a, h1b, h2a, h2b]
    calc E (gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ)) +
            (x + (gfMask α 12 δ + θ)) +
            (E (gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ)) +
              (x + (gfMask α 12 δ + θ) + θ))
        = (E (gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ)) + x) +
            (E (gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ)) + (x + θ)) +
            ((gfMask α 12 δ + gfMask α 12 δ) + (θ + θ)) := by ring
      _ = (E (gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ)) + x) +
            (E (gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ)) + (x + θ)) := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

/-- **Repaired OTR Simon periodicity for `d = 4`**: for every cipher `E` and every `α, δ, θ, γ`,
the single-query function `otrSimonFunFour` has exact period `s = 12δ ⊕ θ`. -/
theorem otrSimonFunFour_periodic (E : K → K) (α δ θ γ x : K) :
    otrSimonFunFour E α δ θ γ (x + (gfMask α 12 δ + θ)) =
      otrSimonFunFour E α δ θ γ x := by
  obtain ⟨h4, h8, h5, h9⟩ := gfMask_twelve_swaps α δ
  unfold otrSimonFunFour
  rw [otrTagFromCipher_four, otrTagFromCipher_four]
  obtain ⟨h0l, h1l, h2l, h3l⟩ := vec4_eval (x + (gfMask α 12 δ + θ))
    (x + (gfMask α 12 δ + θ) + γ) (x + (gfMask α 12 δ + θ) + θ + γ)
    (x + (gfMask α 12 δ + θ) + θ)
  obtain ⟨h0r, h1r, h2r, h3r⟩ := vec4_eval x (x + γ) (x + θ + γ) (x + θ)
  rw [h0l, h1l, h2l, h3l, h0r, h1r, h2r, h3r]
  congr 1
  have h1a : gfMask α 5 δ + (x + (gfMask α 12 δ + θ)) = gfMask α 9 δ + (x + θ) := by
    calc gfMask α 5 δ + (x + (gfMask α 12 δ + θ))
        = (gfMask α 5 δ + gfMask α 12 δ) + (x + θ) := by ring
      _ = gfMask α 9 δ + (x + θ) := by rw [h5]
  have h1b : gfMask α 4 δ + E (gfMask α 9 δ + (x + θ)) + (x + (gfMask α 12 δ + θ) + γ) =
      gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ) := by
    calc gfMask α 4 δ + E (gfMask α 9 δ + (x + θ)) + (x + (gfMask α 12 δ + θ) + γ)
        = (gfMask α 4 δ + gfMask α 12 δ) + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ) := by ring
      _ = gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ) := by rw [h4]
  have h2a : gfMask α 9 δ + (x + (gfMask α 12 δ + θ) + θ) = gfMask α 5 δ + x := by
    calc gfMask α 9 δ + (x + (gfMask α 12 δ + θ) + θ)
        = (gfMask α 9 δ + gfMask α 12 δ) + x + (θ + θ) := by ring
      _ = gfMask α 5 δ + x := by rw [h9, CharTwo.add_self_eq_zero, add_zero]
  have h2b : gfMask α 8 δ + E (gfMask α 5 δ + x) + (x + (gfMask α 12 δ + θ) + θ + γ) =
      gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ) := by
    calc gfMask α 8 δ + E (gfMask α 5 δ + x) + (x + (gfMask α 12 δ + θ) + θ + γ)
        = (gfMask α 8 δ + gfMask α 12 δ) + E (gfMask α 5 δ + x) + (x + γ) + (θ + θ) := by ring
      _ = gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ) := by
          rw [h8, CharTwo.add_self_eq_zero, add_zero]
  rw [h1a, h1b, h2a, h2b]
  calc gfMask α 26 δ +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ)) +
            (x + (gfMask α 12 δ + θ))) +
          (E (gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ)) +
            (x + (gfMask α 12 δ + θ) + θ))
      = gfMask α 26 δ +
          (E (gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ)) + x) +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ)) + (x + θ)) +
          ((gfMask α 12 δ + gfMask α 12 δ) + (θ + θ)) := by ring
    _ = gfMask α 26 δ +
          (E (gfMask α 4 δ + E (gfMask α 5 δ + x) + (x + γ)) + x) +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + (x + θ)) + (x + θ + γ)) + (x + θ)) := by
        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

/-- **Repaired universal OTR ciphertext forgery for `d > 4`** (repairing `main.tex` line 224 by
replacing `13δ` with `12δ`): for EVERY cipher `E`, EVERY `α, δ`, EVERY `d > 4`, and EVERY
ciphertext `C`, the forged ciphertext `otrForgeGt4 α δ hd C` has the exact same OTR tag as `C`. -/
theorem otrTagFromCipher_otrForgeGt4 (E : K → K) (α δ : K) {d : ℕ} (hd : 4 < d)
    (C : Fin d → K) :
    otrTagFromCipher E α δ (otrForgeGt4 α δ hd C) = otrTagFromCipher E α δ C := by
  obtain ⟨h4, h8, h5, h9⟩ := gfMask_twelve_swaps α δ
  unfold otrForgeGt4 otrForgeGt4FromMask
  refine otrTagFromCipher_eq_of_pair12_sum E α δ hd ?_ ?_
  · intro j hj
    have h0 : j.val ≠ 0 := by omega
    have h1 : j.val ≠ 1 := by omega
    have h2 : j.val ≠ 2 := by omega
    have h3 : j.val ≠ 3 := by omega
    simp [h0, h1, h2, h3]
  · rw [otrDecrypt_block2_gt4 E α δ hd, otrDecrypt_block4_gt4 E α δ hd,
      otrDecrypt_block2_gt4 E α δ hd, otrDecrypt_block4_gt4 E α δ hd]
    dsimp only
    obtain ⟨h0l, h1l, h2l, h3l⟩ := ite4_beta (gfMask α 12 δ + C ⟨2, by omega⟩)
      (gfMask α 12 δ + C ⟨3, by omega⟩) (gfMask α 12 δ + C ⟨0, by omega⟩)
      (gfMask α 12 δ + C ⟨1, by omega⟩)
      (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) (C ⟨2, by omega⟩) (C ⟨3, by omega⟩)
    rw [h0l, h1l, h2l, h3l]
    have h1a : gfMask α 5 δ + (gfMask α 12 δ + C ⟨2, by omega⟩) =
        gfMask α 9 δ + C ⟨2, by omega⟩ := by
      rw [← add_assoc, h5]
    have h1b : gfMask α 4 δ + E (gfMask α 9 δ + C ⟨2, by omega⟩) +
          (gfMask α 12 δ + C ⟨3, by omega⟩) =
        gfMask α 8 δ + E (gfMask α 9 δ + C ⟨2, by omega⟩) + C ⟨3, by omega⟩ := by
      calc gfMask α 4 δ + E (gfMask α 9 δ + C ⟨2, by omega⟩) +
              (gfMask α 12 δ + C ⟨3, by omega⟩)
          = (gfMask α 4 δ + gfMask α 12 δ) + E (gfMask α 9 δ + C ⟨2, by omega⟩) +
              C ⟨3, by omega⟩ := by ring
        _ = gfMask α 8 δ + E (gfMask α 9 δ + C ⟨2, by omega⟩) + C ⟨3, by omega⟩ := by rw [h4]
    have h2a : gfMask α 9 δ + (gfMask α 12 δ + C ⟨0, by omega⟩) =
        gfMask α 5 δ + C ⟨0, by omega⟩ := by
      rw [← add_assoc, h9]
    have h2b : gfMask α 8 δ + E (gfMask α 5 δ + C ⟨0, by omega⟩) +
          (gfMask α 12 δ + C ⟨1, by omega⟩) =
        gfMask α 4 δ + E (gfMask α 5 δ + C ⟨0, by omega⟩) + C ⟨1, by omega⟩ := by
      calc gfMask α 8 δ + E (gfMask α 5 δ + C ⟨0, by omega⟩) +
              (gfMask α 12 δ + C ⟨1, by omega⟩)
          = (gfMask α 8 δ + gfMask α 12 δ) + E (gfMask α 5 δ + C ⟨0, by omega⟩) +
              C ⟨1, by omega⟩ := by ring
        _ = gfMask α 4 δ + E (gfMask α 5 δ + C ⟨0, by omega⟩) + C ⟨1, by omega⟩ := by rw [h8]
    rw [h1a, h1b, h2a, h2b]
    calc (E (gfMask α 8 δ + E (gfMask α 9 δ + C ⟨2, by omega⟩) + C ⟨3, by omega⟩) +
            (gfMask α 12 δ + C ⟨2, by omega⟩)) +
          (E (gfMask α 4 δ + E (gfMask α 5 δ + C ⟨0, by omega⟩) + C ⟨1, by omega⟩) +
            (gfMask α 12 δ + C ⟨0, by omega⟩))
        = (E (gfMask α 4 δ + E (gfMask α 5 δ + C ⟨0, by omega⟩) + C ⟨1, by omega⟩) +
            C ⟨0, by omega⟩) +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + C ⟨2, by omega⟩) + C ⟨3, by omega⟩) +
            C ⟨2, by omega⟩) +
          (gfMask α 12 δ + gfMask α 12 δ) := by ring
      _ = (E (gfMask α 4 δ + E (gfMask α 5 δ + C ⟨0, by omega⟩) + C ⟨1, by omega⟩) +
            C ⟨0, by omega⟩) +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + C ⟨2, by omega⟩) + C ⟨3, by omega⟩) +
            C ⟨2, by omega⟩) := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- Non-triviality (`C' ≠ C`) of the repaired `d > 4` OTR forgery: `otrForgeGt4 α δ hd C ≠ C`
whenever `C[1] ⊕ C[3] ≠ 12δ` or `C[2] ⊕ C[4] ≠ 12δ`. -/
theorem otrForgeGt4_ne (α δ : K) {d : ℕ} (hd : 4 < d) (C : Fin d → K)
    (hne : C ⟨0, by omega⟩ + C ⟨2, by omega⟩ ≠ gfMask α 12 δ ∨
      C ⟨1, by omega⟩ + C ⟨3, by omega⟩ ≠ gfMask α 12 δ) :
    otrForgeGt4 α δ hd C ≠ C := by
  intro heq
  rcases hne with h02 | h13
  · apply h02
    have h0 := congrFun heq ⟨0, by omega⟩
    simp only [otrForgeGt4, otrForgeGt4FromMask, ite_true] at h0
    calc C ⟨0, by omega⟩ + C ⟨2, by omega⟩
        = (gfMask α 12 δ + C ⟨2, by omega⟩) + C ⟨2, by omega⟩ := by rw [← h0]
      _ = gfMask α 12 δ + (C ⟨2, by omega⟩ + C ⟨2, by omega⟩) := by rw [add_assoc]
      _ = gfMask α 12 δ := by rw [CharTwo.add_self_eq_zero, add_zero]
  · apply h13
    have h1 := congrFun heq ⟨1, by omega⟩
    have h1' : gfMask α 12 δ + C ⟨3, by omega⟩ = C ⟨1, by omega⟩ := by
      simpa [otrForgeGt4, otrForgeGt4FromMask] using h1
    calc C ⟨1, by omega⟩ + C ⟨3, by omega⟩
        = (gfMask α 12 δ + C ⟨3, by omega⟩) + C ⟨3, by omega⟩ := by rw [← h1']
      _ = gfMask α 12 δ + (C ⟨3, by omega⟩ + C ⟨3, by omega⟩) := by rw [add_assoc]
      _ = gfMask α 12 δ := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- **Repaired universal OTR ciphertext forgery for `d = 4`** (repairing `main.tex` line 234 by
replacing `13δ` with `12δ`): for EVERY cipher `E`, EVERY `α, δ`, and EVERY 4-block ciphertext `C`,
`otrForgeFour α δ C` has the exact same OTR tag as `C`. -/
theorem otrTagFromCipher_otrForgeFour (E : K → K) (α δ : K) (C : Fin 4 → K) :
    otrTagFromCipher E α δ (otrForgeFour α δ C) = otrTagFromCipher E α δ C := by
  obtain ⟨h4, h8, h5, h9⟩ := gfMask_twelve_swaps α δ
  unfold otrForgeFour otrForgeFourFromMask
  rw [otrTagFromCipher_four, otrTagFromCipher_four]
  obtain ⟨h0l, h1l, h2l, h3l⟩ := vec4_eval (gfMask α 12 δ + C 3) (gfMask α 12 δ + C 2)
    (gfMask α 12 δ + C 1) (gfMask α 12 δ + C 0)
  rw [h0l, h1l, h2l, h3l]
  congr 1
  have h1a : gfMask α 5 δ + (gfMask α 12 δ + C 3) = gfMask α 9 δ + C 3 := by
    rw [← add_assoc, h5]
  have h1b : gfMask α 4 δ + E (gfMask α 9 δ + C 3) + (gfMask α 12 δ + C 2) =
      gfMask α 8 δ + E (gfMask α 9 δ + C 3) + C 2 := by
    calc gfMask α 4 δ + E (gfMask α 9 δ + C 3) + (gfMask α 12 δ + C 2)
        = (gfMask α 4 δ + gfMask α 12 δ) + E (gfMask α 9 δ + C 3) + C 2 := by ring
      _ = gfMask α 8 δ + E (gfMask α 9 δ + C 3) + C 2 := by rw [h4]
  have h2a : gfMask α 9 δ + (gfMask α 12 δ + C 0) = gfMask α 5 δ + C 0 := by
    rw [← add_assoc, h9]
  have h2b : gfMask α 8 δ + E (gfMask α 5 δ + C 0) + (gfMask α 12 δ + C 1) =
      gfMask α 4 δ + E (gfMask α 5 δ + C 0) + C 1 := by
    calc gfMask α 8 δ + E (gfMask α 5 δ + C 0) + (gfMask α 12 δ + C 1)
        = (gfMask α 8 δ + gfMask α 12 δ) + E (gfMask α 5 δ + C 0) + C 1 := by ring
      _ = gfMask α 4 δ + E (gfMask α 5 δ + C 0) + C 1 := by rw [h8]
  rw [h1a, h1b, h2a, h2b]
  calc gfMask α 26 δ +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + C 3) + C 2) + (gfMask α 12 δ + C 3)) +
          (E (gfMask α 4 δ + E (gfMask α 5 δ + C 0) + C 1) + (gfMask α 12 δ + C 0))
      = gfMask α 26 δ +
          (E (gfMask α 4 δ + E (gfMask α 5 δ + C 0) + C 1) + C 0) +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + C 3) + C 2) + C 3) +
          (gfMask α 12 δ + gfMask α 12 δ) := by ring
    _ = gfMask α 26 δ +
          (E (gfMask α 4 δ + E (gfMask α 5 δ + C 0) + C 1) + C 0) +
          (E (gfMask α 8 δ + E (gfMask α 9 δ + C 3) + C 2) + C 3) := by
        rw [CharTwo.add_self_eq_zero, add_zero]

/-- Non-triviality (`C' ≠ C`) of the repaired `d = 4` OTR forgery: `otrForgeFour α δ C ≠ C`
whenever `C[1] ⊕ C[4] ≠ 12δ` or `C[2] ⊕ C[3] ≠ 12δ`. -/
theorem otrForgeFour_ne (α δ : K) (C : Fin 4 → K)
    (hne : C 0 + C 3 ≠ gfMask α 12 δ ∨ C 1 + C 2 ≠ gfMask α 12 δ) :
    otrForgeFour α δ C ≠ C := by
  intro heq
  rcases hne with h03 | h12
  · apply h03
    have h0 := congrFun heq 0
    have h0' : (otrForgeFour α δ C) 0 = gfMask α 12 δ + C 3 := rfl
    rw [h0'] at h0
    calc C 0 + C 3 = (gfMask α 12 δ + C 3) + C 3 := by rw [← h0]
      _ = gfMask α 12 δ + (C 3 + C 3) := by rw [add_assoc]
      _ = gfMask α 12 δ := by rw [CharTwo.add_self_eq_zero, add_zero]
  · apply h12
    have h1 := congrFun heq 1
    have h1' : (otrForgeFour α δ C) 1 = gfMask α 12 δ + C 2 := rfl
    rw [h1'] at h1
    calc C 1 + C 2 = (gfMask α 12 δ + C 2) + C 2 := by rw [← h1]
      _ = gfMask α 12 δ + (C 2 + C 2) := by rw [add_assoc]
      _ = gfMask α 12 δ := by rw [CharTwo.add_self_eq_zero, add_zero]

end RepairedOTRTheorems

/-! ### Compiling counterexamples to the paper's literal Section 3 formulas on `𝔽₃₂` -/

section Section3Counterexamples

private theorem charP_gf32 : CharP (AdjoinRoot gf32Poly) 2 :=
  charP_adjoinRoot irreducible_gf32Poly

private theorem two_eq_zero_gf32 : (2 : AdjoinRoot gf32Poly) = 0 := by
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  exact CharTwo.two_eq_zero

private theorem gf32_cube_4 : (gfCoeff gf32Root 4) ^ 3 = gfCoeff gf32Root 10 := by
  rw [gfCoeff_four, gfCoeff_ten]
  linear_combination gf32Root * gf32Root_rel + (-gf32Root - gf32Root ^ 3) * two_eq_zero_gf32

private theorem gf32_cube_5 : (gfCoeff gf32Root 5) ^ 3 =
    1 + gf32Root + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4 := by
  rw [gfCoeff_five]
  linear_combination gf32Root * gf32Root_rel +
    (-gf32Root + gf32Root ^ 2 - gf32Root ^ 3 + gf32Root ^ 4) * two_eq_zero_gf32

private theorem gf32_cube_8 : (gfCoeff gf32Root 8) ^ 3 = gfCoeff gf32Root 26 := by
  rw [gfCoeff_eight, gfCoeff_twenty_six]
  linear_combination (gf32Root + gf32Root ^ 4) * gf32Root_rel +
    (-gf32Root - gf32Root ^ 3 - gf32Root ^ 4 - gf32Root ^ 6) * two_eq_zero_gf32

private theorem gf32_cube_9 : (gfCoeff gf32Root 9) ^ 3 = 1 + gf32Root ^ 3 + gf32Root ^ 4 := by
  rw [gfCoeff_nine]
  linear_combination gf32Root ^ 4 * gf32Root_rel +
    (gf32Root ^ 3 - gf32Root ^ 4 + gf32Root ^ 6) * two_eq_zero_gf32

private theorem gf32_cube_14 : (gfCoeff gf32Root 14) ^ 3 = gfCoeff gf32Root 5 := by
  rw [gfCoeff_fourteen, gfCoeff_five]
  linear_combination (1 + gf32Root ^ 3 + gf32Root ^ 4) * gf32Root_rel +
    (-1 - gf32Root ^ 2 + gf32Root ^ 4 + 2 * gf32Root ^ 5 + 3 * gf32Root ^ 6 +
      3 * gf32Root ^ 7 + gf32Root ^ 8) * two_eq_zero_gf32

private theorem gf32_cube_17 : (1 + gf32Root ^ 4) ^ 3 = gf32Root + gf32Root ^ 4 := by
  linear_combination
    (1 + gf32Root + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4 + gf32Root ^ 7) * gf32Root_rel +
    (-gf32Root - gf32Root ^ 2 - gf32Root ^ 3 - gf32Root ^ 5 - gf32Root ^ 6 - gf32Root ^ 7 +
      gf32Root ^ 8 - gf32Root ^ 9) * two_eq_zero_gf32

private theorem gf32_cube_18 : (gf32Root + gf32Root ^ 4) ^ 3 =
    gf32Root + gf32Root ^ 2 + gf32Root ^ 4 := by
  linear_combination (gf32Root + gf32Root ^ 2 + gf32Root ^ 7) * gf32Root_rel +
    (-gf32Root - gf32Root ^ 2 - gf32Root ^ 4 + gf32Root ^ 6 - gf32Root ^ 7 + gf32Root ^ 9) *
      two_eq_zero_gf32

private theorem gf32_cube_23 : (1 + gf32Root + gf32Root ^ 2 + gf32Root ^ 4) ^ 3 =
    1 + gf32Root + gf32Root ^ 3 + gf32Root ^ 4 := by
  linear_combination (gf32Root ^ 5 + gf32Root ^ 7) * gf32Root_rel +
    (gf32Root + 3 * gf32Root ^ 2 + 3 * gf32Root ^ 3 + 4 * gf32Root ^ 4 + 4 * gf32Root ^ 5 +
      5 * gf32Root ^ 6 + 2 * gf32Root ^ 7 + 3 * gf32Root ^ 8 + gf32Root ^ 9 + gf32Root ^ 10) *
      two_eq_zero_gf32

private theorem gf32_cube_27 : (1 + gf32Root + gf32Root ^ 3 + gf32Root ^ 4) ^ 3 =
    1 + gf32Root + gf32Root ^ 4 := by
  linear_combination
    (gf32Root ^ 2 + gf32Root ^ 4 + gf32Root ^ 5 + gf32Root ^ 6 + gf32Root ^ 7) * gf32Root_rel +
    (gf32Root + gf32Root ^ 2 + 2 * gf32Root ^ 3 + 3 * gf32Root ^ 4 + 4 * gf32Root ^ 5 +
      2 * gf32Root ^ 6 + 3 * gf32Root ^ 7 + 4 * gf32Root ^ 8 + gf32Root ^ 9 + gf32Root ^ 10 +
      gf32Root ^ 11) * two_eq_zero_gf32

private theorem gf32_cube_29 : (1 + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4) ^ 3 =
    1 + gf32Root + gf32Root ^ 2 := by
  linear_combination (gf32Root + gf32Root ^ 6 + gf32Root ^ 7) * gf32Root_rel +
    (-gf32Root + gf32Root ^ 2 + gf32Root ^ 3 + 3 * gf32Root ^ 4 + 3 * gf32Root ^ 5 +
      4 * gf32Root ^ 6 + 4 * gf32Root ^ 7 + 4 * gf32Root ^ 8 + 3 * gf32Root ^ 9 +
      3 * gf32Root ^ 10 + gf32Root ^ 11) * two_eq_zero_gf32

private theorem gf32_cube_30 : (gf32Root + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4) ^ 3 =
    1 + gf32Root ^ 4 := by
  linear_combination
    (1 + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4 + gf32Root ^ 6 + gf32Root ^ 7) * gf32Root_rel +
    (-1 - gf32Root ^ 2 + 2 * gf32Root ^ 5 + 4 * gf32Root ^ 6 + 5 * gf32Root ^ 7 +
      5 * gf32Root ^ 8 + 4 * gf32Root ^ 9 + 3 * gf32Root ^ 10 + gf32Root ^ 11) *
      two_eq_zero_gf32

/-- Helper evaluating the base inner sum `(4 + E(5))^3 + (8 + E(9))^3 = 1` in `𝔽₃₂`. -/
private theorem gf32_base_inner_sum :
    (gfMask gf32Root 4 1 + (gfMask gf32Root 5 1) ^ 3) ^ 3 +
      (gfMask gf32Root 8 1 + (gfMask gf32Root 9 1) ^ 3) ^ 3 = 1 := by
  simp only [gfMask_one_right, gf32_cube_5, gf32_cube_9, gfCoeff_four, gfCoeff_eight]
  have h1 : gf32Root ^ 2 + (1 + gf32Root + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4) =
      1 + gf32Root + gf32Root ^ 3 + gf32Root ^ 4 := by
    linear_combination gf32Root ^ 2 * two_eq_zero_gf32
  have h2 : gf32Root ^ 3 + (1 + gf32Root ^ 3 + gf32Root ^ 4) = 1 + gf32Root ^ 4 := by
    linear_combination gf32Root ^ 3 * two_eq_zero_gf32
  rw [h1, h2, gf32_cube_27, gf32_cube_17]
  linear_combination (gf32Root + gf32Root ^ 4) * two_eq_zero_gf32

/-- **Counterexample to Eq. (12) of `arXiv:2310.02924`**: on `𝔽₃₂` with bijective cipher
`E(x) = x³`, `δ = 1`, `θ = α = β = c₅ = 0`, `f_a(0 ⊕ 13δ) ≠ f_a(0)`. -/
theorem counterexample_otrPaperFa_period_13 :
    otrPaperFa cubicPermGF32 gf32Root 1 0 0 0 0 (0 + (gfMask gf32Root 13 1 + 0)) ≠
      otrPaperFa cubicPermGF32 gf32Root 1 0 0 0 0 0 := by
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  rw [otrPaperFa_eq, otrPaperFa_eq]
  intro heq
  have harg := cubicPermGF32.injective heq
  simp only [zero_add, add_zero, cubicPermGF32_apply] at harg
  have h5_13 : gfMask gf32Root 5 1 + gfMask gf32Root 13 1 = gfMask gf32Root 8 1 := by
    rw [gfMask_add]; rfl
  have h9_13 : gfMask gf32Root 9 1 + gfMask gf32Root 13 1 = gfMask gf32Root 4 1 := by
    rw [gfMask_add]; rfl
  have hcancel :
      (gfMask gf32Root 4 1 + (gfMask gf32Root 5 1 + gfMask gf32Root 13 1) ^ 3) ^ 3 +
        (gfMask gf32Root 8 1 + (gfMask gf32Root 9 1 + gfMask gf32Root 13 1) ^ 3) ^ 3 =
      (gfMask gf32Root 4 1 + (gfMask gf32Root 5 1) ^ 3) ^ 3 +
        (gfMask gf32Root 8 1 + (gfMask gf32Root 9 1) ^ 3) ^ 3 := by
    linear_combination harg
  rw [h5_13, h9_13, gf32_base_inner_sum] at hcancel
  simp only [gfMask_one_right] at hcancel
  rw [gf32_cube_8, gf32_cube_4] at hcancel
  simp only [gfCoeff_four, gfCoeff_eight, gfCoeff_twenty_six, gfCoeff_ten] at hcancel
  have hu : gf32Root ^ 2 + (gf32Root + gf32Root ^ 3 + gf32Root ^ 4) =
      gf32Root + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4 := by ring
  have hv : gf32Root ^ 3 + (gf32Root + gf32Root ^ 3) = gf32Root := by
    linear_combination gf32Root ^ 3 * two_eq_zero_gf32
  rw [hu, hv, gf32_cube_30] at hcancel
  have h25 : 1 + gf32Root ^ 4 + gf32Root ^ 3 = gfCoeff gf32Root 25 := by
    have h25' : gfCoeff gf32Root 25 = 1 + gf32Root ^ 3 + gf32Root ^ 4 := by
      rw [gfCoeff_eq_of_ne_zero gf32Root (by omega),
        show (if 25 % 2 = 1 then (1 : AdjoinRoot gf32Poly) else 0) = 1 by simp,
        show (25 / 2 : ℕ) = 12 from rfl, gfCoeff_twelve]
      ring
    rw [h25']; ring
  rw [h25, ← gfCoeff_one gf32Root] at hcancel
  exact gfCoeff_adjoinRoot_ne irreducible_gf32Poly (by omega : 25 ≠ 1) (by simp) (by simp) hcancel

/-- **Counterexample showing `f_a` also fails period `12δ ⊕ θ` when `α ⊕ β ≠ 12δ`**: even after
replacing `13δ` with `12δ`, keeping `C[2] = α, C[4] = β` fixed breaks Eq. (12) unless
`α ⊕ β = 12δ`. -/
theorem counterexample_otrPaperFa_period_12 :
    otrPaperFa cubicPermGF32 gf32Root 1 0 0 0 0 (0 + (gfMask gf32Root 12 1 + 0)) ≠
      otrPaperFa cubicPermGF32 gf32Root 1 0 0 0 0 0 := by
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  rw [otrPaperFa_eq, otrPaperFa_eq]
  intro heq
  have harg := cubicPermGF32.injective heq
  simp only [zero_add, add_zero, cubicPermGF32_apply] at harg
  have h5_12 : gfMask gf32Root 5 1 + gfMask gf32Root 12 1 = gfMask gf32Root 9 1 := by
    rw [gfMask_add]; rfl
  have h9_12 : gfMask gf32Root 9 1 + gfMask gf32Root 12 1 = gfMask gf32Root 5 1 := by
    rw [gfMask_add]; rfl
  have hcancel :
      (gfMask gf32Root 4 1 + (gfMask gf32Root 5 1 + gfMask gf32Root 12 1) ^ 3) ^ 3 +
        (gfMask gf32Root 8 1 + (gfMask gf32Root 9 1 + gfMask gf32Root 12 1) ^ 3) ^ 3 =
      (gfMask gf32Root 4 1 + (gfMask gf32Root 5 1) ^ 3) ^ 3 +
        (gfMask gf32Root 8 1 + (gfMask gf32Root 9 1) ^ 3) ^ 3 := by
    linear_combination harg
  rw [h5_12, h9_12, gf32_base_inner_sum] at hcancel
  simp only [gfMask_one_right, gf32_cube_9, gf32_cube_5, gfCoeff_four, gfCoeff_eight] at hcancel
  have hu : gf32Root ^ 2 + (1 + gf32Root ^ 3 + gf32Root ^ 4) =
      1 + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4 := by ring
  have hv : gf32Root ^ 3 + (1 + gf32Root + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4) =
      1 + gf32Root + gf32Root ^ 2 + gf32Root ^ 4 := by
    linear_combination gf32Root ^ 3 * two_eq_zero_gf32
  rw [hu, hv, gf32_cube_29, gf32_cube_23] at hcancel
  have h28 : (1 + gf32Root + gf32Root ^ 2) + (1 + gf32Root + gf32Root ^ 3 + gf32Root ^ 4) =
      gfCoeff gf32Root 28 := by
    have h28' : gfCoeff gf32Root 28 = gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4 := by
      rw [gfCoeff_eq_of_ne_zero gf32Root (by omega),
        show (if 28 % 2 = 1 then (1 : AdjoinRoot gf32Poly) else 0) = 0 by simp,
        show (28 / 2 : ℕ) = 14 from rfl, zero_add, gfCoeff_fourteen]
      ring
    rw [h28']
    linear_combination (1 + gf32Root) * two_eq_zero_gf32
  rw [h28, ← gfCoeff_one gf32Root] at hcancel
  exact gfCoeff_adjoinRoot_ne irreducible_gf32Poly (by omega : 28 ≠ 1) (by simp) (by simp) hcancel

/-- **Counterexample to Eq. (13)–(15) on actual `Tag_OTR`**: setting `C[1] = χ = 0, C[3] = ϖ = 0`
yields distinct constants `E(5δ) ≠ E(9δ)`, so actual `Tag_OTR` fails period `12δ ⊕ τ`. -/
theorem counterexample_otrPaperFbActual_period_12 :
    otrPaperFbActual cubicPermGF32 gf32Root 1 0 0 0 0 (0 + (gfMask gf32Root 12 1 + 0)) ≠
      otrPaperFbActual cubicPermGF32 gf32Root 1 0 0 0 0 0 := by
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  unfold otrPaperFbActual
  rw [otrTagFromCipher_five, otrTagFromCipher_five]
  intro heq
  have harg := cubicPermGF32.injective heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add, add_zero,
    cubicPermGF32_apply] at harg
  have h4_12 : gfMask gf32Root 4 1 + (gfMask gf32Root 5 1) ^ 3 + gfMask gf32Root 12 1 =
      gfMask gf32Root 8 1 + (gfMask gf32Root 5 1) ^ 3 := by
    calc gfMask gf32Root 4 1 + (gfMask gf32Root 5 1) ^ 3 + gfMask gf32Root 12 1
        = (gfMask gf32Root 4 1 + gfMask gf32Root 12 1) + (gfMask gf32Root 5 1) ^ 3 := by ring
      _ = gfMask gf32Root 8 1 + (gfMask gf32Root 5 1) ^ 3 := by rw [gfMask_add]; rfl
  have h8_12 : gfMask gf32Root 8 1 + (gfMask gf32Root 9 1) ^ 3 + gfMask gf32Root 12 1 =
      gfMask gf32Root 4 1 + (gfMask gf32Root 9 1) ^ 3 := by
    calc gfMask gf32Root 8 1 + (gfMask gf32Root 9 1) ^ 3 + gfMask gf32Root 12 1
        = (gfMask gf32Root 8 1 + gfMask gf32Root 12 1) + (gfMask gf32Root 9 1) ^ 3 := by ring
      _ = gfMask gf32Root 4 1 + (gfMask gf32Root 9 1) ^ 3 := by rw [gfMask_add]; rfl
  have hcancel :
      (gfMask gf32Root 8 1 + (gfMask gf32Root 5 1) ^ 3) ^ 3 +
        (gfMask gf32Root 4 1 + (gfMask gf32Root 9 1) ^ 3) ^ 3 =
      (gfMask gf32Root 4 1 + (gfMask gf32Root 5 1) ^ 3) ^ 3 +
        (gfMask gf32Root 8 1 + (gfMask gf32Root 9 1) ^ 3) ^ 3 := by
    rw [h4_12, h8_12] at harg
    linear_combination harg
  rw [gf32_base_inner_sum] at hcancel
  simp only [gfMask_one_right, gf32_cube_5, gf32_cube_9, gfCoeff_four, gfCoeff_eight] at hcancel
  have hu : gf32Root ^ 3 + (1 + gf32Root + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4) =
      1 + gf32Root + gf32Root ^ 2 + gf32Root ^ 4 := by
    linear_combination gf32Root ^ 3 * two_eq_zero_gf32
  have hv : gf32Root ^ 2 + (1 + gf32Root ^ 3 + gf32Root ^ 4) =
      1 + gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4 := by ring
  rw [hu, hv, gf32_cube_23, gf32_cube_29] at hcancel
  have h28 : (1 + gf32Root + gf32Root ^ 3 + gf32Root ^ 4) + (1 + gf32Root + gf32Root ^ 2) =
      gfCoeff gf32Root 28 := by
    have h28' : gfCoeff gf32Root 28 = gf32Root ^ 2 + gf32Root ^ 3 + gf32Root ^ 4 := by
      rw [gfCoeff_eq_of_ne_zero gf32Root (by omega),
        show (if 28 % 2 = 1 then (1 : AdjoinRoot gf32Poly) else 0) = 0 by simp,
        show (28 / 2 : ℕ) = 14 from rfl, zero_add, gfCoeff_fourteen]
      ring
    rw [h28']
    linear_combination (1 + gf32Root) * two_eq_zero_gf32
  rw [h28, ← gfCoeff_one gf32Root] at hcancel
  exact gfCoeff_adjoinRoot_ne irreducible_gf32Poly (by omega : 28 ≠ 1) (by simp) (by simp) hcancel

/-- Helper: inner sum for the paper's `13δ` forgery `(13δ, 12δ, 13δ, 12δ)` equals
`gfCoeff gf32Root 19`, which differs from the base sum `1 = gfCoeff gf32Root 1`. -/
private theorem gf32_paper_forge_inner_ne :
    (gfMask gf32Root 4 1 + (gfMask gf32Root 5 1 + gfMask gf32Root 13 1) ^ 3 +
      gfMask gf32Root 12 1) ^ 3 +
    (gfMask gf32Root 8 1 + (gfMask gf32Root 9 1 + gfMask gf32Root 13 1) ^ 3 +
      gfMask gf32Root 12 1) ^ 3 ≠
    (gfMask gf32Root 4 1 + (gfMask gf32Root 5 1) ^ 3) ^ 3 +
      (gfMask gf32Root 8 1 + (gfMask gf32Root 9 1) ^ 3) ^ 3 := by
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  intro heq
  rw [gf32_base_inner_sum] at heq
  have h5_13 : gfMask gf32Root 5 1 + gfMask gf32Root 13 1 = gfMask gf32Root 8 1 := by
    rw [gfMask_add]; rfl
  have h9_13 : gfMask gf32Root 9 1 + gfMask gf32Root 13 1 = gfMask gf32Root 4 1 := by
    rw [gfMask_add]; rfl
  have h4_12 : gfMask gf32Root 4 1 + (gfMask gf32Root 8 1) ^ 3 + gfMask gf32Root 12 1 =
      gfMask gf32Root 8 1 + (gfMask gf32Root 8 1) ^ 3 := by
    calc gfMask gf32Root 4 1 + (gfMask gf32Root 8 1) ^ 3 + gfMask gf32Root 12 1
        = (gfMask gf32Root 4 1 + gfMask gf32Root 12 1) + (gfMask gf32Root 8 1) ^ 3 := by ring
      _ = gfMask gf32Root 8 1 + (gfMask gf32Root 8 1) ^ 3 := by rw [gfMask_add]; rfl
  have h8_12 : gfMask gf32Root 8 1 + (gfMask gf32Root 4 1) ^ 3 + gfMask gf32Root 12 1 =
      gfMask gf32Root 4 1 + (gfMask gf32Root 4 1) ^ 3 := by
    calc gfMask gf32Root 8 1 + (gfMask gf32Root 4 1) ^ 3 + gfMask gf32Root 12 1
        = (gfMask gf32Root 8 1 + gfMask gf32Root 12 1) + (gfMask gf32Root 4 1) ^ 3 := by ring
      _ = gfMask gf32Root 4 1 + (gfMask gf32Root 4 1) ^ 3 := by rw [gfMask_add]; rfl
  rw [h5_13, h9_13, h4_12, h8_12] at heq
  simp only [gfMask_one_right] at heq
  rw [gf32_cube_8, gf32_cube_4] at heq
  simp only [gfCoeff_four, gfCoeff_eight, gfCoeff_twenty_six, gfCoeff_ten] at heq
  have hu : gf32Root ^ 3 + (gf32Root + gf32Root ^ 3 + gf32Root ^ 4) =
      gf32Root + gf32Root ^ 4 := by
    linear_combination gf32Root ^ 3 * two_eq_zero_gf32
  have hv : gf32Root ^ 2 + (gf32Root + gf32Root ^ 3) = gfCoeff gf32Root 14 := by
    rw [gfCoeff_fourteen]; ring
  rw [hu, hv, gf32_cube_18, gf32_cube_14, gfCoeff_five] at heq
  have h19 : (gf32Root + gf32Root ^ 2 + gf32Root ^ 4) + (1 + gf32Root ^ 2) =
      gfCoeff gf32Root 19 := by
    have h19' : gfCoeff gf32Root 19 = 1 + gf32Root + gf32Root ^ 4 := by
      rw [gfCoeff_eq_of_ne_zero gf32Root (by omega),
        show (if 19 % 2 = 1 then (1 : AdjoinRoot gf32Poly) else 0) = 1 by simp,
        show (19 / 2 : ℕ) = 9 from rfl, gfCoeff_nine]
      ring
    rw [h19']
    linear_combination gf32Root ^ 2 * two_eq_zero_gf32
  rw [h19, ← gfCoeff_one gf32Root] at heq
  exact gfCoeff_adjoinRoot_ne irreducible_gf32Poly (by omega : 19 ≠ 1) (by simp) (by simp) heq

/-- **Counterexample to the paper's `d > 4` forgery formula (`main.tex` line 224)**: on `𝔽₃₂` with
`E(x) = x³`, `δ = 1`, `C = 0`, the `13δ` candidate `otrPaperForgeGt4` produces a different tag. -/
theorem counterexample_otrPaperForgeGt4 :
    otrTagFromCipher cubicPermGF32 gf32Root 1
        (otrPaperForgeGt4 gf32Root 1 (by omega) (0 : Fin 5 → _)) ≠
      otrTagFromCipher cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) := by
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  rw [otrTagFromCipher_five, otrTagFromCipher_five]
  intro heq
  have harg := cubicPermGF32.injective heq
  apply gf32_paper_forge_inner_ne
  have hf0 : otrPaperForgeGt4 gf32Root 1 (by omega) (0 : Fin 5 → _) 0 =
      gfMask gf32Root 13 1 := by
    simp [otrPaperForgeGt4]
  have hf1 : otrPaperForgeGt4 gf32Root 1 (by omega) (0 : Fin 5 → _) 1 =
      gfMask gf32Root 12 1 := by
    simp [otrPaperForgeGt4]
  have hf2 : otrPaperForgeGt4 gf32Root 1 (by omega) (0 : Fin 5 → _) 2 =
      gfMask gf32Root 13 1 := by
    simp [otrPaperForgeGt4]
  have hf3 : otrPaperForgeGt4 gf32Root 1 (by omega) (0 : Fin 5 → _) 3 =
      gfMask gf32Root 12 1 := by
    simp [otrPaperForgeGt4]
  have hf4 : otrPaperForgeGt4 gf32Root 1 (by omega) (0 : Fin 5 → _) 4 = 0 := by
    simp [otrPaperForgeGt4]
  rw [hf0, hf1, hf2, hf3, hf4] at harg
  simp only [Pi.zero_apply, add_zero, cubicPermGF32_apply] at harg
  linear_combination harg - gfMask gf32Root 13 1 * two_eq_zero_gf32

/-- **Counterexample to the paper's `d = 4` forgery formula (`main.tex` line 234)**: on `𝔽₃₂` with
`E(x) = x³`, `δ = 1`, `C = 0`, the `13δ` candidate `otrPaperForgeFour` produces a different tag. -/
theorem counterexample_otrPaperForgeFour :
    otrTagFromCipher cubicPermGF32 gf32Root 1 (otrPaperForgeFour gf32Root 1 (0 : Fin 4 → _)) ≠
      otrTagFromCipher cubicPermGF32 gf32Root 1 (0 : Fin 4 → _) := by
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  rw [otrTagFromCipher_four, otrTagFromCipher_four]
  intro heq
  have harg := cubicPermGF32.injective heq
  apply gf32_paper_forge_inner_ne
  have hf0 : otrPaperForgeFour gf32Root 1 (0 : Fin 4 → _) 0 = gfMask gf32Root 13 1 + 0 := rfl
  have hf1 : otrPaperForgeFour gf32Root 1 (0 : Fin 4 → _) 1 = gfMask gf32Root 12 1 + 0 := rfl
  have hf2 : otrPaperForgeFour gf32Root 1 (0 : Fin 4 → _) 2 = gfMask gf32Root 12 1 + 0 := rfl
  have hf3 : otrPaperForgeFour gf32Root 1 (0 : Fin 4 → _) 3 = gfMask gf32Root 13 1 + 0 := rfl
  rw [hf0, hf1, hf2, hf3] at harg
  simp only [Pi.zero_apply, add_zero, cubicPermGF32_apply] at harg
  linear_combination harg - gfMask gf32Root 13 1 * two_eq_zero_gf32

end Section3Counterexamples

/-! ### End-to-end quantum forgery attacks (Section 3 + Section 5) & non-vacuity witness -/

section QuantumOTRAttack

/-- **End-to-end Quantum Forgery Attack 1 on OTR (`d > 4`)**: given an additive encoding
`e : BitString n ≃+ K` of a characteristic-2 ring `K`, a ciphertext `C : Fin d → K` (`d > 4`),
and offsets `θ, γ` such that `s := e.symm (12δ ⊕ θ) ≠ 0` and the single-query repaired Simon
function `f_bit := e.symm ∘ otrSimonFunGt4 E α δ C θ γ ∘ e` satisfies the Shi et al. (2019)
unwanted-collision bound `collisionRate f_bit t ≤ 0.2908` off `{0, s}`:

1. `c * n` rounds of `Cslib.Quantum.simonAlg` recover `s` with probability at least
   `shiSuccessProb n c` (and at least `1 - 2^(-n)` when `c ≥ 4`).
2. Decoding `m₁₂ := e s ⊕ θ` recovers the exact secret mask `12δ`.
3. `C' := otrForgeGt4FromMask m₁₂ hd C` is a valid ciphertext forgery with the exact same OTR tag
   as `C`, and `C' ≠ C` whenever `C[1] ⊕ C[3] ≠ 12δ ∨ C[2] ⊕ C[4] ≠ 12δ`. -/
theorem otr_quantum_forgery_attack_gt4 {N n d c : ℕ} {K : Type*} [CommRing K] [CharP K 2]
    (e : BitString n ≃+ K) (E_idx : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    (E : K → K) (α δ : K) (hd : 4 < d) (C : Fin d → K) (θ γ : K)
    (hs : e.symm (gfMask α 12 δ + θ) ≠ 0)
    (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ e.symm (gfMask α 12 δ + θ) →
      collisionRate (fun x => e.symm (otrSimonFunGt4 E α δ C θ γ (e x))) t ≤ (0.2908 : ℝ))
    (hc : 4 ≤ c)
    (hne : C ⟨0, by omega⟩ + C ⟨2, by omega⟩ ≠ gfMask α 12 δ ∨
      C ⟨1, by omega⟩ + C ⟨3, by omega⟩ ≠ gfMask α 12 δ) :
    let f_bit : BitString n → BitString n :=
      fun x => e.symm (otrSimonFunGt4 E α δ C θ γ (e x))
    let s : BitString n := e.symm (gfMask α 12 δ + θ)
    let m₁₂ : K := e s + θ
    let C' : Fin d → K := otrForgeGt4FromMask m₁₂ hd C
    1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ shiSuccessProb n c ∧
    shiSuccessProb n c ≤
      measureProb (run (simonAlg (c * n) E_idx i₀) (simonInit i₀) (simonInput E_idx f_bit)
        (c * n * n)) (simonFound (c * n) s) ∧
    m₁₂ = gfMask α 12 δ ∧
    otrTagFromCipher E α δ C' = otrTagFromCipher E α δ C ∧
    C' ≠ C := by
  have hper : IsPeriodic (fun x => e.symm (otrSimonFunGt4 E α δ C θ γ (e x)))
      (e.symm (gfMask α 12 δ + θ)) := by
    intro x
    dsimp only
    rw [map_add, e.apply_symm_apply, otrSimonFunGt4_periodic E α δ hd]
  have hm12 : e (e.symm (gfMask α 12 δ + θ)) + θ = gfMask α 12 δ := by
    rw [e.apply_symm_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨one_sub_two_pow_neg_le_shiSuccessProb hc n,
    shiSuccessProb_le_measureProb_simonFound E_idx i₀ hs hper hcoll c, hm12, ?_, ?_⟩
  · rw [hm12]
    exact otrTagFromCipher_otrForgeGt4 E α δ hd C
  · rw [hm12]
    exact otrForgeGt4_ne α δ hd C hne

/-- **End-to-end Quantum Forgery Attack 1 on OTR (`d = 4`)**: same guarantees as
`otr_quantum_forgery_attack_gt4` for 4-block ciphertexts using `otrSimonFunFour` and
`otrForgeFourFromMask`. -/
theorem otr_quantum_forgery_attack_four {N n c : ℕ} {K : Type*} [CommRing K] [CharP K 2]
    (e : BitString n ≃+ K) (E_idx : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    (E : K → K) (α δ : K) (C : Fin 4 → K) (θ γ : K)
    (hs : e.symm (gfMask α 12 δ + θ) ≠ 0)
    (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ e.symm (gfMask α 12 δ + θ) →
      collisionRate (fun x => e.symm (otrSimonFunFour E α δ θ γ (e x))) t ≤ (0.2908 : ℝ))
    (hc : 4 ≤ c)
    (hne : C 0 + C 3 ≠ gfMask α 12 δ ∨ C 1 + C 2 ≠ gfMask α 12 δ) :
    let f_bit : BitString n → BitString n :=
      fun x => e.symm (otrSimonFunFour E α δ θ γ (e x))
    let s : BitString n := e.symm (gfMask α 12 δ + θ)
    let m₁₂ : K := e s + θ
    let C' : Fin 4 → K := otrForgeFourFromMask m₁₂ C
    1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ shiSuccessProb n c ∧
    shiSuccessProb n c ≤
      measureProb (run (simonAlg (c * n) E_idx i₀) (simonInit i₀) (simonInput E_idx f_bit)
        (c * n * n)) (simonFound (c * n) s) ∧
    m₁₂ = gfMask α 12 δ ∧
    otrTagFromCipher E α δ C' = otrTagFromCipher E α δ C ∧
    C' ≠ C := by
  have hper : IsPeriodic (fun x => e.symm (otrSimonFunFour E α δ θ γ (e x)))
      (e.symm (gfMask α 12 δ + θ)) := by
    intro x
    dsimp only
    rw [map_add, e.apply_symm_apply, otrSimonFunFour_periodic]
  have hm12 : e (e.symm (gfMask α 12 δ + θ)) + θ = gfMask α 12 δ := by
    rw [e.apply_symm_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨one_sub_two_pow_neg_le_shiSuccessProb hc n,
    shiSuccessProb_le_measureProb_simonFound E_idx i₀ hs hper hcoll c, hm12, ?_, ?_⟩
  · rw [hm12]
    exact otrTagFromCipher_otrForgeFour E α δ C
  · rw [hm12]
    exact otrForgeFour_ne α δ C hne

/-! ### Algebraic degree-4 collision bound for cubic cipher & concrete `𝔽₃₂` non-vacuity witness -/

/-- Purely algebraic differential bound for the coupled cubic OTR function: over ANY field `K` of
characteristic 2, for `u(x) = (x + a)^3 + x + b` and `g(x) = u(x)^3 + u(x + s)^3` with `s ≠ 0`,
for every shift `t ∉ {0, s}` the difference `g(x + t) + g(x)` is a nonzero degree-4 polynomial in
`x` with leading coefficient `s * t * (t + s) ≠ 0`, hence has at most `4` roots in `K`. -/
theorem card_cubic_otr_collisions_le_four {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (a b s t : K) (hs : s ≠ 0) (ht0 : t ≠ 0) (hts : t ≠ s) :
    #(univ.filter fun x : K =>
        (((x + t + a) ^ 3 + (x + t) + b) ^ 3 + ((x + t + s + a) ^ 3 + (x + t + s) + b) ^ 3) =
        (((x + a) ^ 3 + x + b) ^ 3 + ((x + s + a) ^ 3 + (x + s) + b) ^ 3)) ≤ 4 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  let uP (z : K) : K := (z + a) ^ 3 + z + b
  let gP (z : K) : K := uP z ^ 3 + uP (z + s) ^ 3
  let c₄ : K := s * t * (t + s)
  let c₂ : K := s * t * (t ^ 3 + s ^ 3)
  let c₁ : K := s ^ 2 * t ^ 2 * (t ^ 2 + s ^ 2)
  let c₀ : K := gP t + gP 0
  let P : Polynomial K :=
    Polynomial.C c₄ * Polynomial.X ^ 4 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hc4_ne : c₄ ≠ 0 := by
    have hts' : t + s ≠ 0 := by
      intro h
      apply hts
      calc t = t + (s + s) := by rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (t + s) + s := by ring
        _ = s := by rw [h, zero_add]
    exact mul_ne_zero (mul_ne_zero hs ht0) hts'
  have hdeg : P.natDegree = 4 := by
    have hlo : (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
        Polynomial.C c₀).natDegree < (Polynomial.C c₄ * Polynomial.X ^ 4).natDegree := by
      rw [Polynomial.natDegree_C_mul_X_pow 4 c₄ hc4_ne]
      have h1 : (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X).natDegree ≤
          2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_C_mul_X_pow_le c₂ 2
        · simpa using (Polynomial.natDegree_C_mul_X_pow_le c₁ 1).trans (by omega)
      have h2' : (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
          Polynomial.C c₀).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by simp))
      omega
    have hPeq : P = Polynomial.C c₄ * Polynomial.X ^ 4 +
        (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
          Polynomial.C c₀) := by
      dsimp only [P]; ring
    rw [hPeq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlo,
      Polynomial.natDegree_C_mul_X_pow 4 c₄ hc4_ne]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have heval : ∀ x : K, Polynomial.eval x P = gP (x + t) + gP x := by
    intro x
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hsq : ∀ p q : K, (p + q) ^ 2 = p ^ 2 + q ^ 2 := fun p q => by
      linear_combination p * q * h2
    have hcb : ∀ p q : K, (p + q) ^ 3 = p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3 := fun p q => by
      linear_combination (p ^ 2 * q + p * q ^ 2) * h2
    let D : K := s ^ 3 + a * s ^ 2 + (a ^ 2 + 1) * s
    let dF (z : K) : K := s * z ^ 2 + s ^ 2 * z + D
    let Dt : K := t ^ 3 + a * t ^ 2 + (a ^ 2 + 1) * t
    let eF (z : K) : K := t * z ^ 2 + t ^ 2 * z + Dt
    have hdu : ∀ z : K, uP (z + s) = uP z + dF z := by
      intro z
      dsimp only [uP, dF, D]
      rw [show z + s + a = (z + a) + s by ring, hcb (z + a) s, hsq z a]
      ring
    have hg_red : ∀ z : K, gP z = uP z ^ 2 * dF z + uP z * dF z ^ 2 + dF z ^ 3 := by
      intro z
      dsimp only [gP]
      rw [hdu z, hcb (uP z)]
      linear_combination (uP z ^ 3) * h2
    have hdF_add : ∀ z : K, dF (z + t) = dF z + c₄ := by
      intro z
      dsimp only [dF, c₄]
      rw [hsq z t]
      ring
    have huP_add : ∀ z : K, uP (z + t) = uP z + eF z := by
      intro z
      dsimp only [uP, eF, Dt]
      rw [show z + t + a = (z + a) + t by ring, hcb (z + a) t, hsq z a]
      ring
    have huP0 : uP x = x ^ 3 + a * x ^ 2 + (a ^ 2 + 1) * x + uP 0 := by
      dsimp only [uP]
      rw [hcb x a]
      ring
    have hstep : ∀ z : K, gP (z + t) + gP z =
        (uP z ^ 2 * c₄ + eF z ^ 2 * dF z + eF z ^ 2 * c₄) +
        (uP z * c₄ ^ 2 + eF z * dF z ^ 2 + eF z * c₄ ^ 2) +
        (dF z ^ 2 * c₄ + dF z * c₄ ^ 2 + c₄ ^ 3) := by
      intro z
      rw [hg_red (z + t), hg_red z, hdF_add z, huP_add z, hsq (uP z) (eF z), hsq (dF z) c₄,
        hcb (dF z) c₄]
      linear_combination ((uP z) ^ 2 * dF z + uP z * (dF z) ^ 2 + (dF z) ^ 3) * h2
    have hdiff0 : (gP (x + t) + gP x) + (gP t + gP 0) =
        c₄ * x ^ 4 + c₂ * x ^ 2 + c₁ * x := by
      have hx := hstep x
      have h0 := hstep 0
      rw [zero_add] at h0
      rw [hx, h0]
      have huP_sq : uP x ^ 2 + uP 0 ^ 2 =
          x ^ 6 + a ^ 2 * x ^ 4 + (a ^ 4 + 1) * x ^ 2 := by
        have hx2 : uP x ^ 2 = x ^ 6 + a ^ 2 * x ^ 4 + (a ^ 4 + 1) * x ^ 2 + uP 0 ^ 2 := by
          rw [huP0, hsq, hsq, hsq, mul_pow (a ^ 2 + 1) x, hsq (a ^ 2) 1]
          ring
        rw [hx2]
        linear_combination (uP 0 ^ 2) * h2
      have heF_add : eF x = eF 0 + (t * x ^ 2 + t ^ 2 * x) := by
        dsimp only [eF]; ring
      have hdF_x : dF x = dF 0 + (s * x ^ 2 + s ^ 2 * x) := by
        dsimp only [dF]; ring
      have heF_sq : eF x ^ 2 = eF 0 ^ 2 + t ^ 2 * x ^ 4 + t ^ 4 * x ^ 2 := by
        rw [heF_add, hsq (eF 0), hsq (t * x ^ 2)]; ring
      have hdF_sq : dF x ^ 2 = dF 0 ^ 2 + s ^ 2 * x ^ 4 + s ^ 4 * x ^ 2 := by
        rw [hdF_x, hsq (dF 0), hsq (s * x ^ 2)]; ring
      rw [heF_sq, hdF_sq, heF_add, hdF_x]
      have hc2_eq : c₂ = s * t ^ 4 + s ^ 4 * t := by dsimp only [c₂]; ring
      have hc1_eq : c₁ = s ^ 2 * t ^ 4 + s ^ 4 * t ^ 2 := by dsimp only [c₁]; ring
      have hc4_eq : c₄ = s * t ^ 2 + s ^ 2 * t := by dsimp only [c₄]; ring
      have hsq_c4 : c₄ ^ 2 = s ^ 2 * t ^ 4 + s ^ 4 * t ^ 2 := by
        rw [hc4_eq, hsq]; ring
      have hD : dF 0 = s ^ 3 + a * s ^ 2 + (a ^ 2 + 1) * s := by dsimp only [dF, D]; ring
      have hDt : eF 0 = t ^ 3 + a * t ^ 2 + (a ^ 2 + 1) * t := by dsimp only [eF, Dt]; ring
      have hDsq : dF 0 ^ 2 = s ^ 6 + a ^ 2 * s ^ 4 + (a ^ 4 + 1) * s ^ 2 := by
        rw [hD, hsq, hsq, mul_pow (a ^ 2 + 1) s, hsq (a ^ 2) 1]; ring
      have hDtsq : eF 0 ^ 2 = t ^ 6 + a ^ 2 * t ^ 4 + (a ^ 4 + 1) * t ^ 2 := by
        rw [hDt, hsq, hsq, mul_pow (a ^ 2 + 1) t, hsq (a ^ 2) 1]; ring
      have huP_diff : uP x + uP 0 = x ^ 3 + a * x ^ 2 + (a ^ 2 + 1) * x := by
        rw [huP0]; linear_combination (uP 0) * h2
      have hcomb :
          (uP x ^ 2 * c₄ + (eF 0 ^ 2 + t ^ 2 * x ^ 4 + t ^ 4 * x ^ 2) *
              (dF 0 + (s * x ^ 2 + s ^ 2 * x)) +
            (eF 0 ^ 2 + t ^ 2 * x ^ 4 + t ^ 4 * x ^ 2) * c₄) +
          (uP x * c₄ ^ 2 + (eF 0 + (t * x ^ 2 + t ^ 2 * x)) *
              (dF 0 ^ 2 + s ^ 2 * x ^ 4 + s ^ 4 * x ^ 2) +
            (eF 0 + (t * x ^ 2 + t ^ 2 * x)) * c₄ ^ 2) +
          ((dF 0 ^ 2 + s ^ 2 * x ^ 4 + s ^ 4 * x ^ 2) * c₄ +
            (dF 0 + (s * x ^ 2 + s ^ 2 * x)) * c₄ ^ 2 + c₄ ^ 3) +
          ((uP 0 ^ 2 * c₄ + eF 0 ^ 2 * dF 0 + eF 0 ^ 2 * c₄) +
            (uP 0 * c₄ ^ 2 + eF 0 * dF 0 ^ 2 + eF 0 * c₄ ^ 2) +
            (dF 0 ^ 2 * c₄ + dF 0 * c₄ ^ 2 + c₄ ^ 3)) =
          (uP x ^ 2 + uP 0 ^ 2) * c₄ + (uP x + uP 0) * c₄ ^ 2 +
            (t ^ 2 * x ^ 4 + t ^ 4 * x ^ 2) * (dF 0 + c₄) +
            (eF 0 ^ 2 + t ^ 2 * x ^ 4 + t ^ 4 * x ^ 2) * (s * x ^ 2 + s ^ 2 * x) +
            (t * x ^ 2 + t ^ 2 * x) * (dF 0 ^ 2 + c₄ ^ 2) +
            (eF 0 + (t * x ^ 2 + t ^ 2 * x)) * (s ^ 2 * x ^ 4 + s ^ 4 * x ^ 2) +
            (s ^ 2 * x ^ 4 + s ^ 4 * x ^ 2) * c₄ +
            (s * x ^ 2 + s ^ 2 * x) * c₄ ^ 2 := by
        linear_combination (eF 0 ^ 2 * dF 0 + eF 0 ^ 2 * c₄ + eF 0 * dF 0 ^ 2 + eF 0 * c₄ ^ 2 +
          dF 0 ^ 2 * c₄ + dF 0 * c₄ ^ 2 + c₄ ^ 3) * h2
      rw [hcomb, huP_sq, huP_diff, hDsq, hDtsq, hD, hDt, hsq_c4, hc4_eq, hc2_eq, hc1_eq]
      linear_combination
        (s * t ^ 2 * x ^ 2 + s * t ^ 2 * x ^ 6 + s * t ^ 4 * x ^ 4 + s * t ^ 6 * x ^ 2 +
          s ^ 2 * t * x ^ 2 + s ^ 2 * t * x ^ 6 + s ^ 2 * t ^ 2 * x + s ^ 2 * t ^ 2 * x ^ 5 +
          s ^ 2 * t ^ 3 * x ^ 4 + s ^ 2 * t ^ 4 * x ^ 3 + s ^ 2 * t ^ 5 * x ^ 2 +
          s ^ 2 * t ^ 6 * x + s ^ 3 * t ^ 2 * x ^ 4 + s ^ 3 * t ^ 4 * x ^ 2 +
          s ^ 4 * t * x ^ 4 + s ^ 4 * t ^ 2 * x ^ 3 + s ^ 4 * t ^ 3 * x ^ 2 +
          s ^ 4 * t ^ 4 * x + s ^ 5 * t ^ 2 * x ^ 2 + s ^ 6 * t * x ^ 2 +
          s ^ 6 * t ^ 2 * x + a * s ^ 2 * t ^ 2 * x ^ 4 + a * s ^ 2 * t ^ 4 * x ^ 2 +
          a * s ^ 4 * t ^ 2 * x ^ 2 + a ^ 2 * s * t ^ 2 * x ^ 4 + a ^ 2 * s * t ^ 4 * x ^ 2 +
          a ^ 2 * s ^ 2 * t * x ^ 4 + a ^ 2 * s ^ 2 * t ^ 4 * x + a ^ 2 * s ^ 4 * t * x ^ 2 +
          a ^ 2 * s ^ 4 * t ^ 2 * x + a ^ 4 * s * t ^ 2 * x ^ 2 + a ^ 4 * s ^ 2 * t * x ^ 2 +
          a ^ 4 * s ^ 2 * t ^ 2 * x) * h2
    calc c₄ * x ^ 4 + c₂ * x ^ 2 + c₁ * x + c₀
        = ((gP (x + t) + gP x) + (gP t + gP 0)) + (gP t + gP 0) := by
          dsimp only [c₀]; rw [hdiff0]
      _ = gP (x + t) + gP x := by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hsub : (univ.filter fun x : K =>
        (((x + t + a) ^ 3 + (x + t) + b) ^ 3 + ((x + t + s + a) ^ 3 + (x + t + s) + b) ^ 3) =
        (((x + a) ^ 3 + x + b) ^ 3 + ((x + s + a) ^ 3 + (x + s) + b) ^ 3)) ⊆
      P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, heval x]
    have hEq := (mem_filter.mp hx).2
    dsimp only [gP, uP]
    rw [hEq, CharTwo.add_self_eq_zero]
  calc #(univ.filter fun x : K =>
          (((x + t + a) ^ 3 + (x + t) + b) ^ 3 + ((x + t + s + a) ^ 3 + (x + t + s) + b) ^ 3) =
          (((x + a) ^ 3 + x + b) ^ 3 + ((x + s + a) ^ 3 + (x + s) + b) ^ 3))
      ≤ #P.roots.toFinset := card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 4 := hdeg

/-- **Joint intended-domain non-vacuity witness for Quantum Forgery Attack 1 (`d = 5 > 4`)**:
instantiates `otr_quantum_forgery_attack_gt4` on the genuine finite field `𝔽₃₂` (`n = 5`,
`AdjoinRoot gf32Poly`), bijective Gold APN block cipher `E(x) = x³`, `δ = 1`, `C = 0`, `θ = γ = 0`,
`c = 4`, proving all hypotheses simultaneously (including `collisionRate ≤ 4/32 = 1/8 ≤ 0.2908`,
`s ≠ 0`, `C' ≠ C`, and `measureProb ≥ 1 - 2^(-5)`). -/
theorem otr_quantum_forgery_attack_gt4_witness {N : ℕ}
    (E_idx : Fin N ≃ (Fin 5 → Bool) × Fin 5) (i₀ : Fin N) :
    let e := bitString5EquivGF32
    let C : Fin 5 → AdjoinRoot gf32Poly := 0
    let f_bit : BitString 5 → BitString 5 :=
      fun x => e.symm (otrSimonFunGt4 cubicPermGF32 gf32Root 1 C 0 0 (e x))
    let s : BitString 5 := e.symm (gfMask gf32Root 12 1 + 0)
    let m₁₂ : AdjoinRoot gf32Poly := e s + 0
    let C' : Fin 5 → AdjoinRoot gf32Poly := otrForgeGt4FromMask m₁₂ (by omega) C
    s ≠ 0 ∧
    (∀ t : BitString 5, t ≠ 0 → t ≠ s → collisionRate f_bit t ≤ (0.2908 : ℝ)) ∧
    1 - (2 : ℝ) ^ (-(5 : ℤ)) ≤
      measureProb (run (simonAlg (4 * 5) E_idx i₀) (simonInit i₀) (simonInput E_idx f_bit)
        (4 * 5 * 5)) (simonFound (4 * 5) s) ∧
    otrTagFromCipher cubicPermGF32 gf32Root 1 C' = otrTagFromCipher cubicPermGF32 gf32Root 1 C ∧
    C' ≠ C := by
  have : Fact (Irreducible gf32Poly) := ⟨irreducible_gf32Poly⟩
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  have : Fintype (AdjoinRoot gf32Poly) :=
    Fintype.ofEquiv (BitString 5) bitString5EquivGF32.toEquiv
  classical
  have hm12_ne : gfMask gf32Root 12 1 ≠ 0 := by
    rw [gfMask_one_right]
    exact gfCoeff_adjoinRoot_ne_zero irreducible_gf32Poly (by omega) (by simp)
  have hs : bitString5EquivGF32.symm (gfMask gf32Root 12 1 + 0) ≠ 0 := by
    rw [add_zero]
    intro h
    apply hm12_ne
    have := congrArg bitString5EquivGF32 h
    simpa using this
  have hcoll : ∀ t : BitString 5, t ≠ 0 →
      t ≠ bitString5EquivGF32.symm (gfMask gf32Root 12 1 + 0) →
      collisionRate (fun x => bitString5EquivGF32.symm
        (otrSimonFunGt4 cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) 0 0
          (bitString5EquivGF32 x))) t ≤ (0.2908 : ℝ) := by
    intro t ht0 hts
    set sK : AdjoinRoot gf32Poly := gfMask gf32Root 12 1
    set tK : AdjoinRoot gf32Poly := bitString5EquivGF32 t
    have htK0 : tK ≠ 0 := by
      intro h; apply ht0; exact bitString5EquivGF32.injective (by simpa [tK] using h)
    have htKs : tK ≠ sK := by
      intro h; apply hts
      apply bitString5EquivGF32.injective
      simpa [tK, sK] using h
    have hcard_le : #(univ.filter fun x : BitString 5 =>
        bitString5EquivGF32.symm (otrSimonFunGt4 cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) 0 0
          (bitString5EquivGF32 (x + t))) =
        bitString5EquivGF32.symm (otrSimonFunGt4 cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) 0 0
          (bitString5EquivGF32 x))) ≤ 4 := by
      have hbi : #(univ.filter fun x : BitString 5 =>
          bitString5EquivGF32.symm (otrSimonFunGt4 cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) 0 0
            (bitString5EquivGF32 (x + t))) =
          bitString5EquivGF32.symm (otrSimonFunGt4 cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) 0 0
            (bitString5EquivGF32 x))) =
        #(univ.filter fun z : AdjoinRoot gf32Poly =>
          (((z + tK + gfMask gf32Root 5 1) ^ 3 + (z + tK) + gfMask gf32Root 4 1) ^ 3 +
            ((z + tK + sK + gfMask gf32Root 5 1) ^ 3 + (z + tK + sK) +
              gfMask gf32Root 4 1) ^ 3) =
          (((z + gfMask gf32Root 5 1) ^ 3 + z + gfMask gf32Root 4 1) ^ 3 +
            ((z + sK + gfMask gf32Root 5 1) ^ 3 + (z + sK) + gfMask gf32Root 4 1) ^ 3)) := by
        refine card_equiv bitString5EquivGF32.toEquiv fun x => ?_
        simp only [mem_filter, mem_univ, true_and, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
        set z := bitString5EquivGF32 x
        have hsum_eq : bitString5EquivGF32 (x + t) = z + tK := map_add _ x t
        have hval : ∀ w : AdjoinRoot gf32Poly,
            otrSimonFunGt4 cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) 0 0 w =
            cubicPermGF32 (otrTagMask gf32Root 1 5 +
              (((w + gfMask gf32Root 5 1) ^ 3 + w + gfMask gf32Root 4 1) ^ 3 +
                ((w + sK + gfMask gf32Root 5 1) ^ 3 + (w + sK) + gfMask gf32Root 4 1) ^ 3) +
              (gfMask gf32Root 16 1) ^ 3) := by
          intro w
          unfold otrSimonFunGt4
          rw [otrTagFromCipher_five]
          have h5_12 : sK + gfMask gf32Root 5 1 = gfMask gf32Root 9 1 := by
            dsimp only [sK]; rw [add_comm, gfMask_add]; rfl
          have h4_12 : sK + gfMask gf32Root 4 1 = gfMask gf32Root 8 1 := by
            dsimp only [sK]; rw [add_comm, gfMask_add]; rfl
          congr 1
          rw [Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
          obtain ⟨hg0, hg1, hg2, hg3⟩ := ite4_beta w (w + 0) (w + 0) (w + 0 + 0)
            ((0 : Fin 5 → AdjoinRoot gf32Poly) 0) ((0 : Fin 5 → AdjoinRoot gf32Poly) 1)
            ((0 : Fin 5 → AdjoinRoot gf32Poly) 2) ((0 : Fin 5 → AdjoinRoot gf32Poly) 3)
          have hg4 : (if (4 : ℕ) = 0 then w else if (4 : ℕ) = 1 then w + 0
              else if (4 : ℕ) = 2 then w + 0 else if (4 : ℕ) = 3 then w + 0 + 0
              else (0 : Fin 5 → AdjoinRoot gf32Poly) 4) = 0 := by simp
          rw [hg0, hg1, hg2, hg3, hg4]
          simp only [add_zero, cubicPermGF32_apply]
          have ha1 : gfMask gf32Root 4 1 + (gfMask gf32Root 5 1 + w) ^ 3 + w =
              (w + gfMask gf32Root 5 1) ^ 3 + w + gfMask gf32Root 4 1 := by ring
          have ha2 : gfMask gf32Root 8 1 + (gfMask gf32Root 9 1 + w) ^ 3 + w =
              (w + sK + gfMask gf32Root 5 1) ^ 3 + (w + sK) + gfMask gf32Root 4 1 := by
            rw [← h4_12, ← h5_12]; ring
          rw [ha1, ha2]
          linear_combination w * two_eq_zero_gf32
        have hiff : ∀ w₁ w₂ : AdjoinRoot gf32Poly,
            otrSimonFunGt4 cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) 0 0 w₁ =
              otrSimonFunGt4 cubicPermGF32 gf32Root 1 (0 : Fin 5 → _) 0 0 w₂ ↔
            (((w₁ + gfMask gf32Root 5 1) ^ 3 + w₁ + gfMask gf32Root 4 1) ^ 3 +
              ((w₁ + sK + gfMask gf32Root 5 1) ^ 3 + (w₁ + sK) + gfMask gf32Root 4 1) ^ 3) =
            (((w₂ + gfMask gf32Root 5 1) ^ 3 + w₂ + gfMask gf32Root 4 1) ^ 3 +
              ((w₂ + sK + gfMask gf32Root 5 1) ^ 3 + (w₂ + sK) + gfMask gf32Root 4 1) ^ 3) := by
          intro w₁ w₂
          rw [hval w₁, hval w₂, cubicPermGF32.injective.eq_iff]
          constructor
          · intro h; linear_combination h
          · intro h; rw [h]
        rw [hsum_eq, bitString5EquivGF32.symm.injective.eq_iff, hiff (z + tK) z]
      rw [hbi]
      exact card_cubic_otr_collisions_le_four (gfMask gf32Root 5 1) (gfMask gf32Root 4 1) sK tK
        hm12_ne htK0 htKs
    exact (collisionRate_le_of_card_le hcard_le).trans (by norm_num)
  have hne : (0 : Fin 5 → AdjoinRoot gf32Poly) ⟨0, by omega⟩ +
      (0 : Fin 5 → AdjoinRoot gf32Poly) ⟨2, by omega⟩ ≠ gfMask gf32Root 12 1 ∨
      (0 : Fin 5 → AdjoinRoot gf32Poly) ⟨1, by omega⟩ +
      (0 : Fin 5 → AdjoinRoot gf32Poly) ⟨3, by omega⟩ ≠ gfMask gf32Root 12 1 := by
    left
    simpa using hm12_ne.symm
  have hmain := otr_quantum_forgery_attack_gt4 bitString5EquivGF32 E_idx i₀
    cubicPermGF32 gf32Root 1 (by omega) (0 : Fin 5 → _) 0 0 hs hcoll (by omega : 4 ≤ 4) hne
  exact ⟨hs, hcoll, hmain.1.trans hmain.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- **Joint intended-domain non-vacuity witness for Quantum Forgery Attack 1 (`d = 4`)**:
instantiates `otr_quantum_forgery_attack_four` on `𝔽₃₂` (`n = 5`, `AdjoinRoot gf32Poly`) with the
bijective Gold APN cipher `E = cubicPermGF32` (`x ↦ x³`), `δ = 1`, `C = 0`, `θ = γ = 0`, `c = 4`,
reusing `card_cubic_otr_collisions_le_four` to verify `collisionRate ≤ 4/32 = 0.125 ≤ 0.2908`. -/
theorem otr_quantum_forgery_attack_four_witness {N : ℕ}
    (E_idx : Fin N ≃ (Fin 5 → Bool) × Fin 5) (i₀ : Fin N) :
    let e := bitString5EquivGF32
    let f_bit : BitString 5 → BitString 5 :=
      fun x => e.symm (otrSimonFunFour cubicPermGF32 gf32Root 1 0 0 (e x))
    let s : BitString 5 := e.symm (gfMask gf32Root 12 1 + 0)
    let C' := otrForgeFourFromMask (e s + 0) (0 : Fin 4 → AdjoinRoot gf32Poly)
    s ≠ 0 ∧
    (∀ t : BitString 5, t ≠ 0 → t ≠ s → collisionRate f_bit t ≤ (0.2908 : ℝ)) ∧
    1 - (2 : ℝ) ^ (-(5 : ℤ)) ≤
      measureProb (run (simonAlg (4 * 5) E_idx i₀) (simonInit i₀) (simonInput E_idx f_bit)
        (4 * 5 * 5)) (simonFound (4 * 5) s) ∧
    otrTagFromCipher cubicPermGF32 gf32Root 1 C' =
      otrTagFromCipher cubicPermGF32 gf32Root 1 (0 : Fin 4 → AdjoinRoot gf32Poly) ∧
    C' ≠ (0 : Fin 4 → AdjoinRoot gf32Poly) := by
  have : Fact (Irreducible gf32Poly) := ⟨irreducible_gf32Poly⟩
  have : CharP (AdjoinRoot gf32Poly) 2 := charP_gf32
  have : Fintype (AdjoinRoot gf32Poly) :=
    Fintype.ofEquiv (BitString 5) bitString5EquivGF32.toEquiv
  have hm12_ne : gfMask gf32Root 12 1 ≠ 0 := by
    rw [gfMask_one_right]
    exact gfCoeff_adjoinRoot_ne_zero irreducible_gf32Poly (by decide) (by simp)
  have hs : bitString5EquivGF32.symm (gfMask gf32Root 12 1 + 0) ≠ 0 := by
    rw [add_zero]
    intro h
    exact hm12_ne (by simpa using congrArg bitString5EquivGF32 h)
  have hcoll : ∀ t : BitString 5, t ≠ 0 →
      t ≠ bitString5EquivGF32.symm (gfMask gf32Root 12 1 + 0) →
      collisionRate (fun x => bitString5EquivGF32.symm
        (otrSimonFunFour cubicPermGF32 gf32Root 1 0 0 (bitString5EquivGF32 x))) t ≤
        (0.2908 : ℝ) := by
    intro t ht0 hts
    set sK := gfMask gf32Root 12 1
    set tK := bitString5EquivGF32 t
    have htK0 : tK ≠ 0 := by
      intro h; exact ht0 (bitString5EquivGF32.injective (by simpa [tK] using h))
    have htKs : tK ≠ sK := by
      intro h; apply hts
      apply bitString5EquivGF32.injective
      simpa [tK, sK] using h
    have hcard_le : #(univ.filter fun x : BitString 5 =>
        bitString5EquivGF32.symm (otrSimonFunFour cubicPermGF32 gf32Root 1 0 0
          (bitString5EquivGF32 (x + t))) =
        bitString5EquivGF32.symm (otrSimonFunFour cubicPermGF32 gf32Root 1 0 0
          (bitString5EquivGF32 x))) ≤ 4 := by
      have hbi : #(univ.filter fun x : BitString 5 =>
          bitString5EquivGF32.symm (otrSimonFunFour cubicPermGF32 gf32Root 1 0 0
            (bitString5EquivGF32 (x + t))) =
          bitString5EquivGF32.symm (otrSimonFunFour cubicPermGF32 gf32Root 1 0 0
            (bitString5EquivGF32 x))) =
        #(univ.filter fun z : AdjoinRoot gf32Poly =>
          (((z + tK + gfMask gf32Root 5 1) ^ 3 + (z + tK) + gfMask gf32Root 4 1) ^ 3 +
            ((z + tK + sK + gfMask gf32Root 5 1) ^ 3 + (z + tK + sK) +
              gfMask gf32Root 4 1) ^ 3) =
          (((z + gfMask gf32Root 5 1) ^ 3 + z + gfMask gf32Root 4 1) ^ 3 +
            ((z + sK + gfMask gf32Root 5 1) ^ 3 + (z + sK) + gfMask gf32Root 4 1) ^ 3)) := by
        refine card_equiv bitString5EquivGF32.toEquiv fun x => ?_
        simp only [mem_filter, mem_univ, true_and, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
        set z := bitString5EquivGF32 x
        have hsum_eq : bitString5EquivGF32 (x + t) = z + tK := map_add _ x t
        have hval : ∀ w : AdjoinRoot gf32Poly,
            otrSimonFunFour cubicPermGF32 gf32Root 1 0 0 w =
            cubicPermGF32 (gfMask gf32Root 26 1 +
              (((w + gfMask gf32Root 5 1) ^ 3 + w + gfMask gf32Root 4 1) ^ 3 +
                ((w + sK + gfMask gf32Root 5 1) ^ 3 + (w + sK) + gfMask gf32Root 4 1) ^ 3)) := by
          intro w
          unfold otrSimonFunFour
          rw [otrTagFromCipher_four]
          obtain ⟨h0, h1, h2, h3⟩ := vec4_eval w (w + 0) (w + 0 + 0) (w + 0)
          rw [h0, h1, h2, h3]
          have h5_12 : sK + gfMask gf32Root 5 1 = gfMask gf32Root 9 1 := by
            dsimp only [sK]; rw [add_comm, gfMask_add]; rfl
          have h4_12 : sK + gfMask gf32Root 4 1 = gfMask gf32Root 8 1 := by
            dsimp only [sK]; rw [add_comm, gfMask_add]; rfl
          congr 1
          simp only [add_zero, cubicPermGF32_apply]
          have ha1 : gfMask gf32Root 4 1 + (gfMask gf32Root 5 1 + w) ^ 3 + w =
              (w + gfMask gf32Root 5 1) ^ 3 + w + gfMask gf32Root 4 1 := by ring
          have ha2 : gfMask gf32Root 8 1 + (gfMask gf32Root 9 1 + w) ^ 3 + w =
              (w + sK + gfMask gf32Root 5 1) ^ 3 + (w + sK) + gfMask gf32Root 4 1 := by
            rw [← h4_12, ← h5_12]; ring
          rw [ha1, ha2]
          linear_combination w * two_eq_zero_gf32
        have hiff : ∀ w₁ w₂ : AdjoinRoot gf32Poly,
            otrSimonFunFour cubicPermGF32 gf32Root 1 0 0 w₁ =
              otrSimonFunFour cubicPermGF32 gf32Root 1 0 0 w₂ ↔
            (((w₁ + gfMask gf32Root 5 1) ^ 3 + w₁ + gfMask gf32Root 4 1) ^ 3 +
              ((w₁ + sK + gfMask gf32Root 5 1) ^ 3 + (w₁ + sK) + gfMask gf32Root 4 1) ^ 3) =
            (((w₂ + gfMask gf32Root 5 1) ^ 3 + w₂ + gfMask gf32Root 4 1) ^ 3 +
              ((w₂ + sK + gfMask gf32Root 5 1) ^ 3 + (w₂ + sK) + gfMask gf32Root 4 1) ^ 3) := by
          intro w₁ w₂
          rw [hval w₁, hval w₂, cubicPermGF32.injective.eq_iff]
          constructor
          · intro h; linear_combination h
          · intro h; rw [h]
        rw [hsum_eq, bitString5EquivGF32.symm.injective.eq_iff, hiff (z + tK) z]
      rw [hbi]
      exact card_cubic_otr_collisions_le_four (gfMask gf32Root 5 1) (gfMask gf32Root 4 1) sK tK
        hm12_ne htK0 htKs
    exact (collisionRate_le_of_card_le hcard_le).trans (by norm_num)
  have hne : (0 : Fin 4 → AdjoinRoot gf32Poly) 0 + (0 : Fin 4 → AdjoinRoot gf32Poly) 3 ≠
      gfMask gf32Root 12 1 ∨
      (0 : Fin 4 → AdjoinRoot gf32Poly) 1 + (0 : Fin 4 → AdjoinRoot gf32Poly) 2 ≠
      gfMask gf32Root 12 1 := by
    left
    simpa using hm12_ne.symm
  have hmain := otr_quantum_forgery_attack_four bitString5EquivGF32 E_idx i₀
    cubicPermGF32 gf32Root 1 (0 : Fin 4 → _) 0 0 hs hcoll (by omega : 4 ≤ 4) hne
  exact ⟨hs, hcoll, hmain.1.trans hmain.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

end QuantumOTRAttack

end Papers.arxiv_2310_02924
