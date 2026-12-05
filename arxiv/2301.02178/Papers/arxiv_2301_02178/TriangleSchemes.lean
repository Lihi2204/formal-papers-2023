/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Kshitij Gajjar, "Sum
   labelling graphs of maximum degree two", arXiv:2301.02178, https://arxiv.org/abs/2301.02178,
   DOI: https://doi.org/10.1016/j.disc.2024.113893. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02178.OptimalFourCycles

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Triangle Chaining and Fibonacci Triangle Schemes (`arXiv:2301.02178`)

This module formalizes Section 4.2.2 of Henning Fernau and Kshitij Gajjar, *Sum Labelling Graphs of
Maximum Degree Two* (`arXiv:2301.02178`), developing the `2`-isolate triangle-chaining step and
analyzing both the general two-parameter Fibonacci triangle scheme `λ'_ℓ(x, y)` and its NTAP-bearing
specialization `λ^{(3)}_ℓ(z) = λ'_ℓ(z, 2z)`:

- **Triangle chaining (`c3ChainLabel`, `isSumLabeling_c3ChainLabel`, `c3ChainLabel_hasNTAP`)**:
  converts the two isolates `(a, b)` (`a < b`) of a sum labelling of `G ⊕g ⊥₂` into the first two
  vertices `(a, b, a + b)` of a newly adjoined `cycleGraph 3` with new isolates `(2a + b, a + 2b)`,
  preserving all isolate-ordering, difference, and `HasNTAP` invariants.
- **Specialized `λ^{(3)}` triangle-collection scheme (`c3SpecialSeq`, `c3SpecialMin`,
  `c3SpecialMin_eq`, `isSumLabeling_c3SpecialSeq`, `c3SpecialMin_ge_three_pow`)**: establishes valid
  `2`-isolate NTAP sum labellings for `(k + 1)` disjoint triangles scaled by `z ≥ 1` with isolates
  `(2 * 3^(k + 1) - 1) * z` and `(2 * 3^(k + 1) + 1) * z` and minimum cycle-label recurrence
  `g(1) = 1`, `g(k) = 3 g(k - 1) + 2 = 2 * 3^(k - 1) - 1 ≥ 3^(k - 1)`.
- **General Fibonacci triangle scheme `λ'_ℓ(x, y)` (`C3ChainVert`, `c3ChainGraph`,
  `c3ChainGraphIso`, `c3FibScheme`, `c3FibScheme_isolates`)**: proves the closed-form isolate
  identities `3^ℓ * x + ⌊3^ℓ / 2⌋ * y` and `3^ℓ * x + ⌈3^ℓ / 2⌉ * y`, refutes unrestricted `(x, y)`
  via counterexamples at `(1, 1)` (`not_isSumLabeling_c3FibScheme_one_one`) and `(2, 3)`
  (`c3FibScheme_two_three_valid_no_ntap`), and proves validity for all `x, y ≥ 1` with `y ≠ x`
  (`isSumLabeling_c3FibScheme_of_ne`) together with `HasNTAP` on `y = 2x`
  (`isSumLabeling_c3SpecialSeq_and_hasNTAP`).

## Main declarations

- `Papers.arxiv_2301_02178.c3ChainLabel`,
  `Papers.arxiv_2301_02178.isSumLabeling_c3ChainLabel`,
  `Papers.arxiv_2301_02178.c3ChainLabel_hasNTAP`.
- `Papers.arxiv_2301_02178.c3SpecialSeq`, `Papers.arxiv_2301_02178.c3SpecialMin`,
  `Papers.arxiv_2301_02178.c3SpecialMin_eq`,
  `Papers.arxiv_2301_02178.isSumLabeling_c3SpecialSeq`,
  `Papers.arxiv_2301_02178.c3SpecialMin_ge_three_pow`.
- `Papers.arxiv_2301_02178.C3ChainVert`, `Papers.arxiv_2301_02178.c3ChainGraph`,
  `Papers.arxiv_2301_02178.c3ChainGraphIso`, `Papers.arxiv_2301_02178.c3FibScheme`,
  `Papers.arxiv_2301_02178.c3FibScheme_isolates`.
- `Papers.arxiv_2301_02178.not_isSumLabeling_c3FibScheme_one_one`,
  `Papers.arxiv_2301_02178.c3FibScheme_two_three_valid_no_ntap`,
  `Papers.arxiv_2301_02178.isSumLabeling_c3FibScheme_of_ne`,
  `Papers.arxiv_2301_02178.isSumLabeling_c3SpecialSeq_and_hasNTAP`,
  `Papers.arxiv_2301_02178.sumNumber_cycleListGraph_three_replicate`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
-  (Lemma 9 and surrounding Section 4.2.2 analysis, lines 1230–1251):
  `c3ChainLabel`, `isSumLabeling_c3ChainLabel`, `c3ChainLabel_hasNTAP`, `C3ChainVert`,
  `c3ChainGraph`, `c3ChainGraphIso`, `c3FibScheme`, `c3FibScheme_isolates`,
  `not_isSumLabeling_c3FibScheme_one_one`, `c3FibScheme_two_three_valid_no_ntap`,
  `isSumLabeling_c3FibScheme_of_ne`, `c3SpecialSeq`, `isSumLabeling_c3SpecialSeq`,
  `isSumLabeling_c3SpecialSeq_and_hasNTAP`, `c3SpecialMin`, `c3SpecialMin_eq`,
  `c3SpecialMin_ge_three_pow`, `sumNumber_cycleListGraph_three_replicate`.

## Formalization Notes

In Section 4.2.2 (, lines 1230–1248 of `arXiv:2301.02178`), Lemma 9 states
without parameter restrictions that any Fibonacci labelling scheme for a non-empty collection of
triangles yields a valid sum labelling containing an NTAP, before introducing the conditions
`y ≠ x` and `y = 2x` in the discussion on lines 1244–1245. Without those conditions,
`λ'_1(1, 1) = (1, 2, 3; 4, 5)` fails `IsSumLabeling` (`1 + 4 = 5`,
`not_isSumLabeling_c3FibScheme_one_one`), and `λ'_1(2, 3) = (2, 5, 7; 9, 12)` (`y ≠ x`) is a valid
sum labelling whose label set `{2, 5, 7, 9, 12}` has no NTAP
(`c3FibScheme_two_three_valid_no_ntap`). Under `1 ≤ x`, `1 ≤ y`, and `y ≠ x`, `λ'_ℓ(x, y)` is a
valid `2`-isolate sum labelling for all `ℓ` (`isSumLabeling_c3FibScheme_of_ne`), and under `y = 2x`
(`λ^{(3)}_{k+1}(z)`) it is both a valid `2`-isolate sum labelling and satisfies `HasNTAP`
(`isSumLabeling_c3SpecialSeq_and_hasNTAP`).
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### 1. Triangle Chaining and the `λ^{(3)}` Triangle-Collection Scheme -/

section TriangleChaining

variable {V : Type*} {G : SimpleGraph V}

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, hn⟩ => absurd hn (by omega)

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨n + 3, hn⟩ => absurd hn (by omega)

/-- Chaining step attaching a triangle `cycleGraph 3` onto `G ⊕g ⊥₂` by labelling the new triangle
`(f (.inr 0), f (.inr 1), f (.inr 0) + f (.inr 1))` with new isolates `2 * f (.inr 0) + f (.inr 1)`
and `f (.inr 0) + 2 * f (.inr 1)`. -/
@[expose]
def c3ChainLabel (f : V ⊕ Fin 2 → ℕ) : (V ⊕ Fin 3) ⊕ Fin 2 → ℕ :=
  Sum.elim
    (Sum.elim (fun v ↦ f (.inl v)) ![f (.inr 0), f (.inr 1), f (.inr 0) + f (.inr 1)])
    ![2 * f (.inr 0) + f (.inr 1), f (.inr 0) + 2 * f (.inr 1)]

/-- Definitional equation for `c3ChainLabel`. -/
theorem c3ChainLabel_def (f : V ⊕ Fin 2 → ℕ) :
    c3ChainLabel f =
      Sum.elim
        (Sum.elim (fun v ↦ f (.inl v)) ![f (.inr 0), f (.inr 1), f (.inr 0) + f (.inr 1)])
        ![2 * f (.inr 0) + f (.inr 1), f (.inr 0) + 2 * f (.inr 1)] := rfl

@[simp]
theorem c3ChainLabel_inl_inl (f : V ⊕ Fin 2 → ℕ) (v : V) :
    c3ChainLabel f (.inl (.inl v)) = f (.inl v) := rfl

@[simp]
theorem c3ChainLabel_inl_inr (f : V ⊕ Fin 2 → ℕ) (i : Fin 3) :
    c3ChainLabel f (.inl (.inr i)) =
      ![f (.inr 0), f (.inr 1), f (.inr 0) + f (.inr 1)] i := rfl

@[simp]
theorem c3ChainLabel_inr (f : V ⊕ Fin 2 → ℕ) (i : Fin 2) :
    c3ChainLabel f (.inr i) =
      ![2 * f (.inr 0) + f (.inr 1), f (.inr 0) + 2 * f (.inr 1)] i := rfl

/-- If `f` is a `2`-isolate sum labelling of `G ⊕g ⊥₂` whose isolates strictly dominate all graph
vertex labels (`f (.inl v) < f (.inr 0) < f (.inr 1)`) and satisfy
`f (.inr 1) - f (.inr 0) ∉ Set.range (f ∘ Sum.inl)` and `f (.inr 1) ≠ 2 * f (.inr 0)`, then
`c3ChainLabel f` is a valid `2`-isolate sum labelling of `(G ⊕g cycleGraph 3) ⊕g ⊥₂` preserving all
four isolate invariants. -/
theorem isSumLabeling_c3ChainLabel {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax0 : ∀ v : V, f (.inl v) < f (.inr 0))
    (hlt : f (.inr 0) < f (.inr 1))
    (hdiff : f (.inr 1) - f (.inr 0) ∉ Set.range (f ∘ Sum.inl))
    (hne2 : f (.inr 1) ≠ 2 * f (.inr 0)) :
    IsSumLabeling ((G ⊕g cycleGraph 3) ⊕g (⊥ : SimpleGraph (Fin 2))) (c3ChainLabel f) ∧
    (∀ w : V ⊕ Fin 3, c3ChainLabel f (.inl w) < c3ChainLabel f (.inr 0)) ∧
    c3ChainLabel f (.inr 0) < c3ChainLabel f (.inr 1) ∧
    c3ChainLabel f (.inr 1) - c3ChainLabel f (.inr 0) ∉
      Set.range (c3ChainLabel f ∘ Sum.inl) ∧
    c3ChainLabel f (.inr 1) ≠ 2 * c3ChainLabel f (.inr 0) := by
  set a := f (.inr 0)
  set b := f (.inr 1)
  have ha : 0 < a := hf.pos (.inr 0)
  have hf_parts := isSumLabeling_sum_bot_iff.mp hf
  let g := c3ChainLabel f
  have hg_inl_inl : ∀ v : V, g (.inl (.inl v)) = f (.inl v) := fun _ ↦ rfl
  have hg_inl_inr0 : g (.inl (.inr 0)) = a := rfl
  have hg_inl_inr1 : g (.inl (.inr 1)) = b := rfl
  have hg_inl_inr2 : g (.inl (.inr 2)) = a + b := rfl
  have hg_inr0 : g (.inr 0) = 2 * a + b := rfl
  have hg_inr1 : g (.inr 1) = a + 2 * b := rfl
  have hlt12 : g (.inr 0) < g (.inr 1) := by rw [hg_inr0, hg_inr1]; omega
  have hmax_new : ∀ w : V ⊕ Fin 3, g (.inl w) < g (.inr 0) := by
    rintro (v | i)
    · have := hmax0 v; rw [hg_inl_inl, hg_inr0]; omega
    · induction i using fin3_cases
      · rw [hg_inl_inr0, hg_inr0]; omega
      · rw [hg_inl_inr1, hg_inr0]; omega
      · rw [hg_inl_inr2, hg_inr0]; omega
  have his : IsSumLabeling ((G ⊕g cycleGraph 3) ⊕g (⊥ : SimpleGraph (Fin 2))) g := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ((v | i) | k)
      · exact hf.pos (.inl v)
      · induction i using fin3_cases
        · rw [hg_inl_inr0]; exact ha
        · rw [hg_inl_inr1]; omega
        · rw [hg_inl_inr2]; omega
      · induction k using fin2_cases
        · rw [hg_inr0]; omega
        · rw [hg_inr1]; omega
    · rintro ((u | i) | k) ((v | j) | l) heq
      · exact congrArg (Sum.inl : V ⊕ Fin 3 → (V ⊕ Fin 3) ⊕ Fin 2)
          (congrArg (Sum.inl : V → V ⊕ Fin 3) (Sum.inl.inj (hf.injective heq)))
      · have hu := hmax0 u
        rw [hg_inl_inl] at heq
        induction j using fin3_cases
        · rw [hg_inl_inr0] at heq; omega
        · rw [hg_inl_inr1] at heq; omega
        · rw [hg_inl_inr2] at heq; omega
      · have h1 := hmax_new (.inl u)
        induction l using fin2_cases <;>
          [exact absurd heq h1.ne; exact absurd heq (h1.trans hlt12).ne]
      · have hv := hmax0 v
        rw [hg_inl_inl] at heq
        induction i using fin3_cases
        · rw [hg_inl_inr0] at heq; omega
        · rw [hg_inl_inr1] at heq; omega
        · rw [hg_inl_inr2] at heq; omega
      · induction i using fin3_cases <;> induction j using fin3_cases
        · rfl
        · rw [hg_inl_inr0, hg_inl_inr1] at heq; omega
        · rw [hg_inl_inr0, hg_inl_inr2] at heq; omega
        · rw [hg_inl_inr1, hg_inl_inr0] at heq; omega
        · rfl
        · rw [hg_inl_inr1, hg_inl_inr2] at heq; omega
        · rw [hg_inl_inr2, hg_inl_inr0] at heq; omega
        · rw [hg_inl_inr2, hg_inl_inr1] at heq; omega
        · rfl
      · have h1 := hmax_new (.inr i)
        induction l using fin2_cases <;>
          [exact absurd heq h1.ne; exact absurd heq (h1.trans hlt12).ne]
      · have h1 := hmax_new (.inl v)
        induction k using fin2_cases <;>
          [exact absurd heq h1.ne'; exact absurd heq (h1.trans hlt12).ne']
      · have h1 := hmax_new (.inr j)
        induction k using fin2_cases <;>
          [exact absurd heq h1.ne'; exact absurd heq (h1.trans hlt12).ne']
      · induction k using fin2_cases <;> induction l using fin2_cases <;>
          first | rfl | exact absurd heq hlt12.ne | exact absurd heq hlt12.ne'
    · rintro (u | i) (v | j) huv
      · constructor
        · intro hadj
          obtain ⟨w | k, hw⟩ :=
            (hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mp (sum_adj_inl.mp hadj)
          · exact ⟨.inl (.inl w), hw⟩
          · induction k using fin2_cases
            · exact ⟨.inl (.inr 0), hw⟩
            · exact ⟨.inl (.inr 1), hw⟩
        · rintro ⟨(w | m) | k, hw⟩
          · exact sum_adj_inl.mpr
              ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr ⟨.inl w, hw⟩)
          · rw [hg_inl_inl, hg_inl_inl] at hw
            induction m using fin3_cases
            · rw [hg_inl_inr0] at hw
              exact sum_adj_inl.mpr
                ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr ⟨.inr 0, hw⟩)
            · rw [hg_inl_inr1] at hw
              exact sum_adj_inl.mpr
                ((hf_parts.2.2.1 (fun h ↦ huv (congrArg Sum.inl h))).mpr ⟨.inr 1, hw⟩)
            · rw [hg_inl_inr2] at hw
              have := hmax0 u; have := hmax0 v; omega
          · have := hmax0 u; have := hmax0 v
            rw [hg_inl_inl, hg_inl_inl] at hw
            induction k using fin2_cases
            · rw [hg_inr0] at hw; omega
            · rw [hg_inr1] at hw; omega
      · simp only [sum_adj, false_iff, not_exists]
        have hu := hmax0 u
        rintro ((w | m) | k) hz
        · rw [hg_inl_inl, hg_inl_inl] at hz
          induction j using fin3_cases
          · rw [hg_inl_inr0] at hz; exact hf_parts.2.2.2.1 u 0 (.inl w) hz
          · rw [hg_inl_inr1] at hz; exact hf_parts.2.2.2.1 u 1 (.inl w) hz
          · rw [hg_inl_inr2] at hz; have := hmax0 w; omega
        · rw [hg_inl_inl] at hz
          induction j using fin3_cases <;> induction m using fin3_cases
          · rw [hg_inl_inr0] at hz; have := hf.pos (.inl u); omega
          · rw [hg_inl_inr0, hg_inl_inr1] at hz; exact hf_parts.2.2.2.1 u 0 (.inr 1) hz
          · rw [hg_inl_inr0, hg_inl_inr2] at hz; omega
          · rw [hg_inl_inr1, hg_inl_inr0] at hz; omega
          · rw [hg_inl_inr1] at hz; have := hf.pos (.inl u); omega
          · rw [hg_inl_inr1, hg_inl_inr2] at hz; omega
          · rw [hg_inl_inr2, hg_inl_inr0] at hz; omega
          · rw [hg_inl_inr2, hg_inl_inr1] at hz; omega
          · rw [hg_inl_inr2] at hz; have := hf.pos (.inl u); omega
        · rw [hg_inl_inl] at hz
          induction j using fin3_cases <;> induction k using fin2_cases
          · rw [hg_inl_inr0, hg_inr0] at hz; omega
          · rw [hg_inl_inr0, hg_inr1] at hz; omega
          · rw [hg_inl_inr1, hg_inr0] at hz; omega
          · rw [hg_inl_inr1, hg_inr1] at hz; omega
          · rw [hg_inl_inr2, hg_inr0] at hz; omega
          · rw [hg_inl_inr2, hg_inr1] at hz; omega
      · simp only [sum_adj, false_iff, not_exists]
        have hv := hmax0 v
        rintro ((w | m) | k) hz
        · rw [hg_inl_inl, hg_inl_inl] at hz
          induction i using fin3_cases
          · rw [hg_inl_inr0] at hz; exact hf_parts.2.2.2.1 v 0 (.inl w) (by rw [add_comm]; exact hz)
          · rw [hg_inl_inr1] at hz; exact hf_parts.2.2.2.1 v 1 (.inl w) (by rw [add_comm]; exact hz)
          · rw [hg_inl_inr2] at hz; have := hmax0 w; omega
        · rw [hg_inl_inl] at hz
          induction i using fin3_cases <;> induction m using fin3_cases
          · rw [hg_inl_inr0] at hz; have := hf.pos (.inl v); omega
          · rw [hg_inl_inr0, hg_inl_inr1] at hz
            exact hf_parts.2.2.2.1 v 0 (.inr 1) (by rw [add_comm]; exact hz)
          · rw [hg_inl_inr0, hg_inl_inr2] at hz; omega
          · rw [hg_inl_inr1, hg_inl_inr0] at hz; omega
          · rw [hg_inl_inr1] at hz; have := hf.pos (.inl v); omega
          · rw [hg_inl_inr1, hg_inl_inr2] at hz; omega
          · rw [hg_inl_inr2, hg_inl_inr0] at hz; omega
          · rw [hg_inl_inr2, hg_inl_inr1] at hz; omega
          · rw [hg_inl_inr2] at hz; have := hf.pos (.inl v); omega
        · rw [hg_inl_inl] at hz
          induction i using fin3_cases <;> induction k using fin2_cases
          · rw [hg_inl_inr0, hg_inr0] at hz; omega
          · rw [hg_inl_inr0, hg_inr1] at hz; omega
          · rw [hg_inl_inr1, hg_inr0] at hz; omega
          · rw [hg_inl_inr1, hg_inr1] at hz; omega
          · rw [hg_inl_inr2, hg_inr0] at hz; omega
          · rw [hg_inl_inr2, hg_inr1] at hz; omega
      · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inr h)
        rw [sum_adj_inr]
        induction i using fin3_cases <;> induction j using fin3_cases
        · exact absurd rfl hij
        · exact ⟨fun _ ↦ ⟨.inl (.inr 2), by rw [hg_inl_inr0, hg_inl_inr1, hg_inl_inr2]⟩,
            fun _ ↦ by decide⟩
        · exact ⟨fun _ ↦ ⟨.inr 0, by rw [hg_inl_inr0, hg_inl_inr2, hg_inr0]; omega⟩,
            fun _ ↦ by decide⟩
        · exact ⟨fun _ ↦ ⟨.inl (.inr 2), by rw [hg_inl_inr1, hg_inl_inr0, hg_inl_inr2]; omega⟩,
            fun _ ↦ by decide⟩
        · exact absurd rfl hij
        · exact ⟨fun _ ↦ ⟨.inr 1, by rw [hg_inl_inr1, hg_inl_inr2, hg_inr1]; omega⟩,
            fun _ ↦ by decide⟩
        · exact ⟨fun _ ↦ ⟨.inr 0, by rw [hg_inl_inr2, hg_inl_inr0, hg_inr0]; omega⟩,
            fun _ ↦ by decide⟩
        · exact ⟨fun _ ↦ ⟨.inr 1, by rw [hg_inl_inr2, hg_inl_inr1, hg_inr1]; omega⟩,
            fun _ ↦ by decide⟩
        · exact absurd rfl hij
    · rintro (u | i) k z hz
      · have hu := hmax0 u
        have hlt_z : g z ≤ g (.inr 1) := by
          rcases z with w | l
          · exact (hmax_new w).le.trans hlt12.le
          · induction l using fin2_cases <;> [exact hlt12.le; exact le_rfl]
        induction k using fin2_cases
        · rcases z with (w | m) | l
          · have := hmax_new (.inl w); rw [hg_inl_inl, hg_inr0] at hz; omega
          · have := hmax_new (.inr m); rw [hg_inl_inl, hg_inr0] at hz; omega
          · induction l using fin2_cases
            · rw [hg_inl_inl, hg_inr0] at hz; have := hf.pos (.inl u); omega
            · rw [hg_inl_inl, hg_inr0, hg_inr1] at hz
              exact hdiff ⟨u, by dsimp only [Function.comp_apply, a, b] at *; omega⟩
        · rw [hg_inl_inl, hg_inr1] at hz; have := hf.pos (.inl u); omega
      · have hlt_z : g z ≤ g (.inr 1) := by
          rcases z with w | l
          · exact (hmax_new w).le.trans hlt12.le
          · induction l using fin2_cases <;> [exact hlt12.le; exact le_rfl]
        have hle_sum : g (.inl (.inr i)) + g (.inr k) ≤ g (.inr 1) := hz ▸ hlt_z
        rw [hg_inr1] at hle_sum
        induction i using fin3_cases <;> induction k using fin2_cases
        · rcases z with w | l
          · have := hmax_new w; rw [hg_inl_inr0] at hz; omega
          · induction l using fin2_cases
            · rw [hg_inl_inr0] at hz; omega
            · rw [hg_inl_inr0, hg_inr0, hg_inr1] at hz
              exact hne2 (by dsimp only [a, b] at *; omega)
        · rw [hg_inl_inr0, hg_inr1] at hle_sum; omega
        · rw [hg_inl_inr1, hg_inr0] at hle_sum; omega
        · rw [hg_inl_inr1, hg_inr1] at hle_sum; omega
        · rw [hg_inl_inr2, hg_inr0] at hle_sum; omega
        · rw [hg_inl_inr2, hg_inr1] at hle_sum; omega
    · intro k l hkl z hz
      have hpos0 : 0 < g (.inr 0) := by rw [hg_inr0]; omega
      have hpos1 : 0 < g (.inr 1) := by rw [hg_inr1]; omega
      have hlt_z : g z ≤ g (.inr 1) := by
        rcases z with w | p
        · exact (hmax_new w).le.trans hlt12.le
        · induction p using fin2_cases <;> [exact hlt12.le; exact le_rfl]
      induction k using fin2_cases <;> induction l using fin2_cases
      · exact absurd rfl hkl
      · omega
      · omega
      · exact absurd rfl hkl
  refine ⟨his, hmax_new, hlt12, ?_, ?_⟩
  · rintro ⟨v | i, hv⟩
    · change g (.inl (.inl v)) = g (.inr 1) - g (.inr 0) at hv
      rw [hg_inl_inl, hg_inr0, hg_inr1] at hv
      exact hdiff ⟨v, by dsimp only [Function.comp_apply, a, b] at *; omega⟩
    · change g (.inl (.inr i)) = g (.inr 1) - g (.inr 0) at hv
      rw [hg_inr0, hg_inr1] at hv
      induction i using fin3_cases
      · rw [hg_inl_inr0] at hv; omega
      · rw [hg_inl_inr1] at hv; omega
      · rw [hg_inl_inr2] at hv; omega
  · change g (.inr 1) ≠ 2 * g (.inr 0)
    rw [hg_inr0, hg_inr1]; omega

/-- `c3ChainLabel` preserves `HasNTAP` because all newly created labels strictly exceed every label
in `Set.range f`. -/
theorem c3ChainLabel_hasNTAP {f : V ⊕ Fin 2 → ℕ}
    (hf : IsSumLabeling (G ⊕g (⊥ : SimpleGraph (Fin 2))) f)
    (hmax0 : ∀ v : V, f (.inl v) < f (.inr 0)) (hlt : f (.inr 0) < f (.inr 1))
    (hntap : HasNTAP (Set.range f)) : HasNTAP (Set.range (c3ChainLabel f)) := by
  have ha : 0 < f (.inr 0) := hf.pos (.inr 0)
  refine hntap.mono_of_forall_gt ?_ ?_
  · rintro _ ⟨v | i, rfl⟩
    · exact ⟨.inl (.inl v), rfl⟩
    · induction i using fin2_cases <;> [exact ⟨.inl (.inr 0), rfl⟩; exact ⟨.inl (.inr 1), rfl⟩]
  · rintro t ⟨(v | i) | k, rfl⟩ ht_not s ⟨x, rfl⟩
    · exact False.elim (ht_not ⟨.inl v, rfl⟩)
    · have hst : f x ≤ f (.inr 1) := by
        rcases x with u | j
        · exact ((hmax0 u).trans hlt).le
        · induction j using fin2_cases <;> [exact hlt.le; exact le_rfl]
      induction i using fin3_cases
      · exact False.elim (ht_not ⟨.inr 0, rfl⟩)
      · exact False.elim (ht_not ⟨.inr 1, rfl⟩)
      · change f x < f (.inr 0) + f (.inr 1); omega
    · have hst : f x ≤ f (.inr 1) := by
        rcases x with u | j
        · exact ((hmax0 u).trans hlt).le
        · induction j using fin2_cases <;> [exact hlt.le; exact le_rfl]
      induction k using fin2_cases <;>
        simp only [c3ChainLabel_inr, Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega

/-- Explicit `λ^{(3)}` recursive construction of a `2`-isolate sum labelling for `k + 1` disjoint
triangles scaled by `z ≥ 1`, yielding isolates `(2 * 3^(k + 1) - 1) * z` and
`(2 * 3^(k + 1) + 1) * z`. -/
@[expose]
def c3SpecialSeq : (k : ℕ) → (z : ℕ) →
    CycleListVert (List.replicate (k + 1) 3) ⊕ Fin 2 → ℕ
  | 0, z => Sum.elim (Sum.elim (fun i : Fin 3 ↦ z * ![1, 3, 4] i) Empty.elim)
      (fun j : Fin 2 ↦ z * ![5, 7] j)
  | k + 1, z =>
      fun x ↦ match x with
      | .inl (.inl i) =>
          ![c3SpecialSeq k z (.inr 0), c3SpecialSeq k z (.inr 1),
            c3SpecialSeq k z (.inr 0) + c3SpecialSeq k z (.inr 1)] i
      | .inl (.inr v) => c3SpecialSeq k z (.inl v)
      | .inr j =>
          ![2 * c3SpecialSeq k z (.inr 0) + c3SpecialSeq k z (.inr 1),
            c3SpecialSeq k z (.inr 0) + 2 * c3SpecialSeq k z (.inr 1)] j

/-- Recurrence `g(1) = 1`, `g(k + 2) = 3 * g(k + 1) + 2` for the smallest label of the `k`-th
triangle in `c3SpecialSeq` at `z = 1` (with `g(0) = 0`), satisfying `g(k) = 2 * 3^(k - 1) - 1`. -/
@[expose]
def c3SpecialMin : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 3 * c3SpecialMin (k + 1) + 2

@[simp]
theorem c3SpecialMin_zero : c3SpecialMin 0 = 0 := rfl

@[simp]
theorem c3SpecialMin_one : c3SpecialMin 1 = 1 := rfl

@[simp]
theorem c3SpecialMin_add_two (k : ℕ) : c3SpecialMin (k + 2) = 3 * c3SpecialMin (k + 1) + 2 := rfl

/-- Closed form `c3SpecialMin k = 2 * 3^(k - 1) - 1` for all `k ≥ 1`. -/
theorem c3SpecialMin_eq (k : ℕ) (hk : 1 ≤ k) : c3SpecialMin k = 2 * 3 ^ (k - 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpow : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
    rw [c3SpecialMin_add_two, ih (by omega)]
    rw [show m + 1 - 1 = m from by omega, show m + 1 + 1 - 1 = m + 1 from by omega, Nat.pow_succ]
    omega

/-- For every `k : ℕ` and positive scaling factor `z > 0`, `c3SpecialSeq k z` is a valid
`2`-isolate sum labelling of `cycleListGraph (List.replicate (k + 1) 3) ⊕g ⊥₂` satisfying `HasNTAP`
with isolate labels `(2 * 3^(k + 1) - 1) * z` and `(2 * 3^(k + 1) + 1) * z`. -/
theorem isSumLabeling_c3SpecialSeq {k z : ℕ} (hz : 0 < z) :
    IsSumLabeling (cycleListGraph (List.replicate (k + 1) 3) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (c3SpecialSeq k z) ∧
    HasNTAP (Set.range (c3SpecialSeq k z)) ∧
    (∀ v : CycleListVert (List.replicate (k + 1) 3),
      c3SpecialSeq k z (.inl v) < c3SpecialSeq k z (.inr 0)) ∧
    c3SpecialSeq k z (.inr 0) = (2 * 3 ^ (k + 1) - 1) * z ∧
    c3SpecialSeq k z (.inr 1) = (2 * 3 ^ (k + 1) + 1) * z := by
  have hdata : ∀ m : ℕ,
      IsSumLabeling (cycleListGraph (List.replicate (m + 1) 3) ⊕g (⊥ : SimpleGraph (Fin 2)))
        (c3SpecialSeq m z) ∧
      (∀ v, c3SpecialSeq m z (.inl v) < c3SpecialSeq m z (.inr 0)) ∧
      c3SpecialSeq m z (.inr 0) < c3SpecialSeq m z (.inr 1) ∧
      c3SpecialSeq m z (.inr 1) - c3SpecialSeq m z (.inr 0) ∉
        Set.range (c3SpecialSeq m z ∘ Sum.inl) ∧
      c3SpecialSeq m z (.inr 1) ≠ 2 * c3SpecialSeq m z (.inr 0) ∧
      HasNTAP (Set.range (c3SpecialSeq m z)) ∧
      c3SpecialSeq m z (.inr 0) = (2 * 3 ^ (m + 1) - 1) * z ∧
      c3SpecialSeq m z (.inr 1) = (2 * 3 ^ (m + 1) + 1) * z := by
    intro m
    induction m with
    | zero =>
      have hmul := isSumLabeling_c3BaseLabel.mul_const hz
      let iso : (cycleListGraph (List.replicate 1 3) ⊕g (⊥ : SimpleGraph (Fin 2))) ≃g
          (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 2))) :=
        Iso.sumCongr (cycleListGraphSingletonIso 3) Iso.refl
      have hcomp : c3SpecialSeq 0 z = (fun x ↦ z * c3BaseLabel x) ∘ iso := by
        ext ((i | e) | j)
        · rfl
        · exact e.elim
        · induction j using fin2_cases <;> rfl
      have his0 :
          IsSumLabeling (cycleListGraph (List.replicate 1 3) ⊕g (⊥ : SimpleGraph (Fin 2)))
            (c3SpecialSeq 0 z) := by
        rw [hcomp]
        exact ((Iso.isSumLabeling_comp_iff iso)).mpr hmul
      have hntap0 : HasNTAP (Set.range (c3SpecialSeq 0 z)) := by
        have h1 : Set.range (c3SpecialSeq 0 z) =
            (fun n ↦ z * n) '' Set.range c3BaseLabel := by
          ext n
          constructor
          · rintro ⟨(i | e) | j, rfl⟩
            · exact ⟨_, ⟨.inl i, rfl⟩, rfl⟩
            · exact e.elim
            · exact ⟨_, ⟨.inr j, rfl⟩, rfl⟩
          · rintro ⟨n', ⟨i | j, rfl⟩, rfl⟩
            · exact ⟨.inl (.inl i), rfl⟩
            · exact ⟨.inr j, rfl⟩
        rw [h1]
        exact c3BaseLabel_invariants.2.2.2.2.image_mul hz
      have h0 : c3SpecialSeq 0 z (.inr 0) = 5 * z := by
        change z * (![5, 7] (0 : Fin 2)) = 5 * z; simp [Nat.mul_comm]
      have h1 : c3SpecialSeq 0 z (.inr 1) = 7 * z := by
        change z * (![5, 7] (1 : Fin 2)) = 7 * z; simp [Nat.mul_comm]
      refine ⟨his0, ?_, ?_, ?_, ?_, hntap0, h0, h1⟩
      · rintro (i | e)
        · rw [h0]
          induction i using fin3_cases <;>
            [change z * 1 < 5 * z; change z * 3 < 5 * z; change z * 4 < 5 * z] <;> omega
        · exact e.elim
      · rw [h0, h1]; omega
      · rintro ⟨i | e, hi⟩
        · rw [h0, h1] at hi
          dsimp only [Function.comp_apply] at hi
          induction i using fin3_cases <;>
            [change z * 1 = 7 * z - 5 * z at hi;
             change z * 3 = 7 * z - 5 * z at hi;
             change z * 4 = 7 * z - 5 * z at hi] <;> omega
        · exact e.elim
      · rw [h0, h1]; omega
    | succ m ih =>
      obtain ⟨hval, hlt0, h01, hdiff, hne2, hntap, hi0, hi1⟩ := ih
      have hstep := isSumLabeling_c3ChainLabel hval hlt0 h01 hdiff hne2
      have hntap_chain := c3ChainLabel_hasNTAP hval hlt0 h01 hntap
      let isoCycle : cycleListGraph (List.replicate (m + 2) 3) ≃g
          (cycleListGraph (List.replicate (m + 1) 3) ⊕g cycleGraph 3) :=
        Iso.sumComm
      let iso : (cycleListGraph (List.replicate (m + 2) 3) ⊕g (⊥ : SimpleGraph (Fin 2))) ≃g
          ((cycleListGraph (List.replicate (m + 1) 3) ⊕g cycleGraph 3) ⊕g
            (⊥ : SimpleGraph (Fin 2))) :=
        Iso.sumCongr isoCycle Iso.refl
      have hcomp : c3SpecialSeq (m + 1) z = c3ChainLabel (c3SpecialSeq m z) ∘ iso := by
        ext ((i | v) | j)
        · induction i using fin3_cases <;> rfl
        · rfl
        · induction j using fin2_cases <;> rfl
      have his1 :
          IsSumLabeling (cycleListGraph (List.replicate (m + 2) 3) ⊕g (⊥ : SimpleGraph (Fin 2)))
            (c3SpecialSeq (m + 1) z) := by
        rw [hcomp]
        exact ((Iso.isSumLabeling_comp_iff iso)).mpr hstep.1
      have hrange_eq : Set.range (c3SpecialSeq (m + 1) z) =
          Set.range (c3ChainLabel (c3SpecialSeq m z)) := by
        rw [hcomp]
        ext n
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨iso x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨iso.symm x, by simp⟩
      have hpow : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      set Q := 3 ^ (m + 1) * z
      have hQ : z ≤ Q := Nat.le_mul_of_pos_left z (by omega)
      have hpow_z : 3 ^ (m + 2) * z = 3 * Q := by
        rw [show m + 2 = (m + 1) + 1 from rfl, Nat.pow_succ]; ring
      have hi0_q : c3SpecialSeq m z (.inr 0) = 2 * Q - z := by
        rw [hi0, Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
      have hi1_q : c3SpecialSeq m z (.inr 1) = 2 * Q + z := by
        rw [hi1, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hi0' : c3SpecialSeq (m + 1) z (.inr 0) = (2 * 3 ^ (m + 2) - 1) * z := by
        change 2 * c3SpecialSeq m z (.inr 0) + c3SpecialSeq m z (.inr 1) = _
        rw [hi0_q, hi1_q, Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, hpow_z]
        omega
      have hi1' : c3SpecialSeq (m + 1) z (.inr 1) = (2 * 3 ^ (m + 2) + 1) * z := by
        change c3SpecialSeq m z (.inr 0) + 2 * c3SpecialSeq m z (.inr 1) = _
        rw [hi0_q, hi1_q, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, hpow_z]
        omega
      refine ⟨his1, ?_, hstep.2.2.1, ?_, hstep.2.2.2.2, hrange_eq ▸ hntap_chain, hi0', hi1'⟩
      · rintro (i | v)
        · exact hstep.2.1 (.inr i)
        · exact hstep.2.1 (.inl v)
      · rintro ⟨i | v, hi⟩
        · exact hstep.2.2.2.1 ⟨.inr i, hi⟩
        · exact hstep.2.2.2.1 ⟨.inl v, hi⟩
  obtain ⟨hval, hlt0, _, _, _, hntap, hi0, hi1⟩ := hdata k
  exact ⟨hval, hntap, hlt0, hi0, hi1⟩

end TriangleChaining

/-! ### 2. General Fibonacci Triangle Scheme `λ'_ℓ(x, y)` (`lem:C3s`) -/

section GeneralTriangleFibScheme

/-- Left-associated recursive vertex carrier for the `ℓ`-triangle chaining scheme `λ'_ℓ(x, y)`. -/
@[expose]
def C3ChainVert : ℕ → Type
  | 0 => Empty
  | ℓ + 1 => C3ChainVert ℓ ⊕ Fin 3

/-- Finiteness instance on `C3ChainVert ℓ`. -/
instance instFiniteC3ChainVert : (ℓ : ℕ) → Finite (C3ChainVert ℓ)
  | 0 => inferInstanceAs (Finite Empty)
  | ℓ + 1 =>
    let _ := instFiniteC3ChainVert ℓ
    inferInstanceAs (Finite (C3ChainVert ℓ ⊕ Fin 3))

/-- Disjoint union of `ℓ` triangles built left-associatively to match `c3ChainLabel`. -/
@[expose]
def c3ChainGraph : (ℓ : ℕ) → SimpleGraph (C3ChainVert ℓ)
  | 0 => ⊥
  | ℓ + 1 => c3ChainGraph ℓ ⊕g cycleGraph 3

@[simp]
theorem c3ChainGraph_succ_adj {ℓ : ℕ} (u v : C3ChainVert ℓ ⊕ Fin 3) :
    (c3ChainGraph (ℓ + 1)).Adj u v ↔ (c3ChainGraph ℓ ⊕g cycleGraph 3).Adj u v := Iff.rfl

/-- Canonical graph isomorphism between `c3ChainGraph ℓ` and
`cycleListGraph (List.replicate ℓ 3)`. -/
@[expose]
def c3ChainGraphIso : (ℓ : ℕ) → c3ChainGraph ℓ ≃g cycleListGraph (List.replicate ℓ 3)
  | 0 => Iso.refl
  | ℓ + 1 =>
    let eCons : (cycleGraph 3 ⊕g cycleListGraph (List.replicate ℓ 3)) ≃g
        cycleListGraph (List.replicate (ℓ + 1) 3) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ (cycleListGraph_cons_adj a b).symm }
    (Iso.sumCongr (c3ChainGraphIso ℓ) Iso.refl).trans (Iso.sumComm.trans eCons)

/-- General two-parameter triangle Fibonacci scheme `λ'_ℓ(x, y)` starting from `(x, x + y)` at
`ℓ = 0` and iteratively applying `c3ChainLabel` across `ℓ` triangles:
`(x, x + y, 2x + y; 3x + y, 3x + 2y, 6x + 3y; 9x + 4y, 9x + 5y, 18x + 9y; ...)`. -/
@[expose]
def c3FibScheme : (ℓ : ℕ) → (x y : ℕ) → C3ChainVert ℓ ⊕ Fin 2 → ℕ
  | 0, x, y => Sum.elim Empty.elim ![x, x + y]
  | ℓ + 1, x, y => c3ChainLabel (c3FibScheme ℓ x y)

theorem c3FibScheme_zero_apply (x y : ℕ) (z : C3ChainVert 0 ⊕ Fin 2) :
    c3FibScheme 0 x y z = Sum.elim Empty.elim ![x, x + y] z := rfl

theorem c3FibScheme_succ_apply (ℓ x y : ℕ) (z : C3ChainVert (ℓ + 1) ⊕ Fin 2) :
    c3FibScheme (ℓ + 1) x y z = c3ChainLabel (c3FibScheme ℓ x y) z := rfl

@[simp]
theorem c3FibScheme_zero_inr (x y : ℕ) (i : Fin 2) :
    c3FibScheme 0 x y (.inr i) = ![x, x + y] i := rfl

@[simp]
theorem c3FibScheme_succ_inr (ℓ x y : ℕ) (i : Fin 2) :
    c3FibScheme (ℓ + 1) x y (.inr i) =
      ![2 * c3FibScheme ℓ x y (.inr 0) + c3FibScheme ℓ x y (.inr 1),
        c3FibScheme ℓ x y (.inr 0) + 2 * c3FibScheme ℓ x y (.inr 1)] i := rfl

private lemma three_pow_odd (ℓ : ℕ) : 3 ^ ℓ % 2 = 1 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Closed-form isolate formulas `3^ℓ * x + (3^ℓ / 2) * y` (`= 3^ℓ * x + ⌊3^ℓ / 2⌋ * y`) and
`3^ℓ * x + ((3^ℓ + 1) / 2) * y` (`= 3^ℓ * x + ⌈3^ℓ / 2⌉ * y`) for `c3FibScheme ℓ x y`. -/
theorem c3FibScheme_isolates (ℓ x y : ℕ) :
    c3FibScheme ℓ x y (.inr 0) = 3 ^ ℓ * x + (3 ^ ℓ / 2) * y ∧
      c3FibScheme ℓ x y (.inr 1) = 3 ^ ℓ * x + ((3 ^ ℓ + 1) / 2) * y := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hodd := three_pow_odd ℓ
    have hdiv1 : 3 ^ (ℓ + 1) / 2 = 3 * (3 ^ ℓ / 2) + 1 := by rw [Nat.pow_succ]; omega
    have hdiv2 : (3 ^ (ℓ + 1) + 1) / 2 = 3 * (3 ^ ℓ / 2) + 2 := by rw [Nat.pow_succ]; omega
    have hceil : (3 ^ ℓ + 1) / 2 = 3 ^ ℓ / 2 + 1 := by omega
    rw [c3FibScheme_succ_inr, c3FibScheme_succ_inr, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_zero, ih.1, ih.2, hdiv1, hdiv2, hceil, Nat.pow_succ]
    constructor <;> ring

/-- At `(x, y) = (1, 1)` and `ℓ = 1` triangle, `c3FibScheme 1 1 1` assigns `(1, 2, 3)` to `C₃` and
`(4, 5)` to the two isolates, which fails `IsSumLabeling` because `1 + 4 = 5` creates a spurious
edge between vertex `0` and isolate `0`. -/
theorem not_isSumLabeling_c3FibScheme_one_one :
    ¬ IsSumLabeling (c3ChainGraph 1 ⊕g (⊥ : SimpleGraph (Fin 2))) (c3FibScheme 1 1 1) := by
  intro hf
  have hadj := hf.adj_of_add_eq (u := .inl (.inr 0)) (v := .inr 0) (w := .inr 1)
    (by simp) (by decide)
  simp [sum_adj] at hadj

/-- At `(x, y) = (2, 3)` (`y ≠ x`) and `ℓ = 1` triangle, `c3FibScheme 1 2 3` assigns `(2, 5, 7)` to
`C₃` and `(9, 12)` to the two isolates, which is a valid `2`-isolate sum labelling of `C₃ + N₂`,
yet its label set `{2, 5, 7, 9, 12}` fails `HasNTAP` because the only `3`-term arithmetic
progressions `(5, 7, 9)` and `(2, 7, 12)` have steps `2, 5 ∈ {2, 5, 7, 9, 12}`. -/
theorem c3FibScheme_two_three_valid_no_ntap :
    IsSumLabeling (c3ChainGraph 1 ⊕g (⊥ : SimpleGraph (Fin 2))) (c3FibScheme 1 2 3) ∧
      ¬ HasNTAP (Set.range (c3FibScheme 1 2 3)) := by
  have hf0 : IsSumLabeling ((⊥ : SimpleGraph Empty) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (c3FibScheme 0 2 3) := by
    refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (e | i)
      · exact e.elim
      · fin_cases i <;> decide
    · rintro (e | i) (e' | j) heq
      · exact e.elim
      · exact e.elim
      · exact e'.elim
      · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd heq (by decide)
    · intro e; exact e.elim
    · intro e; exact e.elim
    · intro i j hij z hz
      rcases z with e | k
      · exact e.elim
      · fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first | exact hij rfl | exact absurd hz (by decide)
  have hstep := isSumLabeling_c3ChainLabel hf0 (fun e ↦ e.elim) (by decide)
    (by rintro ⟨e, _⟩; exact e.elim) (by decide)
  refine ⟨hstep.1, ?_⟩
  have hmem_vals : ∀ n ∈ Set.range (c3FibScheme 1 2 3),
      n = 2 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 12 := by
    rintro n ⟨(e | u) | i, rfl⟩
    · exact e.elim
    · fin_cases u <;> decide
    · fin_cases i <;> decide
  rintro ⟨a, d, hd, ha, had, ha2d, hdnot⟩
  have h2_in : 2 ∈ Set.range (c3FibScheme 1 2 3) := ⟨.inl (.inr 0), rfl⟩
  have h5_in : 5 ∈ Set.range (c3FibScheme 1 2 3) := ⟨.inl (.inr 1), rfl⟩
  have ha_c := hmem_vals a ha
  have had_c := hmem_vals (a + d) had
  have ha2d_c := hmem_vals (a + 2 * d) ha2d
  have hd_eq : d = 2 ∨ d = 5 := by omega
  rcases hd_eq with rfl | rfl
  · exact hdnot h2_in
  · exact hdnot h5_in

/-- For every `ℓ : ℕ` and positive integers `x, y ≥ 1` with `y ≠ x`, `c3FibScheme ℓ x y` is a valid
`2`-isolate sum labelling of `c3ChainGraph ℓ ⊕g ⊥₂`. -/
theorem isSumLabeling_c3FibScheme_of_ne (ℓ : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hne : y ≠ x) :
    IsSumLabeling (c3ChainGraph ℓ ⊕g (⊥ : SimpleGraph (Fin 2))) (c3FibScheme ℓ x y) := by
  have hall : ∀ m : ℕ,
      IsSumLabeling (c3ChainGraph m ⊕g (⊥ : SimpleGraph (Fin 2))) (c3FibScheme m x y) ∧
      (∀ v : C3ChainVert m, c3FibScheme m x y (.inl v) < c3FibScheme m x y (.inr 0)) ∧
      c3FibScheme m x y (.inr 0) < c3FibScheme m x y (.inr 1) ∧
      c3FibScheme m x y (.inr 1) - c3FibScheme m x y (.inr 0) ∉
        Set.range (c3FibScheme m x y ∘ Sum.inl) ∧
      c3FibScheme m x y (.inr 1) ≠ 2 * c3FibScheme m x y (.inr 0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, fun e ↦ e.elim, ?_, ?_, ?_⟩
      · rintro (e | i)
        · exact e.elim
        · induction i using fin2_cases <;> simp <;> omega
      · rintro (e | i) (e' | j) heq
        · exact e.elim
        · exact e.elim
        · exact e'.elim
        · induction i using fin2_cases <;> induction j using fin2_cases <;>
            simp at heq <;> first | rfl | omega
      · intro e; exact e.elim
      · intro e; exact e.elim
      · intro i j hij z hz
        rcases z with e | k
        · exact e.elim
        · induction i using fin2_cases <;> induction j using fin2_cases <;>
            induction k using fin2_cases <;>
            first | exact absurd rfl hij | (simp at hz; omega)
      · simp; omega
      · rintro ⟨e, _⟩; exact e.elim
      · simp; omega
    | succ m ih =>
      exact isSumLabeling_c3ChainLabel ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
  exact (hall ℓ).1

/-- For every `k : ℕ` (`k + 1` triangles) and scaling parameter `z ≥ 1`, the specialized Fibonacci
triangle scheme `c3SpecialSeq k z` (`= λ'_{k+1}(z, 2z)`) is a valid `2`-isolate sum labelling of
`cycleListGraph (List.replicate (k + 1) 3) ⊕g ⊥₂` and satisfies `HasNTAP`, with isolates
`(2 * 3^(k + 1) - 1) * z` and `(2 * 3^(k + 1) + 1) * z`. -/
theorem isSumLabeling_c3SpecialSeq_and_hasNTAP (k : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    IsSumLabeling (cycleListGraph (List.replicate (k + 1) 3) ⊕g (⊥ : SimpleGraph (Fin 2)))
      (c3SpecialSeq k z) ∧
    HasNTAP (Set.range (c3SpecialSeq k z)) ∧
    c3SpecialSeq k z (.inr 0) = (2 * 3 ^ (k + 1) - 1) * z ∧
    c3SpecialSeq k z (.inr 1) = (2 * 3 ^ (k + 1) + 1) * z := by
  obtain ⟨his, hntap, _, hi0, hi1⟩ := isSumLabeling_c3SpecialSeq hz
  exact ⟨his, hntap, hi0, hi1⟩

/-- Exponential `Ω(3^k)` lower bound `3^(k - 1) ≤ c3SpecialMin k` for every `k ≥ 1`. -/
theorem c3SpecialMin_ge_three_pow {k : ℕ} (hk : 1 ≤ k) :
    3 ^ (k - 1) ≤ c3SpecialMin k := by
  rw [c3SpecialMin_eq k hk]
  have hpow : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
  omega

/-- Every non-empty disjoint union of `k ≥ 1` triangles has sum number `2`. -/
theorem sumNumber_cycleListGraph_three_replicate {k : ℕ} (hk : 1 ≤ k) :
    sumNumber (cycleListGraph (List.replicate k 3)) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hf := (isSumLabeling_c3SpecialSeq (k := m) (z := 1) (by decide)).1
  refine le_antisymm (sumNumber_le_of_isSumLabeling hf)
    (two_le_sumNumber_cycleListGraph (by simp) fun n hn ↦ by
      rw [List.mem_replicate] at hn; omega)

end GeneralTriangleFibScheme

end Papers.arxiv_2301_02178
