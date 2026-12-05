# Formalization of `arXiv:2302.05171`

Lean 4 (`v4.36.0`) formalization of H. E. Bez, *"The Coxeter symmetries of high-level general sequential computation in the invertible-digital and quantum domains"* (`arXiv:2302.05171`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *The Coxeter symmetries of high-level general sequential computation in the invertible-digital and quantum domains*
- **Author(s)**: Helmut Bez
- **Copyright**: Copyright © 2023 Helmut Bez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.05171 (`arXiv:2302.05171`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

- **Sections 3 and 4 (2-step invertible computation)**: All unconditional algebraic identities (general inversion `f̂`, extended involutions `φ` and `γ`, Lemmas 1–9 `FGL1`–`FGL9`, Corollaries 1, 2, and 5, and the explicit subgroup listings of `C_{γ, φ}`, `C_{φ, γ}`, and `G_{2s}`) are proved without extra assumptions. The exact order-`4`, order-`8`, dihedral (`D₈`), and rank-2 Coxeter isomorphism claims (Proposition 1 `Prop1`, Corollaries 3–4, Lemmas `FGL13`–`FGL14`, Section 4.4) require the sharp non-degeneracy condition `IsNonDegenerateTwoStep f g` (`∃ x y, g (y + f x) ≠ g y`); we prove both exact `↔` characterizations and repaired statements together with a concrete non-invertible counterexample and a non-invertible witness.
- **Section 5 (`3`-step and `n`-step invertible computation)**: All sound constructions, sequential evaluation formulas, Coxeter relation families `R₁`, `R₂`, and `R₃`, canonical surjective Coxeter quotient homomorphisms, and the sharp universal bound `|G_{3s}| ≤ 128` are proved unconditionally. The Coxeter presentation isomorphism claims for `n = 3` (`main.tex:514–518`) and general `n ≥ 3` (`main.tex:541–561`) are **refuted** (see `## Refuted Key Results` below).
- **Section 6 (Quantum sequential processing)**: We establish the canonical `ℂ`-linear equivalence between the tensor-product qubit space `⨂^p ℂ²` and `Cslib.Quantum.Qubits p`, prove all explicit basis actions and the quantum evaluation identity `U_{γ ∘ φ}|x⟩|0⟩|0⟩ = |x⟩|f(x)⟩|g(f(x))⟩` with measurement certainty `1`, prove the Section 6 Proposition giving a faithful unitary representation of `G_{2s}` in the unitary group of `⨂^{n + m + k} ℂ²`, and prove the `n`-step quantum generalization for `G_{ns}` and the induced (non-faithful for `n ≥ 3`) unitary representation of the Coxeter group.

## Refuted Key Results

- **Unnumbered Section 5.1 Coxeter-presentation claim** (unnumbered in source `arXiv:2302.05171`; indexed as Theorem S5.1 (main.tex:517), `G_{3s} ≡ ⟨φ, γ, ρ | …⟩`): disproved by `Papers.arxiv_2302_05171.refute_threeStep_coxeterPresentation` (unconditionally for every choice of widths `n₀, n₁, n₂, n₃` and Boolean functions `f, g, h`, `IsEmpty (threeStepGroup f g h ≃* (nStepCoxeterMatrix 3).Group)`). Supporting theorems: `Papers.arxiv_2302_05171.infinite_nStepCoxeterGroup`, `Papers.arxiv_2302_05171.threeStep_extra_relation` (`(ρ ∘ γ ∘ φ ∘ γ)⁴ = e`), `Papers.arxiv_2302_05171.natCard_threeStepGroup_le_128` (`|G_{3s}| ≤ 128`), and standing-hypothesis non-vacuity/sharpness witness `Papers.arxiv_2302_05171.witness_threeStep_sharp_128`.
- **Unnumbered Section 5.2 Coxeter-presentation claim** (unnumbered in source `arXiv:2302.05171`; indexed as Theorem S5.2 (main.tex:544), `G_{ns} ≡ ⟨φ₁, …, φₙ | R₁ ∪ R₂ ∪ R₃⟩`, `n ≥ 3`): disproved by `Papers.arxiv_2302_05171.refute_nStep_coxeterPresentation` (unconditionally for every `n ≥ 3`, every width tuple `d : Fin (n + 1) → ℕ`, and every sequence `F`, `IsEmpty (nStepGroup F ≃* (nStepCoxeterMatrix n).Group)`), reinforced by `Papers.arxiv_2302_05171.not_injective_nStepCoxeterToGroup`.

Downstream results not formalized (depend on refuted Section 5.1 and Section 5.2 Coxeter presentations): Any claim asserting that `G_{ns}` (`n ≥ 3`) is isomorphic to the Coxeter group presented by `R₁ ∪ R₂ ∪ R₃` in the Abstract (main.tex:76), Section 1 (main.tex:94), and Section 7 (main.tex:633), or any reading of Section 6 (main.tex:629) asserting a faithful unitary representation of that Coxeter group for `n ≥ 3`. All sound results remain formalized via `Papers.arxiv_2302_05171.nStepCoxeterToGroup`, `Papers.arxiv_2302_05171.nStepUnitaryRep`, and `Papers.arxiv_2302_05171.nStepCoxeterUnitaryRep` (`Papers.arxiv_2302_05171.not_injective_nStepCoxeterUnitaryRep`).

## Formalization Notes

1. **Clarified non-degeneracy hypothesis in Section 4 (`main.tex:340–429, 447–474`, `arXiv:2302.05171`)**:
   - Proposition 1, Corollaries 3–4 (`main.tex:352–365`), Lemma 10, Lemma 11, and Section 4.4 state that `γ ∘ φ` and `φ ∘ γ` have exact order `4`, that `C_{γ, φ}` and `C_{φ, γ}` have order `4`, and that `G_{2s}` has order `8` and is isomorphic to `D₈`.
   - From Lemma 5, `(γ ∘ φ)² = e` holds whenever `g(y ⊕ f(x)) = g(y)` for all `x ∈ 𝔹^n, y ∈ 𝔹^m`. This degeneracy can occur even for non-invertible, non-constant Boolean maps with non-invertible composite `g ∘ f` and nontrivial `φ, γ`: `Papers.arxiv_2302_05171.counterexample_twoStep_degeneracy` exhibits `f(x₀, x₁) = (x₀, 0)` and `g(y₀, y₁) = (y₁, 0)` on `𝔹² → 𝔹²`, for which `φ ≠ e`, `γ ≠ e`, `orderOf (γ ∘ φ) = 2`, `|C_{γ, φ}| = 2`, `|G_{2s}| = 4`, and `IsEmpty (twoStepGroup f g ≃* DihedralGroup 4)`.
   - The sharp necessary and sufficient condition is `Papers.arxiv_2302_05171.IsNonDegenerateTwoStep f g` (`∃ x y, g (y + f x) ≠ g y`), which characterizes `orderOf (γ ∘ φ) = 4`, `orderOf (φ ∘ γ) = 4`, `|C_{γ, φ}| = 4`, `|G_{2s}| = 8`, and `Nonempty (G_{2s} ≃* DihedralGroup 4)`. Non-vacuity under all standing non-invertibility assumptions is verified by `Papers.arxiv_2302_05171.witness_twoStep_nonDegenerate`.
2. **Statement discrepancy in Section 5 (`main.tex:514–518, 541–561`, `arXiv:2302.05171`)**:
   - Although the `n`-step generators `φ₁, …, φₙ` satisfy all defining relations `R₁ ∪ R₂ ∪ R₃` of the Coxeter matrix `nStepCoxeterMatrix n` (so `G_{ns}` is always a quotient of `(nStepCoxeterMatrix n).Group` via `Papers.arxiv_2302_05171.nStepCoxeterToGroup`), those relations do not present `G_{ns}` for any `n ≥ 3`.
   - For `n = 3`, the Coxeter diagram is `s₁ —⁴— s₂ —⁴— s₃`, which is the infinite affine Coxeter group `C̃₂` (realized on `ℤ × ℤ` by the reflections `(a, b) ↦ (a, -b)`, `(a, b) ↦ (b, a)`, and `(a, b) ↦ (2 - a, b)`, where `s₃ s₂ s₁ s₂` acts as the infinite-order translation `(a, b) ↦ (a + 2, b)`). Setting `s_j ↦ 1` for `j ≥ 3` proves `Papers.arxiv_2302_05171.infinite_nStepCoxeterGroup` for all `n ≥ 3`, whereas `G_{ns} ≤ Equiv.Perm (NStepState d)` is always finite. This unconditionally establishes the disproof theorems `Papers.arxiv_2302_05171.refute_threeStep_coxeterPresentation` (`main.tex:517`), `Papers.arxiv_2302_05171.refute_nStep_coxeterPresentation` (`main.tex:544`), `Papers.arxiv_2302_05171.not_injective_nStepCoxeterToGroup`, and the quantum consequence `Papers.arxiv_2302_05171.not_injective_nStepCoxeterUnitaryRep` (`main.tex:629`, while `Papers.arxiv_2302_05171.nStepUnitaryRep` remains faithful on `G_{ns}`). In particular, every `3`-step group satisfies `Papers.arxiv_2302_05171.threeStep_extra_relation` (`(ρ ∘ γ ∘ φ ∘ γ)⁴ = e`) and `Papers.arxiv_2302_05171.natCard_threeStepGroup_le_128` (`|G_{3s}| ≤ 128`), a sharp bound realized under all standing non-invertibility hypotheses by `Papers.arxiv_2302_05171.witness_threeStep_sharp_128`.
3. **Notation and carrier conventions**:
   - Boolean vectors `𝔹^p` are represented by `Cslib.BitString p = Fin p → Bool`, where Boolean exclusive-or `⊕` is addition `+` from Mathlib's `BooleanRing Bool` instance and `0` is the all-`false` string.
   - The paper denotes the `8`-element dihedral group by `D₈` (`main.tex:94, 400–428`); in Mathlib this is `DihedralGroup 4`, whose order is `2 · 4 = 8`.
   - In `main.tex:547`, the prose glosses `R₃` as `q ≠ p + 1` before giving the symmetric condition `|q - p| ≠ 1` in `main.tex:560`; we formalize the symmetric condition `p.val + 1 ≠ q.val ∧ q.val + 1 ≠ p.val`.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2302_05171.Defs` | Bit-string register decomposition, `generalInversion`, `phi`, `gamma`, subgroups `C_{γ, φ}`, `C_{φ, γ}`, `G_{2s}`, `IsNonDegenerateTwoStep` |
| `Papers.arxiv_2302_05171.TwoStep` | Sections 3–4: Lemmas 1–9, Corollaries 1–5, sharp characterizations of `Prop1`, `FGL13`, `FGL14`, Section 4.4 Coxeter presentation, counterexample and witness |
| `Papers.arxiv_2302_05171.NStep` | Section 5: `n`-step and `3`-step generators, evaluation, `R₁`–`R₃`, surjective Coxeter map, `|G_{3s}| ≤ 128`, infinitude and Section 5.1/5.2 refutations, sharp `|G_{3s}| = 128` witness |
| `Papers.arxiv_2302_05171.Quantum` | Section 6: `QubitTensorSpace p ≃ₗ[ℂ] Qubits p`, faithful unitary representations of `G_{2s}` and `G_{ns}`, ket actions, quantum evaluation, measurement certainty |
| `Papers.arxiv_2302_05171` | Root export module re-exporting all four submodules |
