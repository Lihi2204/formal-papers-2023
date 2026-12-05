module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle", arXiv:2304.03324 (v2),
   https://arxiv.org/abs/2304.03324v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PrimeUncertainty
public import Papers.arxiv_2304_03324.Uncertainty

/-!
# Additive Donoho–Stark and Tao Prime-Order Uncertainty Principles

Formalizes Section 3 of `arXiv:2304.03324v2` (*Functional
Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle*, K. Mahesh Krishna),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Additive Donoho–Stark uncertainty inequality (`DONOHO-STARK.tex`, Equation `\label{DSUPI}`,
   lines 283–286)**: for every `d : ℕ` and every nonzero signal `h ∈ ℂ^d`,
   `2√d ≤ ‖h‖₀ + ‖ĥ‖₀`, deduced from the multiplicative Donoho–Stark inequality via AM-GM (and
   reusing `ZMod.two_mul_sqrt_le_ncard_support_add_ncard_support_dft` on `ZMod d`).
2. **Tao Uncertainty Principle (`DONOHO-STARK.tex`, Theorem `(Tao Uncertainty Principle)`,
   lines 288–293)**: for every prime `p : ℕ` and every nonzero signal `h ∈ ℂ^p`,
   `2√p ≤ p + 1 ≤ ‖h‖₀ + ‖ĥ‖₀`, deduced by transporting `ZMod.tao_uncertainty_prime` along
   `ZMod.finEquiv p`.
3. **Non-vacuity and saturation witness (`p = 5`)**: the unit impulse `δ₀ = Pi.single 0 1` on
   `Fin 5 → ℂ` satisfies `‖δ₀‖₀ = 1`, `‖dftFin δ₀‖₀ = 5`, `1 + 5 = 5 + 1`, and `2√5 < 5 + 1`.

## Main declarations

* `Papers.arxiv_2304_03324.donoho_stark_add_uncertainty_zmod`: additive Donoho–Stark inequality
  for `ZMod.dft` on `ZMod d → ℂ` (`[NeZero d]`).
* `Papers.arxiv_2304_03324.donoho_stark_add_uncertainty`: additive Donoho–Stark inequality on
  `EuclideanSpace ℂ (Fin d)` for every `d : ℕ`.
* `Papers.arxiv_2304_03324.donoho_stark_add_uncertainty_dft`: additive Donoho–Stark inequality
  for `dftFin` on `Fin d → ℂ` for every `d : ℕ` (`DONOHO-STARK.tex`, Equation `\label{DSUPI}`).
* `Papers.arxiv_2304_03324.two_mul_sqrt_le_add_one`: elementary bound `2 * Real.sqrt p ≤ p + 1`.
* `Papers.arxiv_2304_03324.tao_uncertainty_zmod`: Tao prime-order uncertainty principle on
  `ZMod p → ℂ` with `ℕ` support inequality.
* `Papers.arxiv_2304_03324.tao_uncertainty_zmod_real`: `ℝ`-cast version of
  `tao_uncertainty_zmod`.
* `Papers.arxiv_2304_03324.tao_uncertainty_dft_nat`: Tao prime-order uncertainty principle for
  `dftFin` on `Fin p → ℂ` in `ℕ`.
* `Papers.arxiv_2304_03324.tao_uncertainty_dft`: Tao uncertainty principle for `dftFin` on
  `Fin p → ℂ` matching `DONOHO-STARK.tex` lines 288–293 verbatim.
* `Papers.arxiv_2304_03324.tao_uncertainty`: Tao uncertainty principle on
  `EuclideanSpace ℂ (Fin p)`.
* `Papers.arxiv_2304_03324.tao_uncertainty_witness_fin_five`: non-vacuity and saturation witness
  at `p = 5` for `Pi.single 0 (1 : ℂ) : Fin 5 → ℂ`.

## Source correspondence

* `DONOHO-STARK.tex`, Section 3 (`Open problem`), Equation `\label{DSUPI}` (lines 283–286) and
  `Theorem (Tao Uncertainty Principle)` (lines 288–293). (Lines 294–297 pose an open problem on
  Banach-space analogues.)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_03324

section AdditiveDonohoStark

/-- **Additive Donoho–Stark Inequality on `ZMod d`** (`DONOHO-STARK.tex`, Equation `\label{DSUPI}`):
for every `[NeZero d]` and every nonzero `h : ZMod d → ℂ`,
`2 * Real.sqrt d ≤ ‖h‖₀ + ‖ZMod.dft h‖₀`. -/
theorem donoho_stark_add_uncertainty_zmod (d : ℕ) [NeZero d] (h : ZMod d → ℂ) (hh : h ≠ 0) :
    2 * Real.sqrt d ≤
      ((Function.support h).ncard : ℝ) + ((Function.support (ZMod.dft h)).ncard : ℝ) :=
  ZMod.two_mul_sqrt_le_ncard_support_add_ncard_support_dft hh

private lemma two_mul_sqrt_le_add_of_le_mul_sq {d a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : d ≤ a * b) (h2 : a * b ≤ ((a + b) / 2) ^ 2) :
    2 * Real.sqrt d ≤ a + b := by
  have hsq : d ≤ ((a + b) / 2) ^ 2 := h1.trans h2
  have hhalf : 0 ≤ (a + b) / 2 := by positivity
  have hsqrt : Real.sqrt d ≤ (a + b) / 2 := Real.sqrt_le_iff.mpr ⟨hhalf, hsq⟩
  linarith

/-- **Additive Donoho–Stark Inequality on `EuclideanSpace ℂ (Fin d)`** (`DONOHO-STARK.tex`,
Equation `\label{DSUPI}`, lines 283–286): for every `d : ℕ` and every nonzero
`h : EuclideanSpace ℂ (Fin d)`, `2 * Real.sqrt d ≤ ‖h‖₀ + ‖ĥ‖₀`, deduced from
`donoho_stark_uncertainty` via the AM-GM bound. -/
theorem donoho_stark_add_uncertainty (d : ℕ) (h : EuclideanSpace ℂ (Fin d)) (hh : h ≠ 0) :
    2 * Real.sqrt d ≤
      ((EuclideanSpace.basisFun (Fin d) ℂ).supportCard h : ℝ) +
        ((fourierOrthonormalBasisFin d).supportCard h : ℝ) := by
  have hds := donoho_stark_uncertainty d h hh
  exact two_mul_sqrt_le_add_of_le_mul_sq (Nat.cast_nonneg _) (Nat.cast_nonneg _) hds.1 hds.2

/-- **Additive Donoho–Stark Inequality in explicit coordinate form** (`DONOHO-STARK.tex`, Equation
`\label{DSUPI}`, lines 284–286): for every `d : ℕ` and every nonzero `h : Fin d → ℂ`,
`2 * Real.sqrt d ≤ ‖h‖₀ + ‖dftFin h‖₀`, deduced from `donoho_stark_uncertainty_dft`. -/
theorem donoho_stark_add_uncertainty_dft (d : ℕ) (h : Fin d → ℂ) (hh : h ≠ 0) :
    2 * Real.sqrt d ≤
      ((Function.support h).ncard : ℝ) + ((Function.support (dftFin h)).ncard : ℝ) := by
  have hds := donoho_stark_uncertainty_dft d h hh
  exact two_mul_sqrt_le_add_of_le_mul_sq (Nat.cast_nonneg _) (Nat.cast_nonneg _) hds.1 hds.2

end AdditiveDonohoStark

section TaoUncertainty

/-- Elementary inequality `2 * Real.sqrt p ≤ (p : ℝ) + 1` for every `p : ℕ`. -/
theorem two_mul_sqrt_le_add_one (p : ℕ) : 2 * Real.sqrt p ≤ (p : ℝ) + 1 := by
  have hhalf : 0 ≤ ((p : ℝ) + 1) / 2 := by positivity
  have hsq : (p : ℝ) ≤ (((p : ℝ) + 1) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) - 1)]
  have hsqrt : Real.sqrt p ≤ ((p : ℝ) + 1) / 2 := Real.sqrt_le_iff.mpr ⟨hhalf, hsq⟩
  linarith

/-- **Tao Uncertainty Principle on `ZMod p`** (`DONOHO-STARK.tex`, lines 288–293): for every prime
`p : ℕ` and every nonzero `h : ZMod p → ℂ`,
`2 * Real.sqrt p ≤ p + 1` and `p + 1 ≤ ‖h‖₀ + ‖ZMod.dft h‖₀` in `ℕ`. -/
theorem tao_uncertainty_zmod {p : ℕ} [Fact (Nat.Prime p)] (h : ZMod p → ℂ) (hh : h ≠ 0) :
    2 * Real.sqrt p ≤ (p : ℝ) + 1 ∧
      p + 1 ≤ (Function.support h).ncard + (Function.support (ZMod.dft h)).ncard :=
  ⟨two_mul_sqrt_le_add_one p, ZMod.tao_uncertainty_prime hh⟩

/-- **Tao Uncertainty Principle on `ZMod p` (real-valued form)** (`DONOHO-STARK.tex`,
lines 288–293): `2 * Real.sqrt p ≤ (p : ℝ) + 1 ≤ ‖h‖₀ + ‖ZMod.dft h‖₀`. -/
theorem tao_uncertainty_zmod_real {p : ℕ} [Fact (Nat.Prime p)] (h : ZMod p → ℂ) (hh : h ≠ 0) :
    2 * Real.sqrt p ≤ (p : ℝ) + 1 ∧
      (p : ℝ) + 1 ≤
        ((Function.support h).ncard : ℝ) + ((Function.support (ZMod.dft h)).ncard : ℝ) := by
  have htao := tao_uncertainty_zmod h hh
  exact ⟨htao.1, by exact_mod_cast htao.2⟩

/-- **Tao Uncertainty Principle for `dftFin` in `ℕ`**: for every prime `p : ℕ` and every nonzero
`h : Fin p → ℂ`, `p + 1 ≤ ‖h‖₀ + ‖dftFin h‖₀`, transported from `ZMod.tao_uncertainty_prime`
along `(ZMod.finEquiv p).toEquiv`. -/
theorem tao_uncertainty_dft_nat {p : ℕ} (hp : p.Prime) (h : Fin p → ℂ) (hh : h ≠ 0) :
    p + 1 ≤ (Function.support h).ncard + (Function.support (dftFin h)).ncard := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  let hZ : ZMod p → ℂ := fun j ↦ h (e.symm j)
  have hhZ : hZ ≠ 0 := by
    intro h0
    apply hh
    ext i
    have hi : h (e.symm (e i)) = 0 := congrFun h0 (e i)
    rwa [e.symm_apply_apply] at hi
  have hsupp : (Function.support hZ).ncard = (Function.support h).ncard := by
    have hset : Function.support hZ = e '' Function.support h := by
      ext j
      refine ⟨fun hj ↦ ⟨e.symm j, hj, e.apply_symm_apply j⟩, ?_⟩
      · rintro ⟨i, hi, rfl⟩
        rw [Function.mem_support]
        dsimp only [hZ]
        rw [e.symm_apply_apply]
        exact hi
    rw [hset, Set.ncard_image_of_injective _ e.injective]
  have hdft (k : Fin p) : dftFin h k = ZMod.dft hZ (e k) := dftFin_eq_zmod_dft h k
  have hsupp_dft :
      (Function.support (ZMod.dft hZ)).ncard = (Function.support (dftFin h)).ncard := by
    have hset : Function.support (ZMod.dft hZ) = e '' Function.support (dftFin h) := by
      ext j
      refine ⟨fun hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩, ?_⟩
      · rw [Function.mem_support, hdft, e.apply_symm_apply]
        exact hj
      · rintro ⟨i, hi, rfl⟩
        rw [Function.mem_support, ← hdft]
        exact hi
    rw [hset, Set.ncard_image_of_injective _ e.injective]
  have htao := (tao_uncertainty_zmod hZ hhZ).2
  rwa [hsupp, hsupp_dft] at htao

/-- **Tao Uncertainty Principle** (`DONOHO-STARK.tex`, Theorem `(Tao Uncertainty Principle)`,
lines 288–293): for every prime `p : ℕ` and every nonzero `h : Fin p → ℂ`,
`2 * Real.sqrt p ≤ (p : ℝ) + 1 ≤ ‖h‖₀ + ‖dftFin h‖₀`. -/
theorem tao_uncertainty_dft {p : ℕ} (hp : p.Prime) (h : Fin p → ℂ) (hh : h ≠ 0) :
    2 * Real.sqrt p ≤ (p : ℝ) + 1 ∧
      (p : ℝ) + 1 ≤
        ((Function.support h).ncard : ℝ) + ((Function.support (dftFin h)).ncard : ℝ) :=
  ⟨two_mul_sqrt_le_add_one p, by exact_mod_cast tao_uncertainty_dft_nat hp h hh⟩

/-- **Tao Uncertainty Principle on `EuclideanSpace ℂ (Fin p)`** (`DONOHO-STARK.tex`, lines 288–293):
for every prime `p : ℕ` and every nonzero `h : EuclideanSpace ℂ (Fin p)`,
`2 * Real.sqrt p ≤ (p : ℝ) + 1` and `(p : ℝ) + 1` is bounded above by the sum of canonical and
Fourier support cardinalities. -/
theorem tao_uncertainty {p : ℕ} (hp : p.Prime) (h : EuclideanSpace ℂ (Fin p)) (hh : h ≠ 0) :
    2 * Real.sqrt p ≤ (p : ℝ) + 1 ∧
      (p : ℝ) + 1 ≤
        ((EuclideanSpace.basisFun (Fin p) ℂ).supportCard h : ℝ) +
          ((fourierOrthonormalBasisFin p).supportCard h : ℝ) := by
  have hh0 : WithLp.ofLp h ≠ 0 := fun h0 ↦ hh (by ext i; exact congrFun h0 i)
  have htao := tao_uncertainty_dft hp (WithLp.ofLp h) hh0
  rw [OrthonormalBasis.supportCard_eq_ncard_support (EuclideanSpace.basisFun (Fin p) ℂ),
    fourierOrthonormalBasisFin_supportCard_eq_ncard_dftFin]
  exact htao

/-- Non-vacuity and saturation witness for `tao_uncertainty_dft` at `p = 5`: the unit impulse
`h = Pi.single 0 (1 : ℂ) : Fin 5 → ℂ` satisfies `h ≠ 0`, `‖h‖₀ = 1`, `‖dftFin h‖₀ = 5`,
`1 + 5 = 5 + 1`, and `2 * Real.sqrt 5 < 5 + 1`. -/
theorem tao_uncertainty_witness_fin_five :
    let h : Fin 5 → ℂ := Pi.single 0 (1 : ℂ)
    Nat.Prime 5 ∧
      h ≠ 0 ∧
      (Function.support h).ncard = 1 ∧
      (Function.support (dftFin h)).ncard = 5 ∧
      ((Function.support h).ncard : ℝ) + ((Function.support (dftFin h)).ncard : ℝ) =
        (5 : ℝ) + 1 ∧
      2 * Real.sqrt 5 < (5 : ℝ) + 1 := by
  let h : Fin 5 → ℂ := Pi.single 0 (1 : ℂ)
  have hp : Nat.Prime 5 := by decide
  have hh : h ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [h] using congrFun h0 0)
  have hsupp : (Function.support h).ncard = 1 := by
    have hset : Function.support h = {0} := by
      ext k
      by_cases hk : k = 0 <;> simp [h, hk]
    rw [hset, Set.ncard_singleton]
  have hdft : ∀ k : Fin 5, dftFin h k = 1 := fun k ↦ by
    have h0C : ((0 : Fin 5) : ℂ) = 0 := Nat.cast_zero
    rw [dftFin_def, Finset.sum_eq_single (0 : Fin 5)]
    · dsimp only [h]
      rw [Pi.single_eq_same, one_mul, h0C, mul_zero, zero_mul, zero_div, Complex.exp_zero]
    · intro j _ hj
      dsimp only [h]
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hsupp_dft : (Function.support (dftFin h)).ncard = 5 := by
    have hset : Function.support (dftFin h) = Set.univ := by
      ext k
      exact ⟨fun _ ↦ Set.mem_univ k, fun _ ↦ by
        rw [Function.mem_support, hdft k]
        exact one_ne_zero⟩
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum :
      ((Function.support h).ncard : ℝ) + ((Function.support (dftFin h)).ncard : ℝ) =
        (5 : ℝ) + 1 := by
    rw [hsupp, hsupp_dft]
    norm_num
  have hstrict : 2 * Real.sqrt 5 < (5 : ℝ) + 1 := by
    have hlt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨hp, hh, hsupp, hsupp_dft, hsum, hstrict⟩

end TaoUncertainty

end Papers.arxiv_2304_03324
