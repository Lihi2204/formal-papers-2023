module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu Liu and Chaoping Xing, "Nonlinear codes with low redundancy",
arXiv:2310.14219 (v1, 2023), https://arxiv.org/abs/2310.14219.
Original paper copyright (c) 2023 Shu Liu and Chaoping Xing, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_14219.Construction
public import Papers.arxiv_2310_14219.Preliminaries

/-!
# Section 4 (Part 2): Case 2 ($\tau > 1$) Adversary Decoding via Dual GRS Syndromes

This module formalizes the Case 2 ($\tau = \lfloor (d - 1)/2 \rfloor > 1$) adversary error
decoding algorithm from Section 4 of Shu Liu and Chaoping Xing, *"Nonlinear codes with low
redundancy"* (`arXiv:2310.14219v1`, lines 631–641):

* The 1-indexed evaluation locus $1, 2, \dots, n \in \mathbb{Z}_\ell$ (`rsEvalPoints`,
  `rsEvalPoints_injective`).
* The dual Generalized Reed–Solomon code
  $\mathcal{A} = \mathrm{GRS}_{n, d-1}(\boldsymbol{\alpha}, \mathbf{1})^\perp$ (`dualRsCode`) and
  its $[n, n - d + 1, d]$ MDS parameters (`dualRsCode_eq_grsCode`, `dualRsCode_parameters`).
* The GRS parity-check syndrome map (`errorVec`, `grsSyndrome`,
  `mem_dualRsCode_iff_grsSyndrome_eq_zero`) and unique bounded-weight error determination
  (`eq_of_grsSyndrome_eq_of_hammingWeight_le`).
* Step 1 syndrome extraction from the nonlinear code check values via centered reduction modulo
  $(d - 1)(q - 1) + 1$ (`centeredZerothDiff`, `centeredZerothDiff_eq_sum_sub`, `extractedSyndrome`,
  `extractedSyndrome_eq_grsSyndrome`, `case_two_line_637_uncentered_mod_discrepancy`).
* Step 2 dual-GRS syndrome decoding (`adversaryDecodeCaseTwo`,
  `adversaryDecodeCaseTwo_eq_of_hammingDist_le`).

## Main declarations

* `Papers.arxiv_2310_14219.rsEvalPoints`, `Papers.arxiv_2310_14219.rsEvalPoints_injective`,
  `Papers.arxiv_2310_14219.dualRsCode`, `Papers.arxiv_2310_14219.dualRsCode_eq_grsCode`,
  `Papers.arxiv_2310_14219.dualRsCode_parameters`, `Papers.arxiv_2310_14219.errorVec`,
  `Papers.arxiv_2310_14219.grsSyndrome`,
  `Papers.arxiv_2310_14219.mem_dualRsCode_iff_grsSyndrome_eq_zero`,
  `Papers.arxiv_2310_14219.eq_of_grsSyndrome_eq_of_hammingWeight_le`.
* `Papers.arxiv_2310_14219.centeredZerothDiff`,
  `Papers.arxiv_2310_14219.centeredZerothDiff_eq_sum_sub`,
  `Papers.arxiv_2310_14219.extractedSyndrome`,
  `Papers.arxiv_2310_14219.extractedSyndrome_eq_grsSyndrome`,
  `Papers.arxiv_2310_14219.case_two_line_637_uncentered_mod_discrepancy`,
  `Papers.arxiv_2310_14219.adversaryDecodeCaseTwo`,
  `Papers.arxiv_2310_14219.adversaryDecodeCaseTwo_eq_of_hammingDist_le`.

## Source correspondence

* `main.tex` (`arXiv:2310.14219v1`, Section 4, lines 631–641):
  `rsEvalPoints`, `rsEvalPoints_injective`, `dualRsCode`, `dualRsCode_eq_grsCode`,
  `dualRsCode_parameters`, `errorVec`, `grsSyndrome`, `mem_dualRsCode_iff_grsSyndrome_eq_zero`,
  `eq_of_grsSyndrome_eq_of_hammingWeight_le`, `centeredZerothDiff`,
  `centeredZerothDiff_eq_sum_sub`, `extractedSyndrome`, `extractedSyndrome_eq_grsSyndrome`,
  `adversaryDecodeCaseTwo`, `adversaryDecodeCaseTwo_eq_of_hammingDist_le`.

## Formalization Notes

* In Section 4, Case 2 ($\tau > 1$), Step 1 (lines 636–637), the zeroth component of the syndrome
  of $\mathbf{y} - \boldsymbol{\alpha}$ is formed by viewing
  $t_0(\mathbf{y}) \pmod{(d - 1)(q - 1) + 1}$ as an element of $\mathbb{Z}_\ell$ and subtracting
  from $b_0$. When $t_0(\mathbf{y})$ and $t_0(\boldsymbol{\alpha})$ straddle a multiple of
  $M = (d - 1)(q - 1) + 1$, reducing $t_0(\mathbf{y})$ and $b_0$ independently into $[0, M - 1]$
  before casting to $\mathbb{Z}_\ell$ shifts their difference by $\pm M \not\equiv 0 \pmod{\ell}$
  under either sign convention (`case_two_line_637_uncentered_mod_discrepancy`). Selecting the
  centered representative of $t_0(\mathbf{y}) - b_0$ in
  $[-\lfloor M / 2 \rfloor, \lfloor M / 2 \rfloor]$ modulo $M$ (`centeredZerothDiff`) recovers the
  exact integer sum $\sum_{i=1}^n (y_i - \alpha_i)$ (`centeredZerothDiff_eq_sum_sub`) and hence
  the exact zeroth GRS syndrome in $\mathbb{Z}_\ell$ (`extractedSyndrome_eq_grsSyndrome`).
-/

@[expose] public section

namespace Papers.arxiv_2310_14219

open Finset TauCeti
open scoped Matrix

/-! ### 1. Dual Generalized Reed–Solomon Code $\mathcal{A}$ and GRS Syndrome Map -/

section DualGRS

/-- The 1-indexed evaluation locus $1, 2, \dots, n$ in $\mathbb{Z}_\ell$ for the auxiliary
Generalized Reed–Solomon code $\mathcal{A}$ (Section 4, Case 2, line 633). -/
def rsEvalPoints (n ℓ : ℕ) : Fin n → ZMod ℓ :=
  fun i ↦ ((i : ℕ) + 1 : ZMod ℓ)

/-- Definitional expansion of `rsEvalPoints`. -/
theorem rsEvalPoints_def (n ℓ : ℕ) :
    rsEvalPoints n ℓ = fun i : Fin n ↦ ((i : ℕ) + 1 : ZMod ℓ) :=
  rfl

@[simp, grind =]
theorem rsEvalPoints_apply (n ℓ : ℕ) (i : Fin n) :
    rsEvalPoints n ℓ i = ((i : ℕ) + 1 : ZMod ℓ) :=
  rfl

/-- When `Nat.Prime ℓ` and `n ≤ ℓ`, the 1-indexed evaluation points
`rsEvalPoints n ℓ : Fin n → ZMod ℓ` are pairwise distinct (line 633). -/
theorem rsEvalPoints_injective {n ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hnℓ : n ≤ ℓ) :
    Function.Injective (rsEvalPoints n ℓ) := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  intro i j hij
  by_contra hne
  let k : Fin 2 → Fin n := ![i, j]
  have hk : Function.Injective k := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  have hunit := isUnit_det_transpose_vandermonde_vtRsCode hℓ hnℓ hk
  have hdet0 : ((Matrix.vandermonde fun m : Fin 2 ↦ ((k m : ℕ) + 1 : ZMod ℓ))ᵀ).det = 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    simp [Fin.prod_univ_two, k, rsEvalPoints_apply] at hij ⊢
    simp [hij]
  exact not_isUnit_zero (hdet0 ▸ hunit)

/-- The auxiliary linear code $\mathcal{A}$ over $\mathbb{Z}_\ell$ (Section 4, Case 2, line 633),
defined as the Euclidean dual of the Reed–Solomon code over $\mathbb{Z}_\ell$ with evaluation
points $1, 2, \dots, n$ (`rsEvalPoints n ℓ`) and dimension $d - 1$. -/
noncomputable def dualRsCode (n d ℓ : ℕ) [Fact (Nat.Prime ℓ)] : LinearCode (ZMod ℓ) (Fin n) :=
  Submodule.euclideanDual (TauCeti.grsCode (rsEvalPoints n ℓ) 1 (d - 1))

/-- Definitional expansion of `dualRsCode`. -/
theorem dualRsCode_def (n d ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    dualRsCode n d ℓ =
      Submodule.euclideanDual (TauCeti.grsCode (rsEvalPoints n ℓ) 1 (d - 1)) :=
  rfl

/-- **Dual GRS identification of $\mathcal{A}$** (Section 4, Case 2, line 633): for a prime `ℓ`
with `d - 1 ≤ n` and `n ≤ ℓ`, `dualRsCode n d ℓ` is the Generalized Reed–Solomon code
`TauCeti.grsCode (rsEvalPoints n ℓ) (TauCeti.grsDualMultiplier ...) (n - (d - 1))`. -/
theorem dualRsCode_eq_grsCode {n d ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    (hdn : d - 1 ≤ n) (hnℓ : n ≤ ℓ) :
    dualRsCode n d ℓ =
      TauCeti.grsCode (rsEvalPoints n ℓ)
        (TauCeti.grsDualMultiplier (rsEvalPoints_injective hℓ.out hnℓ) 1) (n - (d - 1)) := by
  rw [dualRsCode_def]
  exact (grs_dual_identity (rsEvalPoints_injective hℓ.out hnℓ) 1 hdn).1

/-- **Parameters of the dual GRS code $\mathcal{A}$** (Section 4, Case 2, line 633): for a prime
`ℓ` with `2 ≤ d`, `d ≤ n`, and `n ≤ ℓ`, `dualRsCode n d ℓ` has parameters $[n, n - d + 1, d]$ and
is Maximum Distance Separable (`TauCeti.IsMDS`). -/
theorem dualRsCode_parameters {n d ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
    (hd2 : 2 ≤ d) (hdn : d ≤ n) (hnℓ : n ≤ ℓ) :
    Module.finrank (ZMod ℓ) (dualRsCode n d ℓ) = n - d + 1 ∧
      (dualRsCode n d ℓ : Set (Fin n → ZMod ℓ)).hammingMinDist = d ∧
      TauCeti.IsMDS (dualRsCode n d ℓ) := by
  have hdn1 : d - 1 ≤ n := by omega
  have hinj := rsEvalPoints_injective hℓ.out hnℓ
  rw [dualRsCode_eq_grsCode hdn1 hnℓ]
  have hk1 : 1 ≤ n - (d - 1) := by omega
  have hkle : n - (d - 1) ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ⟨?_, ?_, TauCeti.isMDS_grsCode hinj _ hk1 hkle⟩
  · rw [TauCeti.finrank_grsCode hinj _ hkle]
    omega
  · rw [TauCeti.hammingMinDist_grsCode hinj _ hk1 hkle, Fintype.card_fin]
    omega

/-- The error vector $\mathbf{y} - \boldsymbol{\alpha}$ viewed in $\mathbb{Z}_\ell^n$
(Section 4, Case 2, line 633). -/
def errorVec (ℓ : ℕ) {q n : ℕ} (y α : Fin n → Fin q) : Fin n → ZMod ℓ :=
  fun i ↦ ((y i : ℕ) : ZMod ℓ) - ((α i : ℕ) : ZMod ℓ)

/-- Definitional expansion of `errorVec`. -/
theorem errorVec_def (ℓ : ℕ) {q n : ℕ} (y α : Fin n → Fin q) :
    errorVec ℓ y α = fun i ↦ ((y i : ℕ) : ZMod ℓ) - ((α i : ℕ) : ZMod ℓ) :=
  rfl

@[simp, grind =]
theorem errorVec_apply (ℓ : ℕ) {q n : ℕ} (y α : Fin n → Fin q) (i : Fin n) :
    errorVec ℓ y α i = ((y i : ℕ) : ZMod ℓ) - ((α i : ℕ) : ZMod ℓ) :=
  rfl

/-- The Vandermonde parity-check syndrome map $H \mathbf{e} \in \mathbb{Z}_\ell^{d - 1}$ for the
dual Generalized Reed–Solomon code $\mathcal{A}$ (`dualRsCode n d ℓ`), sending
`e : Fin n → ZMod ℓ` to `fun j : Fin (d - 1) ↦ ∑ i : Fin n, ((i : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ) * e i`
(Section 4, Case 2, lines 633–638). -/
def grsSyndrome (n d ℓ : ℕ) (e : Fin n → ZMod ℓ) : Fin (d - 1) → ZMod ℓ :=
  fun j ↦ ∑ i : Fin n, ((i : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ) * e i

/-- Definitional expansion of `grsSyndrome`. -/
theorem grsSyndrome_def (n d ℓ : ℕ) (e : Fin n → ZMod ℓ) :
    grsSyndrome n d ℓ e =
      fun j : Fin (d - 1) ↦ ∑ i : Fin n, ((i : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ) * e i :=
  rfl

@[simp, grind =]
theorem grsSyndrome_apply (n d ℓ : ℕ) (e : Fin n → ZMod ℓ) (j : Fin (d - 1)) :
    grsSyndrome n d ℓ e j = ∑ i : Fin n, ((i : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ) * e i :=
  rfl

private lemma grsSyndrome_eq_grsVandermonde_mulVec (n d ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (e : Fin n → ZMod ℓ) :
    grsSyndrome n d ℓ e =
      (TauCeti.grsVandermonde (rsEvalPoints n ℓ) 1 (d - 1)).mulVec e := by
  ext j
  simp [Matrix.mulVec, dotProduct, TauCeti.grsVandermonde_apply]

private lemma grsSyndrome_sub (n d ℓ : ℕ) (e₁ e₂ : Fin n → ZMod ℓ) :
    grsSyndrome n d ℓ (e₁ - e₂) = grsSyndrome n d ℓ e₁ - grsSyndrome n d ℓ e₂ := by
  ext j
  simp only [grsSyndrome_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- A vector `e : Fin n → ZMod ℓ` belongs to the dual GRS code `dualRsCode n d ℓ` if and only if
its parity-check syndrome `grsSyndrome n d ℓ e` vanishes. -/
theorem mem_dualRsCode_iff_grsSyndrome_eq_zero {n d ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {e : Fin n → ZMod ℓ} :
    e ∈ dualRsCode n d ℓ ↔ grsSyndrome n d ℓ e = 0 := by
  rw [dualRsCode_def, ← TauCeti.generatedBy_grsVandermonde,
    ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff,
    grsSyndrome_eq_grsVandermonde_mulVec]

/-- **Syndrome uniqueness for bounded-weight error vectors in $\mathcal{A}$** (Section 4, Case 2,
Step 2, line 638): when `Nat.Prime ℓ`, `2 ≤ d`, `d ≤ n`, and `n ≤ ℓ`, any two vectors
`e₁, e₂ : Fin n → ZMod ℓ` of Hamming weight at most `adversaryErrorRadius d = ⌊(d - 1) / 2⌋` with
the same GRS syndrome `grsSyndrome n d ℓ e₁ = grsSyndrome n d ℓ e₂` are equal. -/
theorem eq_of_grsSyndrome_eq_of_hammingWeight_le {n d ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hd2 : 2 ≤ d) (hdn : d ≤ n) (hnℓ : n ≤ ℓ)
    {e₁ e₂ : Fin n → ZMod ℓ}
    (he₁ : hammingNorm e₁ ≤ adversaryErrorRadius d)
    (he₂ : hammingNorm e₂ ≤ adversaryErrorRadius d)
    (hsyn : grsSyndrome n d ℓ e₁ = grsSyndrome n d ℓ e₂) :
    e₁ = e₂ := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  by_contra hne
  have hsub_ne : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmem : e₁ - e₂ ∈ dualRsCode n d ℓ := by
    rw [mem_dualRsCode_iff_grsSyndrome_eq_zero, grsSyndrome_sub, hsyn, sub_self]
  have hd_min : (dualRsCode n d ℓ : Set (Fin n → ZMod ℓ)).hammingMinDist = d :=
    (dualRsCode_parameters hd2 hdn hnℓ).2.1
  have hd_le : d ≤ hammingNorm (e₁ - e₂) := by
    rw [← hd_min]
    exact Set.hammingMinDist_le_hammingNorm (dualRsCode n d ℓ).zero_mem hmem hsub_ne
  have hwt_le : hammingNorm (e₁ - e₂) ≤ hammingNorm e₁ + hammingNorm e₂ := by
    rw [sub_eq_add_neg, ← TauCeti.hammingNorm_neg e₂]
    exact TauCeti.hammingNorm_add_le e₁ (-e₂)
  have hrad := two_mul_adversaryErrorRadius_add_one_le (by omega : 1 ≤ d)
  omega

end DualGRS

/-! ### 2. Centered Syndrome Extraction and Case 2 Decoder -/

section CaseTwoDecoder

/-- Centered zeroth-moment difference in `[-(vtModulus q d : ℤ) / 2, (vtModulus q d : ℤ) / 2]`
congruent to `(momentSum 0 y : ℤ) - (b₀ : ℤ)` modulo `(vtModulus q d : ℤ)` (Section 4, Case 2,
Step 1, lines 636–637). -/
def centeredZerothDiff (q n d b₀ : ℕ) (y : Fin n → Fin q) : ℤ :=
  let M : ℤ := vtModulus q d
  (((momentSum 0 y : ℤ) - (b₀ : ℤ) + M / 2) % M) - M / 2

/-- Definitional expansion of `centeredZerothDiff`. -/
theorem centeredZerothDiff_def (q n d b₀ : ℕ) (y : Fin n → Fin q) :
    centeredZerothDiff q n d b₀ y =
      let M : ℤ := vtModulus q d
      (((momentSum 0 y : ℤ) - (b₀ : ℤ) + M / 2) % M) - M / 2 :=
  rfl

private lemma abs_sum_sub_le_hammingDist_mul {q n : ℕ} (hq : 1 ≤ q) (y α : Fin n → Fin q) :
    |∑ i : Fin n, ((y i : ℤ) - (α i : ℤ))| ≤ (hammingDist y α : ℤ) * ((q - 1 : ℕ) : ℤ) := by
  let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ y i ≠ α i
  have hsum_D :
      (∑ i : Fin n, ((y i : ℤ) - (α i : ℤ))) = ∑ i ∈ D, ((y i : ℤ) - (α i : ℤ)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ D) fun i _ hi ↦ ?_
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, sub_self]
  rw [hsum_D]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ D, |(y i : ℤ) - (α i : ℤ)| ≤ ((q - 1 : ℕ) : ℤ) := by
    intro i _
    have hy : (y i : ℕ) < q := (y i).isLt
    have hα : (α i : ℕ) < q := (α i).isLt
    rw [Nat.cast_sub hq, abs_le]
    omega
  calc ∑ i ∈ D, |(y i : ℤ) - (α i : ℤ)|
      ≤ ∑ _i ∈ D, ((q - 1 : ℕ) : ℤ) := Finset.sum_le_sum hterm
    _ = (D.card : ℤ) * ((q - 1 : ℕ) : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (hammingDist y α : ℤ) * ((q - 1 : ℕ) : ℤ) := rfl

/-- If `1 ≤ q`, `1 ≤ d`, `α ∈ vtRsCode q n d ℓ b₀ b`, and
`hammingDist y α ≤ adversaryErrorRadius d`, then `centeredZerothDiff q n d b₀ y` recovers the exact
integer sum `∑ i : Fin n, ((y i : ℤ) - (α i : ℤ))` (Section 4, Case 2, Step 1, lines 636–637). -/
theorem centeredZerothDiff_eq_sum_sub {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    (hq : 1 ≤ q) (hd : 1 ≤ d)
    {α y : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b)
    (hdist : hammingDist y α ≤ adversaryErrorRadius d) :
    centeredZerothDiff q n d b₀ y = ∑ i : Fin n, ((y i : ℤ) - (α i : ℤ)) := by
  let M : ℤ := vtModulus q d
  let Δ : ℤ := ∑ i : Fin n, ((y i : ℤ) - (α i : ℤ))
  have hΔ_eq : Δ = (momentSum 0 y : ℤ) - (momentSum 0 α : ℤ) := by
    simp [Δ, Finset.sum_sub_distrib, momentSum_zero]
  have h0_mod : (momentSum 0 α : ℤ) % M = (b₀ : ℤ) % M := by
    dsimp [M]
    rw [← Int.natCast_emod, ← Int.natCast_emod]
    exact congrArg Nat.cast (mem_vtRsCode.mp hα).2
  have hcongr : ((momentSum 0 y : ℤ) - (b₀ : ℤ) + M / 2) % M = (Δ + M / 2) % M := by
    have h1 : (momentSum 0 y : ℤ) - (b₀ : ℤ) + M / 2 =
        (Δ + M / 2) + ((momentSum 0 α : ℤ) - (b₀ : ℤ)) := by
      rw [hΔ_eq]
      ring
    rw [h1, Int.add_emod, Int.sub_emod, h0_mod, sub_self, Int.zero_emod, add_zero, Int.emod_emod]
  have habs : |Δ| ≤ (adversaryErrorRadius d : ℤ) * ((q - 1 : ℕ) : ℤ) := by
    refine (abs_sum_sub_le_hammingDist_mul hq y α).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdist) (Nat.cast_nonneg _)
  have hrad : 2 * adversaryErrorRadius d ≤ d - 1 := by
    have := two_mul_adversaryErrorRadius_add_one_le hd
    omega
  have h2abs : 2 * |Δ| ≤ M - 1 := by
    have hmul : 2 * ((adversaryErrorRadius d : ℤ) * ((q - 1 : ℕ) : ℤ)) ≤
        ((d - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrad) (Nat.cast_nonneg _)
    have hM : M - 1 = ((d - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
      dsimp [M]
      rw [vtModulus_def]
      push_cast
      ring
    linarith
  rw [abs_le] at habs
  have hΔ_lb : -(M - 1) ≤ 2 * Δ := by linarith [le_abs_self (-Δ), abs_neg Δ]
  have hΔ_ub : 2 * Δ ≤ M - 1 := by linarith [le_abs_self Δ]
  have hnonneg : 0 ≤ Δ + M / 2 := by omega
  have hlt : Δ + M / 2 < M := by omega
  rw [centeredZerothDiff_def]
  change (((momentSum 0 y : ℤ) - (b₀ : ℤ) + M / 2) % M) - M / 2 = Δ
  rw [hcongr, Int.emod_eq_of_lt hnonneg hlt, add_sub_cancel_right]

/-- The syndrome vector $\mathbf{s} \in \mathbb{Z}_\ell^{d - 1}$ extracted in Case 2, Step 1
(lines 636–637) from the check values of the received word `y : Fin n → Fin q` and the parameters
`(b₀, b)` of $\mathcal{C}_d(\mathbf{b})$, using the sign convention
$t(\mathbf{y}) - \mathbf{b} = H(\mathbf{y} - \boldsymbol{\alpha})$ matching `grsSyndrome` and
`errorVec`. -/
def extractedSyndrome (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (y : Fin n → Fin q) (j : Fin (d - 1)) : ZMod ℓ :=
  match (j : ℕ) with
  | 0 => (centeredZerothDiff q n d b₀ y : ZMod ℓ)
  | m + 1 =>
    (momentSum (m + 1) y : ZMod ℓ) -
      (if hm : m < d - 2 then (b ⟨m, hm⟩ : ZMod ℓ) else 0)

/-- Definitional expansion of `extractedSyndrome`. -/
theorem extractedSyndrome_def (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (y : Fin n → Fin q) (j : Fin (d - 1)) :
    extractedSyndrome q n d ℓ b₀ b y j =
      match (j : ℕ) with
      | 0 => (centeredZerothDiff q n d b₀ y : ZMod ℓ)
      | m + 1 =>
        (momentSum (m + 1) y : ZMod ℓ) -
          (if hm : m < d - 2 then (b ⟨m, hm⟩ : ZMod ℓ) else 0) :=
  rfl

/-- **Step 1 syndrome identity in Case 2** (Section 4, Case 2, Step 1, lines 636–637): for
`1 ≤ q`, `2 ≤ d`, `α ∈ vtRsCode q n d ℓ b₀ b`, and `hammingDist y α ≤ adversaryErrorRadius d`,
the extracted syndrome `extractedSyndrome q n d ℓ b₀ b y` equals the GRS syndrome
`grsSyndrome n d ℓ (errorVec ℓ y α)` of the error vector $\mathbf{y} - \boldsymbol{\alpha}$ with
respect to $\mathcal{A}$. -/
theorem extractedSyndrome_eq_grsSyndrome {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    (hq : 1 ≤ q) (hd : 2 ≤ d)
    {α y : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b)
    (hdist : hammingDist y α ≤ adversaryErrorRadius d) :
    extractedSyndrome q n d ℓ b₀ b y = grsSyndrome n d ℓ (errorVec ℓ y α) := by
  ext j
  rw [extractedSyndrome_def, grsSyndrome_apply]
  rcases hj : (j : ℕ) with _ | m
  · dsimp only
    rw [centeredZerothDiff_eq_sum_sub hq (le_trans (by decide) hd) hα hdist]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [errorVec_apply]
  · dsimp only
    have hj_lt : m + 1 < d - 1 := hj ▸ j.isLt
    have hm : m < d - 2 := by omega
    simp only [hm, ↓reduceDIte]
    rw [← (mem_vtRsCode_iff_zmod.mp hα).1 ⟨m, hm⟩, momentSum_def, momentSum_def]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [errorVec_apply, mul_sub]

/-- Erratum witness for Section 4, Case 2, Step 1 (lines 636–637): on genuine Case 2 parameters
$q = 3, d = 5, n = 7, \ell = 7$ (where $\tau = \lfloor (5 - 1)/2 \rfloor = 2 > 1$ and
$M = (5 - 1)(3 - 1) + 1 = 9$), when $t_0(\boldsymbol{\alpha}) = 8$ and $t_0(\mathbf{y}) = 9$
($\mathrm{hammingDist}\;\mathbf{y}\;\boldsymbol{\alpha} = 1 \le \tau$) straddle $M = 9$, reducing
$t_0(\mathbf{y}) \bmod M = 0$ and $b_0 \bmod M = 8$ into $[0, M - 1]$ before subtracting in
$\mathbb{Z}_7$ differs from the true zeroth GRS syndrome in $\mathbb{Z}_7$ under either sign
convention, whereas `centeredZerothDiff` recovers the exact zeroth syndrome. -/
theorem case_two_line_637_uncentered_mod_discrepancy :
    adversaryErrorRadius 5 = 2 ∧
      Nat.Prime 7 ∧
      vtModulus 3 5 = 9 ∧
      ∃ (b₀ : ℕ) (b : Fin 3 → ℕ) (α y : Fin 7 → Fin 3),
        b₀ < vtModulus 3 5 ∧
        α ∈ vtRsCode 3 7 5 7 b₀ b ∧
        hammingDist y α ≤ adversaryErrorRadius 5 ∧
        (((momentSum 0 y % vtModulus 3 5 : ℕ) : ZMod 7) - (b₀ : ZMod 7) ≠
          grsSyndrome 7 5 7 (errorVec 7 y α) 0) ∧
        ((b₀ : ZMod 7) - ((momentSum 0 y % vtModulus 3 5 : ℕ) : ZMod 7) ≠
          -grsSyndrome 7 5 7 (errorVec 7 y α) 0) ∧
        (centeredZerothDiff 3 7 5 b₀ y : ZMod 7) = grsSyndrome 7 5 7 (errorVec 7 y α) 0 := by
  let α : Fin 7 → Fin 3 := ![2, 2, 2, 2, 0, 0, 0]
  let y : Fin 7 → Fin 3 := ![2, 2, 2, 2, 1, 0, 0]
  let b₀ : ℕ := 8
  let b : Fin 3 → ℕ := fun j ↦ momentSum ((j : ℕ) + 1) α % 7
  refine ⟨rfl, by decide, rfl, b₀, b, α, y, by decide, ?_, by decide, by decide, by decide,
    by decide⟩
  rw [mem_vtRsCode]
  refine ⟨fun j ↦ ?_, by decide⟩
  dsimp [b]
  rw [Nat.mod_mod]

/-- **Case 2 ($\tau = \lfloor (d - 1) / 2 \rfloor$) dual-GRS syndrome decoder** for
$\mathcal{C}_d(\mathbf{b})$ (Section 4, lines 631–641):
* Step 1 (lines 636–637): compute the syndrome vector
  `s := extractedSyndrome q n d ℓ b₀ b y : Fin (d - 1) → ZMod ℓ`.
* Step 2 (line 638): find the error vector `e : Fin n → ZMod ℓ` of Hamming weight
  `hammingNorm e ≤ adversaryErrorRadius d` whose GRS syndrome satisfies
  `grsSyndrome n d ℓ e = s`, and recover the transmitted codeword `y - e` in `Fin n → Fin q`. -/
noncomputable def adversaryDecodeCaseTwo (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (y : Fin n → Fin q) : Fin n → Fin q := by
  classical
  let s := extractedSyndrome q n d ℓ b₀ b y
  exact
    if h : ∃ e : Fin n → ZMod ℓ,
        hammingNorm e ≤ adversaryErrorRadius d ∧ grsSyndrome n d ℓ e = s then
      fun i ↦ ⟨(((y i : ℕ) : ZMod ℓ) - h.choose i).val % q, Nat.mod_lt _ (y i).pos⟩
    else
      y

/-- Definitional expansion of `adversaryDecodeCaseTwo`. -/
theorem adversaryDecodeCaseTwo_def (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (y : Fin n → Fin q) :
    adversaryDecodeCaseTwo q n d ℓ b₀ b y =
      by
        classical
        let s := extractedSyndrome q n d ℓ b₀ b y
        exact
          if h : ∃ e : Fin n → ZMod ℓ,
              hammingNorm e ≤ adversaryErrorRadius d ∧ grsSyndrome n d ℓ e = s then
            fun i ↦ ⟨(((y i : ℕ) : ZMod ℓ) - h.choose i).val % q, Nat.mod_lt _ (y i).pos⟩
          else
            y :=
  rfl

private lemma hammingNorm_errorVec_le {q n ℓ : ℕ} (y α : Fin n → Fin q) :
    hammingNorm (errorVec ℓ y α) ≤ hammingDist y α := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, fun heq ↦ hi.2 ?_⟩
  simp [errorVec_apply, heq]

/-- **Exact adversary-error recovery for `adversaryDecodeCaseTwo`** (Section 4, Case 2, lines
631–641): when `3 ≤ d`, `d ≤ n`, `Nat.Prime ℓ`, `q ≤ ℓ`, `n ≤ ℓ`, `α ∈ vtRsCode q n d ℓ b₀ b`, and
`hammingDist y α ≤ adversaryErrorRadius d`, `adversaryDecodeCaseTwo q n d ℓ b₀ b y = α`. -/
theorem adversaryDecodeCaseTwo_eq_of_hammingDist_le {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    (hd : 3 ≤ d) (hdn : d ≤ n) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ)
    {α y : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b)
    (hdist : hammingDist y α ≤ adversaryErrorRadius d) :
    adversaryDecodeCaseTwo q n d ℓ b₀ b y = α := by
  classical
  have hq : 1 ≤ q := (y ⟨0, by omega⟩).pos
  have hd2 : 2 ≤ d := by omega
  have he₀_wt : hammingNorm (errorVec ℓ y α) ≤ adversaryErrorRadius d :=
    (hammingNorm_errorVec_le y α).trans hdist
  have he₀_syn : grsSyndrome n d ℓ (errorVec ℓ y α) = extractedSyndrome q n d ℓ b₀ b y :=
    (extractedSyndrome_eq_grsSyndrome hq hd2 hα hdist).symm
  have hex : ∃ e : Fin n → ZMod ℓ,
      hammingNorm e ≤ adversaryErrorRadius d ∧
        grsSyndrome n d ℓ e = extractedSyndrome q n d ℓ b₀ b y :=
    ⟨errorVec ℓ y α, he₀_wt, he₀_syn⟩
  rw [adversaryDecodeCaseTwo_def]
  dsimp only
  simp only [hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  have he_eq : hex.choose = errorVec ℓ y α :=
    eq_of_grsSyndrome_eq_of_hammingWeight_le hℓ hd2 hdn hnℓ hspec.1 he₀_wt
      (hspec.2.trans he₀_syn.symm)
  funext i
  ext
  dsimp only
  have hsub : ((y i : ℕ) : ZMod ℓ) - hex.choose i = ((α i : ℕ) : ZMod ℓ) := by
    rw [he_eq, errorVec_apply, sub_sub_cancel]
  rw [hsub, ZMod.val_natCast_of_lt (lt_of_lt_of_le (α i).isLt hqℓ),
    Nat.mod_eq_of_lt (α i).isLt]

end CaseTwoDecoder

end Papers.arxiv_2310_14219
