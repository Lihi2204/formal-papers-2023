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
# Section 4 (Part 1): Erasure Decoding and Case 1 ($\tau = 1$) Adversary Decoding

This module formalizes the erasure error decoding algorithm (lines 610–612) and the Case 1
($\tau = 1$) adversary error decoding algorithm (lines 613–629) from Section 4 of Shu Liu and
Chaoping Xing, *"Nonlinear codes with low redundancy"* (`arXiv:2310.14219v1`). Case 2 ($\tau > 1$,
lines 631–641) via dual GRS syndrome decoding is formalized in
`Papers.arxiv_2310_14219.SyndromeDecoding`.

## Main declarations

* `Papers.arxiv_2310_14219.erasedSumNat`,
  `Papers.arxiv_2310_14219.erasedSumNat_eq_sum_erased`,
  `Papers.arxiv_2310_14219.erasureSystemRhs`,
  `Papers.arxiv_2310_14219.mulVec_transpose_vandermonde_eq_erasureSystemRhs`,
  `Papers.arxiv_2310_14219.erasureDecode`,
  `Papers.arxiv_2310_14219.erasureDecode_eq_of_mem_vtRsCode`.
* `Papers.arxiv_2310_14219.momentSum_zero_update_int`,
  `Papers.arxiv_2310_14219.momentSum_update_zmod`,
  `Papers.arxiv_2310_14219.satisfiesCaseOneStepTwo`,
  `Papers.arxiv_2310_14219.satisfiesCaseOneStepTwo_iff_update_mem_vtRsCode`,
  `Papers.arxiv_2310_14219.case_one_line_621_omitted_term_discrepancy`,
  `Papers.arxiv_2310_14219.adversaryDecodeCaseOne`,
  `Papers.arxiv_2310_14219.adversaryDecodeCaseOne_eq_self_of_mem`,
  `Papers.arxiv_2310_14219.adversaryDecodeCaseOne_eq_of_hammingDist_le_one`.

## Source correspondence

* `main.tex` (`arXiv:2310.14219v1`, Section 4, lines 607–629):
  * Lines 610–612 (erasure error decoding algorithm via Vandermonde linear system over
    $\mathbb{Z}_\ell$): `erasedSumNat`, `erasedSumNat_eq_sum_erased`, `erasureSystemRhs`,
    `mulVec_transpose_vandermonde_eq_erasureSystemRhs`, `erasureDecode`,
    `erasureDecode_eq_of_mem_vtRsCode`.
  * Lines 613–629 and Equation `\label{eq:7}` (adversary error decoding algorithm, Case 1:
    $\tau = 1$): `momentSum_zero_update_int`, `momentSum_update_zmod`, `satisfiesCaseOneStepTwo`,
    `satisfiesCaseOneStepTwo_iff_update_mem_vtRsCode`, `adversaryDecodeCaseOne`,
    `adversaryDecodeCaseOne_eq_self_of_mem`, `adversaryDecodeCaseOne_eq_of_hammingDist_le_one`.

## Formalization Notes

* In Section 4, Case 1 ($\tau = 1$), Step 2 (line 621), for $\mathbf{z}$ obtained from $\mathbf{y}$
  by replacing $y_k$ with $\alpha$, the higher-moment update formula is written as
  $t_j(\mathbf{z}) = k^j(\alpha - y_k) \pmod{\ell}$ for $1 \le j \le d - 2$, omitting the leading
  $t_j(\mathbf{y}) +$ term that is included on line 620 for $t_0(\mathbf{z})$
  (`case_one_line_621_omitted_term_discrepancy`). Including the leading $t_j(\mathbf{y}) +$ term
  gives the exact update identity
  $t_j(\mathbf{z}) \equiv t_j(\mathbf{y}) + k^j(\alpha - y_k) \pmod{\ell}$
  (`momentSum_update_zmod`), under which condition `\label{eq:7}` characterizes membership
  $\mathbf{z} \in \mathcal{C}_d(\mathbf{b})$
  (`satisfiesCaseOneStepTwo_iff_update_mem_vtRsCode`).
-/

@[expose] public section

namespace Papers.arxiv_2310_14219

open Finset TauCeti
open scoped Matrix

/-! ### 1. Erasure Error Decoding Algorithm (Section 4, lines 610–612) -/

section ErasureDecoding

/-- Given a received word `y : Fin n → Fin q` and an erasure set `E : Finset (Fin n)` of size at
most `d - 1`, `erasedSumNat q d b₀ E y` recovers the exact natural-number sum
`∑ i ∈ E, (α i : ℕ) ∈ [0, (d - 1)(q - 1)]` of the erased coordinates of the transmitted codeword
`α ∈ vtRsCode q n d ℓ b₀ b` from `b₀` and the non-erased coordinates `i ∈ Eᶜ`
(Section 4, lines 610–612, and proof of Lemma 3.1, lines 399–401). -/
def erasedSumNat {n : ℕ} (q d b₀ : ℕ) (E : Finset (Fin n)) (y : Fin n → Fin q) : ℕ :=
  (b₀ + vtModulus q d - (∑ i ∈ Eᶜ, (y i : ℕ)) % vtModulus q d) % vtModulus q d

/-- Definitional expansion of `erasedSumNat`. -/
theorem erasedSumNat_def {n : ℕ} (q d b₀ : ℕ) (E : Finset (Fin n)) (y : Fin n → Fin q) :
    erasedSumNat q d b₀ E y =
      (b₀ + vtModulus q d - (∑ i ∈ Eᶜ, (y i : ℕ)) % vtModulus q d) % vtModulus q d :=
  rfl

/-- If `α ∈ vtRsCode q n d ℓ b₀ b`, `E.card ≤ d - 1`, and `y` agrees with `α` outside `E`, then
`erasedSumNat q d b₀ E y` equals the sum `∑ i ∈ E, (α i : ℕ)` of the erased coordinates in `ℕ`. -/
theorem erasedSumNat_eq_sum_erased {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    {α y : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b)
    {E : Finset (Fin n)} (hE : E.card ≤ d - 1) (hagree : ∀ i ∉ E, y i = α i) :
    erasedSumNat q d b₀ E y = ∑ i ∈ E, (α i : ℕ) := by
  let M := vtModulus q d
  let r := (∑ i ∈ Eᶜ, (y i : ℕ)) % M
  have hr_lt : r < M := Nat.mod_lt _ (vtModulus_pos q d)
  have hcompl : ∑ i ∈ Eᶜ, (y i : ℕ) = ∑ i ∈ Eᶜ, (α i : ℕ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hagree i (Finset.mem_compl.mp hi)]
  have h0 : (∑ i ∈ E, (α i : ℕ) + ∑ i ∈ Eᶜ, (α i : ℕ)) % M = b₀ % M := by
    have hm := (mem_vtRsCode.mp hα).2
    rwa [momentSum_zero, ← Finset.sum_add_sum_compl E (fun i ↦ (α i : ℕ))] at hm
  have hmod_add : (b₀ + M - r) + r ≡ ∑ i ∈ E, (α i : ℕ) + r [MOD M] := by
    change ((b₀ + M - r) + r) % M = (∑ i ∈ E, (α i : ℕ) + r) % M
    have hsub : b₀ + M - r + r = b₀ + M := Nat.sub_add_cancel (by omega)
    rw [hsub, Nat.add_mod_right]
    dsimp [r]
    rw [hcompl, Nat.add_mod_mod, h0]
  have hmod : b₀ + M - r ≡ ∑ i ∈ E, (α i : ℕ) [MOD M] :=
    Nat.ModEq.add_right_cancel' r hmod_add
  rw [erasedSumNat_def]
  change (b₀ + M - r) % M = ∑ i ∈ E, (α i : ℕ)
  rw [hmod, Nat.mod_eq_of_lt (sum_erased_lt_vtModulus α hE)]

/-- Right-hand side vector in `Fin E.card → ZMod ℓ` of the Vandermonde linear system for the
erased coordinates `E` (Section 4, lines 610–612, and proof of Lemma 3.1, lines 401–407). -/
def erasureSystemRhs (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (E : Finset (Fin n)) (y : Fin n → Fin q) (j : Fin E.card) : ZMod ℓ :=
  match (j : ℕ) with
  | 0 => (erasedSumNat q d b₀ E y : ZMod ℓ)
  | m + 1 =>
    (if hm : m < d - 2 then (b ⟨m, hm⟩ : ZMod ℓ) else 0) -
      ∑ i ∈ Eᶜ, (((i : ℕ) + 1 : ZMod ℓ) ^ (m + 1)) * ((y i : ℕ) : ZMod ℓ)

/-- Definitional expansion of `erasureSystemRhs`. -/
theorem erasureSystemRhs_def (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (E : Finset (Fin n)) (y : Fin n → Fin q) (j : Fin E.card) :
    erasureSystemRhs q n d ℓ b₀ b E y j =
      match (j : ℕ) with
      | 0 => (erasedSumNat q d b₀ E y : ZMod ℓ)
      | m + 1 =>
        (if hm : m < d - 2 then (b ⟨m, hm⟩ : ZMod ℓ) else 0) -
          ∑ i ∈ Eᶜ, (((i : ℕ) + 1 : ZMod ℓ) ^ (m + 1)) * ((y i : ℕ) : ZMod ℓ) :=
  rfl

/-- If `α ∈ vtRsCode q n d ℓ b₀ b`, `E.card ≤ d - 1`, and `y` agrees with `α` outside `E`, then the
erased coordinate vector of `α` over `ZMod ℓ` satisfies the transpose Vandermonde linear system
with right-hand side `erasureSystemRhs q n d ℓ b₀ b E y`. -/
theorem mulVec_transpose_vandermonde_eq_erasureSystemRhs {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    {α y : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b)
    {E : Finset (Fin n)} (hE : E.card ≤ d - 1) (hagree : ∀ i ∉ E, y i = α i) :
    ((Matrix.vandermonde fun m : Fin E.card ↦
        (((E.equivFin.symm m).1 : ℕ) + 1 : ZMod ℓ))ᵀ).mulVec
      (fun m : Fin E.card ↦ ((α (E.equivFin.symm m).1 : ℕ) : ZMod ℓ)) =
    erasureSystemRhs q n d ℓ b₀ b E y := by
  let e : Fin E.card ≃ E := E.equivFin.symm
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
    erasureSystemRhs_def]
  have hsum_E :
      (∑ m : Fin E.card,
          ((((e m).1 : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ)) * ((α (e m).1 : ℕ) : ZMod ℓ)) =
        ∑ i ∈ E, (((i : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ)) * ((α i : ℕ) : ZMod ℓ) := by
    rw [← Finset.sum_attach E]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  change (∑ m : Fin E.card,
      ((((e m).1 : ℕ) + 1 : ZMod ℓ) ^ (j : ℕ)) * ((α (e m).1 : ℕ) : ZMod ℓ)) = _
  rw [hsum_E]
  rcases hj : (j : ℕ) with _ | m
  · simp only [pow_zero, one_mul, ← Nat.cast_sum]
    rw [erasedSumNat_eq_sum_erased hα hE hagree]
  · dsimp only
    have hj_lt : m + 1 < d - 1 := hj ▸ lt_of_lt_of_le j.isLt hE
    have hm : m < d - 2 := by omega
    simp only [hm, ↓reduceDIte]
    have hmom : (momentSum (m + 1) α : ZMod ℓ) = (b ⟨m, hm⟩ : ZMod ℓ) :=
      (mem_vtRsCode_iff_zmod.mp hα).1 ⟨m, hm⟩
    have hsplit :
        (momentSum (m + 1) α : ZMod ℓ) =
          (∑ i ∈ E, (((i : ℕ) + 1 : ZMod ℓ) ^ (m + 1)) * ((α i : ℕ) : ZMod ℓ)) +
            (∑ i ∈ Eᶜ, (((i : ℕ) + 1 : ZMod ℓ) ^ (m + 1)) * ((y i : ℕ) : ZMod ℓ)) := by
      rw [momentSum_def, Nat.cast_sum, ← Finset.sum_add_sum_compl E]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hagree i (Finset.mem_compl.mp hi)]
    rw [← hmom, hsplit, add_sub_cancel_right]

/-- **Vandermonde erasure error decoder** for $\mathcal{C}_d(\mathbf{b})$ (Section 4, lines
610–612): on non-erased coordinates `i ∉ E`, returns `y i`; on erased coordinates `i ∈ E`, solves
the `E.card × E.card` transpose Vandermonde system over `ZMod ℓ` with right-hand side
`erasureSystemRhs q n d ℓ b₀ b E y` via matrix inversion and lifts the solution back to `Fin q`. -/
noncomputable def erasureDecode (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (E : Finset (Fin n)) (y : Fin n → Fin q) : Fin n → Fin q :=
  let e : Fin E.card ≃ E := E.equivFin.symm
  let V : Matrix (Fin E.card) (Fin E.card) (ZMod ℓ) :=
    (Matrix.vandermonde fun m : Fin E.card ↦ (((e m).1 : ℕ) + 1 : ZMod ℓ))ᵀ
  let sol : Fin E.card → ZMod ℓ := V⁻¹.mulVec (erasureSystemRhs q n d ℓ b₀ b E y)
  fun i ↦
    if hi : i ∈ E then
      ⟨(sol (E.equivFin ⟨i, hi⟩)).val % q, Nat.mod_lt _ (y i).pos⟩
    else
      y i

/-- Definitional expansion of `erasureDecode`. -/
theorem erasureDecode_def (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (E : Finset (Fin n)) (y : Fin n → Fin q) :
    erasureDecode q n d ℓ b₀ b E y =
      let e : Fin E.card ≃ E := E.equivFin.symm
      let V : Matrix (Fin E.card) (Fin E.card) (ZMod ℓ) :=
        (Matrix.vandermonde fun m : Fin E.card ↦ (((e m).1 : ℕ) + 1 : ZMod ℓ))ᵀ
      let sol : Fin E.card → ZMod ℓ := V⁻¹.mulVec (erasureSystemRhs q n d ℓ b₀ b E y)
      fun i ↦
        if hi : i ∈ E then
          ⟨(sol (E.equivFin ⟨i, hi⟩)).val % q, Nat.mod_lt _ (y i).pos⟩
        else
          y i :=
  rfl

/-- **Exact erasure recovery for `erasureDecode`** (Section 4, lines 610–612): when `Nat.Prime ℓ`,
`q ≤ ℓ`, `n ≤ ℓ`, `α ∈ vtRsCode q n d ℓ b₀ b`, `E.card ≤ d - 1`, and the received word `y` agrees
with `α` outside `E`, `erasureDecode q n d ℓ b₀ b E y` recovers `α`. -/
theorem erasureDecode_eq_of_mem_vtRsCode {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ)
    {α y : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b)
    {E : Finset (Fin n)} (hE : E.card ≤ d - 1) (hagree : ∀ i ∉ E, y i = α i) :
    erasureDecode q n d ℓ b₀ b E y = α := by
  let e : Fin E.card ≃ E := E.equivFin.symm
  let k : Fin E.card → Fin n := fun m ↦ (e m).1
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  let V : Matrix (Fin E.card) (Fin E.card) (ZMod ℓ) :=
    (Matrix.vandermonde fun m : Fin E.card ↦ ((k m : ℕ) + 1 : ZMod ℓ))ᵀ
  have hdet : IsUnit V.det := isUnit_det_transpose_vandermonde_vtRsCode hℓ hnℓ hk
  let u : Fin E.card → ZMod ℓ := fun m ↦ ((α (k m) : ℕ) : ZMod ℓ)
  have hsys : V.mulVec u = erasureSystemRhs q n d ℓ b₀ b E y :=
    mulVec_transpose_vandermonde_eq_erasureSystemRhs hα hE hagree
  have hsol : V⁻¹.mulVec (erasureSystemRhs q n d ℓ b₀ b E y) = u := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdet, Matrix.one_mulVec]
  funext i
  rw [erasureDecode_def]
  dsimp only
  by_cases hi : i ∈ E
  · simp only [hi, ↓reduceDIte]
    have hsol_i :
        (V⁻¹.mulVec (erasureSystemRhs q n d ℓ b₀ b E y)) (E.equivFin ⟨i, hi⟩) =
          ((α i : ℕ) : ZMod ℓ) := by
      rw [hsol]
      dsimp [u, k, e]
      simp
    ext
    dsimp only
    rw [hsol_i, ZMod.val_natCast_of_lt (lt_of_lt_of_le (α i).isLt hqℓ),
      Nat.mod_eq_of_lt (α i).isLt]
  · simp only [hi, ↓reduceDIte, hagree i hi]

end ErasureDecoding

/-! ### 2. Adversary Error Decoding Algorithm, Case 1: $\tau = 1$ (Section 4, lines 613–629) -/

section AdversaryCaseOne

private lemma momentSum_update_int {q n : ℕ} (j : ℕ) (y : Fin n → Fin q) (k : Fin n) (a : Fin q) :
    ((momentSum j (Function.update y k a) : ℕ) : ℤ) =
      (momentSum j y : ℤ) + (((k : ℕ) + 1 : ℤ) ^ j) * ((a : ℤ) - (y k : ℤ)) := by
  rw [momentSum_def, momentSum_def, Nat.cast_sum, Nat.cast_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have herase :
      ∑ i ∈ Finset.univ.erase k,
          ((((i : ℕ) + 1) ^ j * (Function.update y k a i : ℕ) : ℕ) : ℤ) =
        ∑ i ∈ Finset.univ.erase k, ((((i : ℕ) + 1) ^ j * (y i : ℕ) : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase, Function.update_self]
  push_cast
  ring

/-- Zeroth-moment update formula for $\mathbf{z} = \mathrm{Function.update}\;\mathbf{y}\;k\;a$
(Section 4, Case 1, Step 2, line 620):
$t_0(\mathbf{z}) = t_0(\mathbf{y}) + (a - y_k)$ in $\mathbb{Z}$. -/
theorem momentSum_zero_update_int {q n : ℕ} (y : Fin n → Fin q) (k : Fin n) (a : Fin q) :
    ((momentSum 0 (Function.update y k a) : ℕ) : ℤ) =
      (momentSum 0 y : ℤ) + ((a : ℤ) - (y k : ℤ)) := by
  simpa using momentSum_update_int 0 y k a

/-- Higher-moment update formula for $\mathbf{z} = \mathrm{Function.update}\;\mathbf{y}\;k\;a$ in
`ZMod ℓ` (Section 4, Case 1, Step 2, line 621):
$t_j(\mathbf{z}) = t_j(\mathbf{y}) + (k + 1)^j (a - y_k)$ in $\mathbb{Z}_\ell$. -/
theorem momentSum_update_zmod {q n ℓ : ℕ} (j : ℕ) (y : Fin n → Fin q) (k : Fin n) (a : Fin q) :
    (momentSum j (Function.update y k a) : ZMod ℓ) =
      (momentSum j y : ZMod ℓ) +
        ((k : ℕ) + 1 : ZMod ℓ) ^ j * (((a : ℕ) : ZMod ℓ) - ((y k : ℕ) : ZMod ℓ)) := by
  have hint := congrArg (Int.cast : ℤ → ZMod ℓ) (momentSum_update_int j y k a)
  simpa using hint

/-- Incremental parity-check condition in Case 1, Step 2 (`\label{eq:7}`, lines 620–625) for
replacing coordinate `k : Fin n` of `y` by `a : Fin q`. -/
def satisfiesCaseOneStepTwo (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (y : Fin n → Fin q) (k : Fin n) (a : Fin q) : Prop :=
  (∀ j : Fin (d - 2),
      (momentSum ((j : ℕ) + 1) y : ZMod ℓ) +
          ((k : ℕ) + 1 : ZMod ℓ) ^ ((j : ℕ) + 1) *
            (((a : ℕ) : ZMod ℓ) - ((y k : ℕ) : ZMod ℓ)) =
        (b j : ZMod ℓ)) ∧
    ((momentSum 0 y : ℤ) + ((a : ℤ) - (y k : ℤ))) % (vtModulus q d : ℤ) =
      (b₀ : ℤ) % (vtModulus q d : ℤ)

/-- Definitional expansion of `satisfiesCaseOneStepTwo`. -/
theorem satisfiesCaseOneStepTwo_def (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (y : Fin n → Fin q) (k : Fin n) (a : Fin q) :
    satisfiesCaseOneStepTwo q n d ℓ b₀ b y k a =
      ((∀ j : Fin (d - 2),
          (momentSum ((j : ℕ) + 1) y : ZMod ℓ) +
              ((k : ℕ) + 1 : ZMod ℓ) ^ ((j : ℕ) + 1) *
                (((a : ℕ) : ZMod ℓ) - ((y k : ℕ) : ZMod ℓ)) =
            (b j : ZMod ℓ)) ∧
        ((momentSum 0 y : ℤ) + ((a : ℤ) - (y k : ℤ))) % (vtModulus q d : ℤ) =
          (b₀ : ℤ) % (vtModulus q d : ℤ)) :=
  rfl

/-- The incremental Step 2 check `satisfiesCaseOneStepTwo q n d ℓ b₀ b y k a` holds
if and only if the single-coordinate update `Function.update y k a` belongs to
`vtRsCode q n d ℓ b₀ b`. -/
theorem satisfiesCaseOneStepTwo_iff_update_mem_vtRsCode {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    {y : Fin n → Fin q} {k : Fin n} {a : Fin q} :
    satisfiesCaseOneStepTwo q n d ℓ b₀ b y k a ↔
      Function.update y k a ∈ vtRsCode q n d ℓ b₀ b := by
  rw [satisfiesCaseOneStepTwo_def, mem_vtRsCode_iff_zmod]
  refine and_congr (forall_congr' fun j ↦ ?_) ?_
  · rw [← momentSum_update_zmod]
  · rw [← momentSum_zero_update_int, ← Int.natCast_emod, ← Int.natCast_emod, Nat.cast_inj]

/-- Erratum witness for Section 4, Case 1, Step 2 (line 621): on genuine parameters
$q = 3, n = 4, d = 4, \ell = 5$ (where $\tau = \lfloor (4 - 1)/2 \rfloor = 1$), the displayed
expression $k^j(\alpha - y_k) \pmod{\ell}$ without the leading $t_j(\mathbf{y}) +$ term differs from
$t_j(\mathbf{z}) \pmod{\ell}$ for $\mathbf{z} = \mathrm{Function.update}\;\mathbf{y}\;k\;a$. -/
theorem case_one_line_621_omitted_term_discrepancy :
    adversaryErrorRadius 4 = 1 ∧
      Nat.Prime 5 ∧
      ∃ (y : Fin 4 → Fin 3) (k : Fin 4) (a : Fin 3),
        a ≠ y k ∧
          (momentSum 1 (Function.update y k a) : ZMod 5) ≠
            ((k : ℕ) + 1 : ZMod 5) ^ 1 * (((a : ℕ) : ZMod 5) - ((y k : ℕ) : ZMod 5)) := by
  refine ⟨rfl, by decide, ![1, 1, 0, 0], 1, 0, by decide, ?_⟩
  decide

/-- **Case 1 ($\tau = 1$) single-error decoder** for $\mathcal{C}_d(\mathbf{b})$ (Section 4,
lines 616–626):
* Step 1 (lines 618–619): if `y ∈ vtRsCode q n d ℓ b₀ b`, output `y`.
* Step 2 (lines 620–625): otherwise, if there exist a coordinate `k : Fin n` and symbol
  `a : Fin q` with `a ≠ y k` satisfying `satisfiesCaseOneStepTwo q n d ℓ b₀ b y k a`, output
  `Function.update y k a` (and fallback `y` otherwise). -/
noncomputable def adversaryDecodeCaseOne (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (y : Fin n → Fin q) : Fin n → Fin q := by
  classical
  exact
    if y ∈ vtRsCode q n d ℓ b₀ b then
      y
    else if h : ∃ k : Fin n, ∃ a : Fin q,
        a ≠ y k ∧ satisfiesCaseOneStepTwo q n d ℓ b₀ b y k a then
      Function.update y h.choose h.choose_spec.choose
    else
      y

/-- Definitional expansion of `adversaryDecodeCaseOne`. -/
theorem adversaryDecodeCaseOne_def (q n d ℓ b₀ : ℕ) (b : Fin (d - 2) → ℕ)
    (y : Fin n → Fin q) :
    adversaryDecodeCaseOne q n d ℓ b₀ b y =
      by
        classical
        exact
          if y ∈ vtRsCode q n d ℓ b₀ b then
            y
          else if h : ∃ k : Fin n, ∃ a : Fin q,
              a ≠ y k ∧ satisfiesCaseOneStepTwo q n d ℓ b₀ b y k a then
            Function.update y h.choose h.choose_spec.choose
          else
            y :=
  rfl

/-- Step 1 of Case 1 (lines 618–619): if the received word `y` already satisfies the parity-check
congruences of `vtRsCode q n d ℓ b₀ b`, `adversaryDecodeCaseOne` outputs `y`. -/
@[simp]
theorem adversaryDecodeCaseOne_eq_self_of_mem {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    {y : Fin n → Fin q} (hy : y ∈ vtRsCode q n d ℓ b₀ b) :
    adversaryDecodeCaseOne q n d ℓ b₀ b y = y := by
  rw [adversaryDecodeCaseOne_def]
  simp only [hy, ↓reduceIte]

private lemma hammingDist_update_le_one {q n : ℕ} (y : Fin n → Fin q) (k : Fin n) (a : Fin q) :
    hammingDist y (Function.update y k a) ≤ 1 := by
  have hsub :
      (Finset.univ.filter fun i : Fin n ↦ y i ≠ Function.update y k a i) ⊆ {k} := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_singleton]
    by_contra hik
    exact hi.2 (by rw [Function.update_of_ne hik])
  exact (Finset.card_le_card hsub).trans (by simp)

/-- **Exact single-error recovery for `adversaryDecodeCaseOne`** (Section 4, Case 1, lines
616–626): for `3 ≤ d`, `Nat.Prime ℓ`, `q ≤ ℓ`, `n ≤ ℓ`, and any transmitted codeword
`α ∈ vtRsCode q n d ℓ b₀ b`, if the received word `y` has `hammingDist y α ≤ 1`, then
`adversaryDecodeCaseOne q n d ℓ b₀ b y = α`. -/
theorem adversaryDecodeCaseOne_eq_of_hammingDist_le_one {q n d ℓ b₀ : ℕ} {b : Fin (d - 2) → ℕ}
    (hd : 3 ≤ d) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ)
    {α y : Fin n → Fin q} (hα : α ∈ vtRsCode q n d ℓ b₀ b) (hdist : hammingDist y α ≤ 1) :
    adversaryDecodeCaseOne q n d ℓ b₀ b y = α := by
  classical
  have huniq : ∀ β ∈ vtRsCode q n d ℓ b₀ b, hammingDist y β ≤ 1 → β = α := by
    intro β hβ hdist_β
    by_contra hne
    have hd_le : d ≤ hammingDist β α := lemma_3_1 hd hℓ hqℓ hnℓ hβ hα hne
    have htri : hammingDist β α ≤ hammingDist β y + hammingDist y α :=
      hammingDist_triangle β y α
    rw [hammingDist_comm β y] at htri
    omega
  by_cases hy : y ∈ vtRsCode q n d ℓ b₀ b
  · rw [adversaryDecodeCaseOne_eq_self_of_mem hy]
    exact huniq y hy (by simp)
  · have hyne : y ≠ α := fun h ↦ hy (h ▸ hα)
    have hpos : 0 < hammingDist y α := hammingDist_pos.mpr hyne
    have hcard1 : (Finset.univ.filter fun i : Fin n ↦ y i ≠ α i).card = 1 := by
      change hammingDist y α = 1
      omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard1
    have hmem_k : k ∈ Finset.univ.filter (fun i : Fin n ↦ y i ≠ α i) := by
      rw [hk, Finset.mem_singleton]
    have hyk_ne : α k ≠ y k := (Finset.mem_filter.mp hmem_k).2.symm
    have hupd_eq : Function.update y k (α k) = α := by
      funext i
      by_cases hik : i = k
      · subst hik
        simp
      · rw [Function.update_of_ne hik]
        by_contra hne_i
        have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n ↦ y j ≠ α j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
        rw [hk, Finset.mem_singleton] at hi_mem
        exact hik hi_mem
    have hupd_mem : Function.update y k (α k) ∈ vtRsCode q n d ℓ b₀ b := by
      rw [hupd_eq]
      exact hα
    have hex : ∃ k : Fin n, ∃ a : Fin q,
        a ≠ y k ∧ satisfiesCaseOneStepTwo q n d ℓ b₀ b y k a :=
      ⟨k, α k, hyk_ne, satisfiesCaseOneStepTwo_iff_update_mem_vtRsCode.mpr hupd_mem⟩
    rw [adversaryDecodeCaseOne_def]
    simp only [hy, ↓reduceIte, hex, ↓reduceDIte]
    have hspec := hex.choose_spec.choose_spec
    have hmem_upd :
        Function.update y hex.choose hex.choose_spec.choose ∈ vtRsCode q n d ℓ b₀ b :=
      satisfiesCaseOneStepTwo_iff_update_mem_vtRsCode.mp hspec.2
    exact huniq _ hmem_upd (hammingDist_update_le_one y hex.choose hex.choose_spec.choose)

end AdversaryCaseOne

end Papers.arxiv_2310_14219
