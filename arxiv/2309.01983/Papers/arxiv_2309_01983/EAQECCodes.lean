module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md Ajaharul Hossain and Ramakrishna Bandi, "Quaternary Conjucyclic Codes with an Application to
EAQEC Codes", arXiv:2309.01983 (v1, 2023-09-05), https://arxiv.org/abs/2309.01983. Original paper
copyright (c) 2023 Md Ajaharul Hossain and Ramakrishna Bandi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_01983.TraceCodes

import Mathlib.Tactic.FinCases

/-!
# Entanglement-Assisted Quantum Error-Correcting Codes from Trace Codes

This module formalizes Section 5 (`\label{Sec.8}`, `acc_code.tex`, lines 524–600) of
Md Ajaharul Hossain and Ramakrishna Bandi, *"Quaternary Conjucyclic Codes with an Application to
EAQEC Codes"* (`arXiv:2309.01983v1`), developing the symplectic stabilizer formalism for
`[[n, k, d; c]]_q` entanglement-assisted quantum error-correcting (EAQEC) codes, the Wilde–Brun
CSS construction (Proposition 12, `\label{eaqebase}`), the hull-rank formula (Lemma 3,
`\label{eaqehull}`), the EAQEC code construction from binary trace codes of quaternary codes
(Theorem 6, `\label{eaql}`), and the concrete maximal-entanglement EAQEC witnesses in Table 2.

## Main declarations

* `Papers.«arxiv-2309.01983».eaqecSymplecticForm`,
  `Papers.«arxiv-2309.01983».symplecticWeight`,
  `Papers.«arxiv-2309.01983».EAQECStabilizerCode`,
  `Papers.«arxiv-2309.01983».EAQECStabilizerCode.logicalDim`,
  `Papers.«arxiv-2309.01983».EAQECStabilizerCode.aliceCentralizer`,
  `Papers.«arxiv-2309.01983».HasEAQECParams`,
  `Papers.«arxiv-2309.01983».eaqecRate`, `Papers.«arxiv-2309.01983».eaqecNetRate`,
  `Papers.«arxiv-2309.01983».IsMaximalEntanglementEAQEC`,
  `Papers.«arxiv-2309.01983».IsStandardStabilizerEAQEC`,
  `Papers.«arxiv-2309.01983».IsCatalyticEAQEC`: symplectic stabilizer model and parameters of
  `[[n, k, d; c]]_q` EAQEC codes (`acc_code.tex`, lines 527–530).
* `Papers.«arxiv-2309.01983».hasEAQECParams_of_parityCheck`: Proposition 12 (`\label{eaqebase}`,
  Wilde & Brun 2008, Corollary 1) constructing an `[[n, k₁ + k₂ - n + c, min d₁ d₂; c]]_q` EAQEC
  code with `c = rank(H₁ * H₂ᵀ)` from two classical linear codes.
* `Papers.«arxiv-2309.01983».rank_mul_transpose_eq_finrank_euclideanDual_sub_finrank_euclideanHull`
  (Lemma 3, `\label{eaqehull}`, Guenda, Jitman, Gulliver 2018, Proposition 3.1): expresses
  `rank(H * Hᵀ) = dim(C^\perp) - dim(C ⊓ C^\perp)`.
* `Papers.«arxiv-2309.01983».hasEAQECParams_traceCode`: Theorem 6 (`\label{eaql}`) constructing an
  `[[n, k - dim(hull(Tr(C))), d; rank(H * Hᵀ)]]_2` EAQEC code from the binary trace code `Tr(C)`.
* `Papers.«arxiv-2309.01983».accCodeOfGenVec`, `Papers.«arxiv-2309.01983».table2Row1_eaqec`,
  `Papers.«arxiv-2309.01983».table2Row2_eaqec`, `Papers.«arxiv-2309.01983».table2Row3_eaqec`:
  concrete Table 2 maximal-entanglement EAQEC witnesses `[[3, 2, 2; 1]]_2`, `[[9, 2, 6; 7]]_2`,
  and `[[15, 2, 10; 13]]_2`.

## Source correspondence

* `acc_code.tex` (`arXiv:2309.01983v1`), Section 5
  (`\label{Sec.8}`, lines 524–600): Proposition 12 (`\label{eaqebase}`), Lemma 3
  (`\label{eaqehull}`), Theorem 6 (`\label{eaql}`), and Table 2.
-/

@[expose] public section

namespace Papers.arxiv_2309_01983

open Finset Matrix Polynomial

/-! ### Symplectic EAQEC stabilizer carrier and parameters -/

section StabilizerFormalism

/-- The symplectic bilinear form on Alice's `n` physical qudits and Bob's `c` ebits over a field
`F`, sending `((xA, zA, xB, zB), (xA', zA', xB', zB'))` to
`(xA ⬝ᵥ zA' - zA ⬝ᵥ xA') + (xB ⬝ᵥ zB' - zB ⬝ᵥ xB')`. -/
noncomputable def eaqecSymplecticForm {F : Type*} [Field F] (n c : ℕ) :
    LinearMap.BilinForm F ((Fin n → F) × (Fin n → F) × (Fin c → F) × (Fin c → F)) :=
  LinearMap.mk₂ F
    (fun u v ↦ (u.1 ⬝ᵥ v.2.1 - u.2.1 ⬝ᵥ v.1) + (u.2.2.1 ⬝ᵥ v.2.2.2 - u.2.2.2 ⬝ᵥ v.2.2.1))
    (fun u₁ u₂ v ↦ by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]
      ring)
    (fun r u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
      ring)
    (fun r u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
      ring)

/-- Defining equation for `eaqecSymplecticForm`. -/
theorem eaqecSymplecticForm_def {F : Type*} [Field F] (n c : ℕ) :
    eaqecSymplecticForm (F := F) n c =
      LinearMap.mk₂ F
        (fun u v ↦ (u.1 ⬝ᵥ v.2.1 - u.2.1 ⬝ᵥ v.1) + (u.2.2.1 ⬝ᵥ v.2.2.2 - u.2.2.2 ⬝ᵥ v.2.2.1))
        (fun u₁ u₂ v ↦ by
          simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]
          ring)
        (fun r u v ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
          ring)
        (fun u v₁ v₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
          ring)
        (fun r u v ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
          ring) := rfl

/-- Evaluation of `eaqecSymplecticForm` on expanded tuples. -/
@[simp, grind =]
theorem eaqecSymplecticForm_apply {F : Type*} [Field F] (n c : ℕ)
    (xA zA xA' zA' : Fin n → F) (xB zB xB' zB' : Fin c → F) :
    eaqecSymplecticForm n c (xA, zA, xB, zB) (xA', zA', xB', zB') =
      (xA ⬝ᵥ zA' - zA ⬝ᵥ xA') + (xB ⬝ᵥ zB' - zB ⬝ᵥ xB') := rfl

/-- The symplectic form is alternating (`ω(u, u) = 0`). -/
@[simp]
theorem eaqecSymplecticForm_self {F : Type*} [Field F] (n c : ℕ)
    (u : (Fin n → F) × (Fin n → F) × (Fin c → F) × (Fin c → F)) :
    eaqecSymplecticForm n c u u = 0 := by
  rcases u with ⟨xA, zA, xB, zB⟩
  rw [eaqecSymplecticForm_apply, dotProduct_comm xA zA, dotProduct_comm xB zB]
  ring

/-- The symplectic form is skew-symmetric (`ω(u, v) = -ω(v, u)`). -/
theorem eaqecSymplecticForm_skew {F : Type*} [Field F] (n c : ℕ)
    (u v : (Fin n → F) × (Fin n → F) × (Fin c → F) × (Fin c → F)) :
    eaqecSymplecticForm n c u v = -eaqecSymplecticForm n c v u := by
  rcases u with ⟨xA, zA, xB, zB⟩
  rcases v with ⟨xA', zA', xB', zB'⟩
  rw [eaqecSymplecticForm_apply, eaqecSymplecticForm_apply, dotProduct_comm xA zA',
    dotProduct_comm zA xA', dotProduct_comm xB zB', dotProduct_comm zB xB']
  ring

/-- A subspace spanned by pairwise symplectically orthogonal vectors is isotropic. -/
theorem eaqecSymplecticForm_span_eq_zero {F : Type*} [Field F] (n c : ℕ)
    {S : Set ((Fin n → F) × (Fin n → F) × (Fin c → F) × (Fin c → F))}
    (hS : ∀ x ∈ S, ∀ y ∈ S, eaqecSymplecticForm n c x y = 0) :
    ∀ u ∈ Submodule.span F S, ∀ v ∈ Submodule.span F S, eaqecSymplecticForm n c u v = 0 := by
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem x hx =>
    induction hv using Submodule.span_induction with
    | mem y hy => exact hS x hx y hy
    | zero => simp
    | add y₁ y₂ _ _ ihy₁ ihy₂ =>
      rw [map_add (eaqecSymplecticForm n c x), ihy₁, ihy₂, add_zero]
    | smul r y _ ihy =>
      rw [map_smul (eaqecSymplecticForm n c x), ihy, smul_zero]
  | zero => simp
  | add u₁ u₂ _ _ ihu₁ ihu₂ => rw [map_add, LinearMap.add_apply, ihu₁, ihu₂, add_zero]
  | smul r u _ ihu => rw [map_smul, LinearMap.smul_apply, ihu, smul_zero]

/-- Symplectic weight `wt_S(eX, eZ)` of an `n`-qudit Pauli error `(eX, eZ)`: the number of
coordinates `i : Fin n` where `eX i ≠ 0 ∨ eZ i ≠ 0`. -/
def symplecticWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (e : (Fin n → F) × (Fin n → F)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ e.1 i ≠ 0 ∨ e.2 i ≠ 0).card

/-- Defining equation for `symplecticWeight`. -/
theorem symplecticWeight_def {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (e : (Fin n → F) × (Fin n → F)) :
    symplecticWeight e = (Finset.univ.filter fun i : Fin n ↦ e.1 i ≠ 0 ∨ e.2 i ≠ 0).card := rfl

/-- The symplectic weight of `0` is `0`. -/
@[simp]
theorem symplecticWeight_zero {F : Type*} [Zero F] [DecidableEq F] (n : ℕ) :
    symplecticWeight (0 : (Fin n → F) × (Fin n → F)) = 0 := by
  simp [symplecticWeight_def]

/-- Symplectic weight is zero if and only if the error is `0`. -/
@[simp]
theorem symplecticWeight_eq_zero_iff {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (e : (Fin n → F) × (Fin n → F)) :
    symplecticWeight e = 0 ↔ e = 0 := by
  rw [symplecticWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext i
    · have hi := h (Finset.mem_univ i)
      push Not at hi
      exact hi.1
    · have hi := h (Finset.mem_univ i)
      push Not at hi
      exact hi.2
  · rintro rfl i _
    simp

/-- The Hamming weight of the `X`-component is at most the symplectic weight. -/
theorem hammingNorm_fst_le_symplecticWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (e : (Fin n → F) × (Fin n → F)) :
    hammingNorm e.1 ≤ symplecticWeight e := by
  rw [hammingNorm, symplecticWeight_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inl hi

/-- The Hamming weight of the `Z`-component is at most the symplectic weight. -/
theorem hammingNorm_snd_le_symplecticWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (e : (Fin n → F) × (Fin n → F)) :
    hammingNorm e.2 ≤ symplecticWeight e := by
  rw [hammingNorm, symplecticWeight_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inr hi

/-- Symplectic weight of a pure `Z`-error `(0, z)` equals the Hamming weight of `z`. -/
@[simp]
theorem symplecticWeight_fst_zero {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (z : Fin n → F) :
    symplecticWeight ((0 : Fin n → F), z) = hammingNorm z := by
  rw [symplecticWeight_def, hammingNorm]
  congr 1
  ext i
  simp

/-- Symplectic weight of a pure `X`-error `(x, 0)` equals the Hamming weight of `x`. -/
@[simp]
theorem symplecticWeight_snd_zero {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) :
    symplecticWeight (x, (0 : Fin n → F)) = hammingNorm x := by
  rw [symplecticWeight_def, hammingNorm]
  congr 1
  ext i
  simp

/-- An entanglement-assisted quantum stabilizer code over `F` using `n` physical qudits on Alice's
side and `c` maximally entangled ebits shared with Bob (`acc_code.tex`, lines 527–530). -/
structure EAQECStabilizerCode (F : Type*) [Field F] (n c : ℕ) where
  /-- The isotropic stabilizer subspace inside `F^n × F^n × F^c × F^c`. -/
  stabilizer : Submodule F ((Fin n → F) × (Fin n → F) × (Fin c → F) × (Fin c → F))
  /-- Commutativity (isotropy) of the stabilizer group under the symplectic form. -/
  isotropic : ∀ u ∈ stabilizer, ∀ v ∈ stabilizer, eaqecSymplecticForm n c u v = 0
  /-- The stabilizer has dimension at most `n + c`. -/
  finrank_le : Module.finrank F stabilizer ≤ n + c

/-- Number of encoded logical qudits `k = (n + c) - dim(S)` of an EAQEC stabilizer code. -/
noncomputable def EAQECStabilizerCode.logicalDim {F : Type*} [Field F] {n c : ℕ}
    (C : EAQECStabilizerCode F n c) : ℕ :=
  (n + c) - Module.finrank F C.stabilizer

/-- Defining equation for `EAQECStabilizerCode.logicalDim`. -/
theorem EAQECStabilizerCode.logicalDim_def {F : Type*} [Field F] {n c : ℕ}
    (C : EAQECStabilizerCode F n c) :
    C.logicalDim = (n + c) - Module.finrank F C.stabilizer := rfl

/-- The logical dimension of an EAQEC stabilizer code is at most `n + c`. -/
theorem EAQECStabilizerCode.logicalDim_le {F : Type*} [Field F] {n c : ℕ}
    (C : EAQECStabilizerCode F n c) :
    C.logicalDim ≤ n + c :=
  Nat.sub_le (n + c) (Module.finrank F C.stabilizer)

/-- Alice-side centralizer of an EAQEC stabilizer code: local Pauli errors `(eX, eZ)` on Alice's
`n` qudits (extended by `0` on Bob's `c` ebits) that commute with every stabilizer element. -/
def EAQECStabilizerCode.aliceCentralizer {F : Type*} [Field F] {n c : ℕ}
    (C : EAQECStabilizerCode F n c) : Submodule F ((Fin n → F) × (Fin n → F)) where
  carrier := {e | ∀ u ∈ C.stabilizer, eaqecSymplecticForm n c (e.1, e.2, 0, 0) u = 0}
  zero_mem' u _ := by
    rcases u with ⟨xA, zA, xB, zB⟩
    simp [eaqecSymplecticForm_apply]
  add_mem' {e₁ e₂} he₁ he₂ u hu := by
    have hvec : ((e₁ + e₂).1, (e₁ + e₂).2, (0 : Fin c → F), (0 : Fin c → F)) =
        (e₁.1, e₁.2, 0, 0) + (e₂.1, e₂.2, 0, 0) := by
      ext <;> simp
    rw [hvec, map_add, LinearMap.add_apply, he₁ u hu, he₂ u hu, add_zero]
  smul_mem' r {e} he u hu := by
    have hvec : ((r • e).1, (r • e).2, (0 : Fin c → F), (0 : Fin c → F)) =
        r • (e.1, e.2, 0, 0) := by
      ext <;> simp
    rw [hvec, map_smul, LinearMap.smul_apply, he u hu, smul_zero]

/-- Defining equation for `EAQECStabilizerCode.aliceCentralizer`. -/
theorem EAQECStabilizerCode.aliceCentralizer_def {F : Type*} [Field F] {n c : ℕ}
    (C : EAQECStabilizerCode F n c) :
    (C.aliceCentralizer : Set ((Fin n → F) × (Fin n → F))) =
      {e | ∀ u ∈ C.stabilizer, eaqecSymplecticForm n c (e.1, e.2, 0, 0) u = 0} := rfl

/-- Membership characterization for `EAQECStabilizerCode.aliceCentralizer`. -/
@[simp, grind =]
theorem EAQECStabilizerCode.mem_aliceCentralizer {F : Type*} [Field F] {n c : ℕ}
    {C : EAQECStabilizerCode F n c} {e : (Fin n → F) × (Fin n → F)} :
    e ∈ C.aliceCentralizer ↔ ∀ u ∈ C.stabilizer, eaqecSymplecticForm n c (e.1, e.2, 0, 0) u = 0 :=
  Iff.rfl

/-- Existence of an `[[n, k, d; c]]_q` EAQEC stabilizer code over `F`. -/
def HasEAQECParams (F : Type*) [Field F] [DecidableEq F] (n k d c : ℕ) : Prop :=
  ∃ C : EAQECStabilizerCode F n c, C.logicalDim = k ∧
    ∀ e ∈ C.aliceCentralizer, e ≠ 0 → (e.1, e.2, 0, 0) ∉ C.stabilizer → d ≤ symplecticWeight e

/-- Defining equation for `HasEAQECParams`. -/
theorem hasEAQECParams_def (F : Type*) [Field F] [DecidableEq F] (n k d c : ℕ) :
    HasEAQECParams F n k d c ↔
      ∃ C : EAQECStabilizerCode F n c, C.logicalDim = k ∧
        ∀ e ∈ C.aliceCentralizer, e ≠ 0 → (e.1, e.2, 0, 0) ∉ C.stabilizer →
          d ≤ symplecticWeight e :=
  Iff.rfl

/-- Characterization of `HasEAQECParams`. -/
@[simp, grind =]
theorem hasEAQECParams_iff (F : Type*) [Field F] [DecidableEq F] (n k d c : ℕ) :
    HasEAQECParams F n k d c ↔
      ∃ C : EAQECStabilizerCode F n c, C.logicalDim = k ∧
        ∀ e ∈ C.aliceCentralizer, e ≠ 0 → (e.1, e.2, 0, 0) ∉ C.stabilizer →
          d ≤ symplecticWeight e :=
  Iff.rfl

/-- Rate `k / n` of an `[[n, k, d; c]]_q` EAQEC code (`acc_code.tex`, line 527). -/
def eaqecRate (n k : ℕ) : ℚ :=
  (k : ℚ) / n

/-- Defining equation for `eaqecRate`. -/
theorem eaqecRate_def (n k : ℕ) : eaqecRate n k = (k : ℚ) / n := rfl

/-- Net rate `(k - c) / n` of an `[[n, k, d; c]]_q` EAQEC code (`acc_code.tex`, line 527). -/
def eaqecNetRate (n k c : ℕ) : ℚ :=
  ((k : ℤ) - c) / n

/-- Defining equation for `eaqecNetRate`. -/
theorem eaqecNetRate_def (n k c : ℕ) : eaqecNetRate n k c = ((k : ℤ) - c) / n := rfl

/-- An `[[n, k, d; c]]_q` EAQEC code is a maximal-entanglement EAQEC code when `c = n - k`
(`acc_code.tex`, line 527). -/
def IsMaximalEntanglementEAQEC (n k c : ℕ) : Prop :=
  c = n - k

/-- Defining equation for `IsMaximalEntanglementEAQEC`. -/
theorem isMaximalEntanglementEAQEC_def (n k c : ℕ) :
    IsMaximalEntanglementEAQEC n k c ↔ c = n - k := Iff.rfl

/-- Characterization of `IsMaximalEntanglementEAQEC`. -/
@[simp, grind =]
theorem isMaximalEntanglementEAQEC_iff (n k c : ℕ) :
    IsMaximalEntanglementEAQEC n k c ↔ c = n - k := Iff.rfl

/-- An EAQEC code is a standard stabilizer code when `c = 0` (`acc_code.tex`, line 529). -/
def IsStandardStabilizerEAQEC (c : ℕ) : Prop :=
  c = 0

/-- Defining equation for `IsStandardStabilizerEAQEC`. -/
theorem isStandardStabilizerEAQEC_def (c : ℕ) :
    IsStandardStabilizerEAQEC c ↔ c = 0 := Iff.rfl

/-- Characterization of `IsStandardStabilizerEAQEC`. -/
@[simp, grind =]
theorem isStandardStabilizerEAQEC_iff (c : ℕ) :
    IsStandardStabilizerEAQEC c ↔ c = 0 := Iff.rfl

/-- A catalytic EAQEC code has positive net rate (`c < k`, `acc_code.tex`, line 529). -/
def IsCatalyticEAQEC (k c : ℕ) : Prop :=
  c < k

/-- Defining equation for `IsCatalyticEAQEC`. -/
theorem isCatalyticEAQEC_def (k c : ℕ) :
    IsCatalyticEAQEC k c ↔ c < k := Iff.rfl

/-- Characterization of `IsCatalyticEAQEC`. -/
@[simp, grind =]
theorem isCatalyticEAQEC_iff (k c : ℕ) :
    IsCatalyticEAQEC k c ↔ c < k := Iff.rfl

/-- A catalytic EAQEC code of positive blocklength `n` has strictly positive net rate. -/
theorem eaqecNetRate_pos_of_isCatalyticEAQEC {n k c : ℕ} (hn : 0 < n)
    (hcat : IsCatalyticEAQEC k c) :
    0 < eaqecNetRate n k c := by
  rw [eaqecNetRate_def]
  rw [isCatalyticEAQEC_iff] at hcat
  have hnum : (0 : ℚ) < (k : ℤ) - (c : ℤ) := by
    exact_mod_cast (Int.sub_pos.mpr (Int.ofNat_lt.mpr hcat))
  have hden : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  exact div_pos hnum hden

end StabilizerFormalism

/-! ### Proposition 12 (`\label{eaqebase}`): Wilde–Brun CSS EAQEC construction -/

section PropositionTwelve

private lemma exists_mul_transpose_eq_of_rank_eq {F : Type*} [Field F] {r₁ r₂ c : ℕ}
    (M : Matrix (Fin r₁) (Fin r₂) F) (hrank : M.rank = c) :
    ∃ (A : Matrix (Fin r₁) (Fin c) F) (B : Matrix (Fin r₂) (Fin c) F), M = A * Bᵀ := by
  let R : Submodule F (Fin r₁ → F) := LinearMap.range M.mulVecLin
  have hfinrank : Module.finrank F R = c := by
    simpa [R, Matrix.rank] using hrank
  let b : Module.Basis (Fin c) F R := (Module.finBasis F R).reindex (finCongr hfinrank)
  let A : Matrix (Fin r₁) (Fin c) F := Matrix.of fun i l ↦ (b l : Fin r₁ → F) i
  have hcol_mem : ∀ j : Fin r₂, M.col j ∈ R := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx
      simp [hx]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  let B : Matrix (Fin r₂) (Fin c) F :=
    Matrix.of fun j l ↦ b.repr ⟨M.col j, hcol_mem j⟩ l
  refine ⟨A, B, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hrepr :
      (∑ l : Fin c, b.repr ⟨M.col j, hcol_mem j⟩ l • (b l : Fin r₁ → F)) i = M.col j i := by
    have h := congrArg (fun v : R ↦ (v : Fin r₁ → F) i) (b.sum_repr ⟨M.col j, hcol_mem j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h
  simp only [A, B, Matrix.transpose_apply, Matrix.of_apply]
  have hterm : (∑ l : Fin c, (b l : Fin r₁ → F) i * b.repr ⟨M.col j, hcol_mem j⟩ l) =
      (∑ l : Fin c, b.repr ⟨M.col j, hcol_mem j⟩ l • (b l : Fin r₁ → F)) i := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [mul_comm]
  rw [hterm, hrepr]
  rfl

private noncomputable def cssEAQECStabilizer {F : Type*} [Field F] {n c r₁ r₂ : ℕ}
    (H₁ : Matrix (Fin r₁) (Fin n) F) (H₂ : Matrix (Fin r₂) (Fin n) F)
    (A : Matrix (Fin r₁) (Fin c) F) (B : Matrix (Fin r₂) (Fin c) F)
    (hfac : H₁ * H₂ᵀ = A * Bᵀ)
    (hli₁ : LinearIndependent F H₁.row) (hli₂ : LinearIndependent F H₂.row)
    (hdim : r₁ + r₂ ≤ n + c) :
    EAQECStabilizerCode F n c where
  stabilizer :=
    Submodule.span F
      (Set.range (fun i : Fin r₁ ↦ (H₁.row i, (0 : Fin n → F), A.row i, (0 : Fin c → F))) ∪
        Set.range (fun j : Fin r₂ ↦ ((0 : Fin n → F), H₂.row j, (0 : Fin c → F), -B.row j)))
  isotropic := by
    refine eaqecSymplecticForm_span_eq_zero n c ?_
    rintro u (⟨i, rfl⟩ | ⟨j, rfl⟩) v (⟨i', rfl⟩ | ⟨j', rfl⟩)
    · simp
    · rw [eaqecSymplecticForm_apply]
      have hdot : H₁.row i ⬝ᵥ H₂.row j' = A.row i ⬝ᵥ B.row j' := by
        have hij := congrFun (congrFun hfac i) j'
        simpa [Matrix.mul_apply, Matrix.row, dotProduct] using hij
      simp [hdot]
    · rw [eaqecSymplecticForm_skew, eaqecSymplecticForm_apply]
      have hdot : H₁.row i' ⬝ᵥ H₂.row j = A.row i' ⬝ᵥ B.row j := by
        have hij := congrFun (congrFun hfac i') j
        simpa [Matrix.mul_apply, Matrix.row, dotProduct] using hij
      simp [hdot]
    · simp
  finrank_le := by
    let g := Sum.elim
      (fun i : Fin r₁ ↦ (H₁.row i, (0 : Fin n → F), A.row i, (0 : Fin c → F)))
      (fun j : Fin r₂ ↦ ((0 : Fin n → F), H₂.row j, (0 : Fin c → F), -B.row j))
    have hrange :
        (Set.range (fun i : Fin r₁ ↦ (H₁.row i, (0 : Fin n → F), A.row i, (0 : Fin c → F))) ∪
          Set.range (fun j : Fin r₂ ↦ ((0 : Fin n → F), H₂.row j, (0 : Fin c → F), -B.row j))) =
          Set.range g := by
      ext x
      simp only [g, Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    have hli : LinearIndependent F g := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      rw [Fintype.sum_sum_type] at hα
      have h1 : ∑ i : Fin r₁, α (Sum.inl i) • H₁.row i = 0 := by
        have hf := congrArg Prod.fst hα
        simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero, g, Sum.elim_inl, Sum.elim_inr,
          Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero] at hf
        exact hf
      have h2 : ∑ j : Fin r₂, α (Sum.inr j) • H₂.row j = 0 := by
        have hs := congrArg (fun x ↦ x.2.1) hα
        simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.snd_zero,
          Prod.fst_zero, g, Sum.elim_inl, Sum.elim_inr, Prod.smul_snd, Prod.smul_fst, smul_zero,
          Finset.sum_const_zero, zero_add] at hs
        exact hs
      intro s
      cases s with
      | inl i => exact Fintype.linearIndependent_iff.mp hli₁ (fun i ↦ α (Sum.inl i)) h1 i
      | inr j => exact Fintype.linearIndependent_iff.mp hli₂ (fun j ↦ α (Sum.inr j)) h2 j
    rw [hrange, finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hdim

private theorem finrank_cssEAQECStabilizer {F : Type*} [Field F] {n c r₁ r₂ : ℕ}
    (H₁ : Matrix (Fin r₁) (Fin n) F) (H₂ : Matrix (Fin r₂) (Fin n) F)
    (A : Matrix (Fin r₁) (Fin c) F) (B : Matrix (Fin r₂) (Fin c) F)
    (hfac : H₁ * H₂ᵀ = A * Bᵀ)
    (hli₁ : LinearIndependent F H₁.row) (hli₂ : LinearIndependent F H₂.row)
    (hdim : r₁ + r₂ ≤ n + c) :
    Module.finrank F (cssEAQECStabilizer H₁ H₂ A B hfac hli₁ hli₂ hdim).stabilizer = r₁ + r₂ := by
  let g := Sum.elim
    (fun i : Fin r₁ ↦ (H₁.row i, (0 : Fin n → F), A.row i, (0 : Fin c → F)))
    (fun j : Fin r₂ ↦ ((0 : Fin n → F), H₂.row j, (0 : Fin c → F), -B.row j))
  have hrange :
      (Set.range (fun i : Fin r₁ ↦ (H₁.row i, (0 : Fin n → F), A.row i, (0 : Fin c → F))) ∪
        Set.range (fun j : Fin r₂ ↦ ((0 : Fin n → F), H₂.row j, (0 : Fin c → F), -B.row j))) =
        Set.range g := by
    ext x
    simp only [g, Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  have hli : LinearIndependent F g := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    rw [Fintype.sum_sum_type] at hα
    have h1 : ∑ i : Fin r₁, α (Sum.inl i) • H₁.row i = 0 := by
      have hf := congrArg Prod.fst hα
      simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero, g, Sum.elim_inl, Sum.elim_inr,
        Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero] at hf
      exact hf
    have h2 : ∑ j : Fin r₂, α (Sum.inr j) • H₂.row j = 0 := by
      have hs := congrArg (fun x ↦ x.2.1) hα
      simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.snd_zero,
        Prod.fst_zero, g, Sum.elim_inl, Sum.elim_inr, Prod.smul_snd, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, zero_add] at hs
      exact hs
    intro s
    cases s with
    | inl i => exact Fintype.linearIndependent_iff.mp hli₁ (fun i ↦ α (Sum.inl i)) h1 i
    | inr j => exact Fintype.linearIndependent_iff.mp hli₂ (fun j ↦ α (Sum.inr j)) h2 j
  change Module.finrank F (Submodule.span F _) = r₁ + r₂
  rw [hrange, finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- **Proposition 12 (`\label{eaqebase}`, Wilde & Brun 2008, Corollary 1)**: Given two linear codes
`C₁ : [n, k₁, d₁]_q` and `C₂ : [n, k₂, d₂]_q` over a field `F` with full-row-rank parity-check
matrices `H₁` and `H₂`, let `c = rank(H₁ * H₂ᵀ)`. Then `k₁ + k₂ + c ≥ n` and there exists an
`[[n, k₁ + k₂ + c - n, min d₁ d₂; c]]_q` EAQEC stabilizer code. -/
theorem hasEAQECParams_of_parityCheck {F : Type*} [Field F] [DecidableEq F]
    {n k₁ k₂ d₁ d₂ r₁ r₂ : ℕ}
    {C₁ C₂ : TauCeti.LinearCode F (Fin n)}
    (hk₁ : Module.finrank F C₁ = k₁) (hk₂ : Module.finrank F C₂ = k₂)
    (hd₁ : ∀ x ∈ C₁, x ≠ 0 → d₁ ≤ hammingNorm x)
    (hd₂ : ∀ x ∈ C₂, x ≠ 0 → d₂ ≤ hammingNorm x)
    {H₁ : Matrix (Fin r₁) (Fin n) F} {H₂ : Matrix (Fin r₂) (Fin n) F}
    (hH₁ : C₁.IsParityCheckMatrix H₁) (hli₁ : LinearIndependent F H₁.row)
    (hH₂ : C₂.IsParityCheckMatrix H₂) (hli₂ : LinearIndependent F H₂.row) :
    let c := (H₁ * H₂ᵀ).rank
    k₁ + k₂ + c ≥ n ∧ HasEAQECParams F n (k₁ + k₂ + c - n) (min d₁ d₂) c := by
  have hr₁ : r₁ = n - k₁ := by
    have hcard :=
      TauCeti.LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
        hH₁ hli₁
    simpa [hk₁] using hcard
  have hr₂ : r₂ = n - k₂ := by
    have hcard :=
      TauCeti.LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
        hH₂ hli₂
    simpa [hk₂] using hcard
  have hk₁_le : k₁ ≤ n := by
    rw [← hk₁]
    simpa using Submodule.finrank_le C₁
  have hk₂_le : k₂ ≤ n := by
    rw [← hk₂]
    simpa using Submodule.finrank_le C₂
  have hsylv : r₁ ≤ (H₁ * H₂ᵀ).rank + k₂ := by
    have hsum := rank_mul_transpose_add_finrank_generatedBy_inf_checkedBy H₁ H₂
    have hgen : Module.finrank F H₁.generatedBy = r₁ := by
      rw [Matrix.finrank_generatedBy, hli₁.rank_matrix, Fintype.card_fin]
    have hchk : H₂.checkedBy = C₂ := (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH₂
    have hinf : Module.finrank F ↥(H₁.generatedBy ⊓ H₂.checkedBy) ≤ k₂ := by
      rw [hchk, ← hk₂]
      exact Submodule.finrank_mono inf_le_right
    omega
  obtain ⟨A, B, hfac⟩ := exists_mul_transpose_eq_of_rank_eq (H₁ * H₂ᵀ) rfl
  dsimp only
  generalize hc : (H₁ * H₂ᵀ).rank = c at hsylv A B hfac ⊢
  have hsum_le : r₁ + r₂ ≤ n + c := by omega
  have hk_bound : k₁ + k₂ + c ≥ n := by omega
  let Q := cssEAQECStabilizer H₁ H₂ A B hfac hli₁ hli₂ hsum_le
  refine ⟨hk_bound, Q, ?_, ?_⟩
  · rw [EAQECStabilizerCode.logicalDim_def, finrank_cssEAQECStabilizer]
    apply Nat.sub_eq_of_eq_add
    rw [hr₁, hr₂]
    have hk1 : (n - k₁) + k₁ = n := Nat.sub_add_cancel hk₁_le
    have hk2 : (n - k₂) + k₂ = n := Nat.sub_add_cancel hk₂_le
    omega
  · intro e he he0 _
    rw [EAQECStabilizerCode.mem_aliceCentralizer] at he
    have heZ_mem : e.2 ∈ C₁ := by
      rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH₁]
      ext i
      have hgen_mem :
          (H₁.row i, (0 : Fin n → F), A.row i, (0 : Fin c → F)) ∈ Q.stabilizer :=
        Submodule.subset_span (Or.inl ⟨i, rfl⟩)
      have hortho := he _ hgen_mem
      rw [eaqecSymplecticForm_apply] at hortho
      have hdot : H₁.row i ⬝ᵥ e.2 = 0 := by
        rw [dotProduct_comm]
        simpa using hortho
      exact hdot
    have heX_mem : e.1 ∈ C₂ := by
      rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH₂]
      ext j
      have hgen_mem :
          ((0 : Fin n → F), H₂.row j, (0 : Fin c → F), -B.row j) ∈ Q.stabilizer :=
        Submodule.subset_span (Or.inr ⟨j, rfl⟩)
      have hortho := he _ hgen_mem
      rw [eaqecSymplecticForm_apply] at hortho
      have hdot : H₂.row j ⬝ᵥ e.1 = 0 := by
        rw [dotProduct_comm]
        simpa using hortho
      exact hdot
    have hcases : e.1 ≠ 0 ∨ e.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact he0 (Prod.ext hboth.1 hboth.2)
    rcases hcases with hx | hz
    · exact le_trans (min_le_right d₁ d₂)
        (le_trans (hd₂ e.1 heX_mem hx) (hammingNorm_fst_le_symplecticWeight e))
    · exact le_trans (min_le_left d₁ d₂)
        (le_trans (hd₁ e.2 heZ_mem hz) (hammingNorm_snd_le_symplecticWeight e))

end PropositionTwelve

/-! ### Lemma 3 (`\label{eaqehull}`) and Theorem 6 (`\label{eaql}`) -/

section TraceCodeEAQEC

/-- **Lemma 3 (`\label{eaqehull}`, Guenda, Jitman, Gulliver 2018, Proposition 3.1)**: For any linear
code `C` of length `n` over a field `F` with parity-check matrix `H`,
`rank(H * Hᵀ) = dim(C^\perp) - dim(C ⊓ C^\perp)`. -/
theorem rank_mul_transpose_eq_finrank_euclideanDual_sub_finrank_euclideanHull
    {F : Type*} [Field F] {n m : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    {H : Matrix (Fin m) (Fin n) F} (hH : C.IsParityCheckMatrix H) :
    (H * Hᵀ).rank =
      Module.finrank F (Submodule.euclideanDual C) - Module.finrank F (euclideanHull C) := by
  have hgen : H.generatedBy = Submodule.euclideanDual C :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
      ((TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual).mp hH)
  have hchk : H.checkedBy = C :=
    (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH
  have hsum := rank_mul_transpose_add_finrank_generatedBy_inf_checkedBy H H
  rw [hgen, hchk, inf_comm, ← euclideanHull_def] at hsum
  omega

/-- **Theorem 6 (`\label{eaql}`)**: Let `C` be an additive code of length `n` over a field `F` of
order four whose binary trace code `Tr(C)` has dimension `k`, minimum Hamming distance bound `d`,
and full-row-rank parity-check matrix `H`. Then there exists an
`[[n, k - dim(hull(Tr(C))), d; rank(H * Hᵀ)]]_2` EAQEC code. -/
theorem hasEAQECParams_traceCode {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (_hF : Nat.card F = 4) {n d r : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F))
    (hd : ∀ x ∈ traceCode C, x ≠ 0 → d ≤ hammingNorm x)
    {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hH : (traceCode C).IsParityCheckMatrix H)
    (hli : LinearIndependent (ZMod 2) H.row) :
    let k := Module.finrank (ZMod 2) (traceCode C)
    HasEAQECParams (ZMod 2) n
      (k - Module.finrank (ZMod 2) (euclideanHull (traceCode C))) d (H * Hᵀ).rank := by
  intro k
  obtain ⟨_, hparams⟩ :=
    hasEAQECParams_of_parityCheck (rfl : Module.finrank (ZMod 2) (traceCode C) = k)
      (rfl : Module.finrank (ZMod 2) (traceCode C) = k) hd hd hH hli hH hli
  have hrank := rank_mul_transpose_eq_finrank_euclideanDual_sub_finrank_euclideanHull hH
  have hdual_sum := Submodule.finrank_add_finrank_euclideanDual (traceCode C)
  rw [Fintype.card_fin] at hdual_sum
  change k + Module.finrank (ZMod 2) (Submodule.euclideanDual (traceCode C)) = n at hdual_sum
  have hhull_le : Module.finrank (ZMod 2) (euclideanHull (traceCode C)) ≤ k :=
    Submodule.finrank_mono (euclideanHull_le (traceCode C))
  have hhull_le_dual :
      Module.finrank (ZMod 2) (euclideanHull (traceCode C)) ≤
        Module.finrank (ZMod 2) (Submodule.euclideanDual (traceCode C)) := by
    rw [euclideanHull_def]
    exact Submodule.finrank_mono inf_le_right
  have hdim_eq : k + k + (H * Hᵀ).rank - n =
      k - Module.finrank (ZMod 2) (euclideanHull (traceCode C)) := by
    omega
  rw [min_self] at hparams
  change HasEAQECParams (ZMod 2) n (k + k + (H * Hᵀ).rank - n) d (H * Hᵀ).rank at hparams
  rw [hdim_eq] at hparams
  exact hparams

/-- Corollary of Theorem 6 when `Tr(C)` is binary LCD (`Tr(C) ⊓ Tr(C)^\perp = ⊥`): `Tr(C)` yields
a maximal-entanglement `[[n, k, d; n - k]]_2` EAQEC code. -/
theorem hasEAQECParams_and_isMaximalEntanglement_traceCode_of_isLCD
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {n d r : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F))
    (hd : ∀ x ∈ traceCode C, x ≠ 0 → d ≤ hammingNorm x)
    (hLCD : (traceCode C).IsLCD)
    {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hH : (traceCode C).IsParityCheckMatrix H)
    (hli : LinearIndependent (ZMod 2) H.row) :
    let k := Module.finrank (ZMod 2) (traceCode C)
    (H * Hᵀ).rank = n - k ∧
      HasEAQECParams (ZMod 2) n k d (n - k) ∧
      IsMaximalEntanglementEAQEC n k (n - k) := by
  intro k
  have hhull_bot : euclideanHull (traceCode C) = ⊥ :=
    (isLCD_iff_euclideanHull_eq_bot (traceCode C)).mp hLCD
  have hhull_dim : Module.finrank (ZMod 2) (euclideanHull (traceCode C)) = 0 := by
    rw [hhull_bot, finrank_bot]
  have hrank : (H * Hᵀ).rank = n - k := by
    rw [rank_mul_transpose_eq_finrank_euclideanDual_sub_finrank_euclideanHull hH, hhull_dim,
      Nat.sub_zero]
    have hdual_sum := Submodule.finrank_add_finrank_euclideanDual (traceCode C)
    rw [Fintype.card_fin] at hdual_sum
    change k + Module.finrank (ZMod 2) (Submodule.euclideanDual (traceCode C)) = n at hdual_sum
    omega
  have hparams := hasEAQECParams_traceCode hF C hd hH hli
  dsimp only at hparams
  rw [hhull_dim, Nat.sub_zero, hrank] at hparams
  exact ⟨hrank, hparams, rfl⟩

end TraceCodeEAQEC

/-! ### Concrete Table 2 EAQEC code witnesses (`acc_code.tex`, lines 556–599) -/

section TableTwoWitnesses

/-- The additive conjucyclic code of length `n` over `F` generated by a single generator vector
`v : Fin n → F`, defined as the `ZMod 2`-span of all conjucyclic shifts `T^i(v)` (`i < 2n`). -/
noncomputable def accCodeOfGenVec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {n : ℕ} (v : Fin n → F) :
    Submodule (ZMod 2) (Fin n → F) :=
  Submodule.span (ZMod 2)
    (Set.range fun i : Fin (2 * n) ↦ (conjucyclicShiftEquiv hF n ^ (i : ℕ)) v)

/-- Defining equation for `accCodeOfGenVec`. -/
theorem accCodeOfGenVec_def {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {n : ℕ} (v : Fin n → F) :
    accCodeOfGenVec hF v =
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (2 * n) ↦ (conjucyclicShiftEquiv hF n ^ (i : ℕ)) v) := rfl

/-- The generator vector belongs to `accCodeOfGenVec hF v` whenever `0 < n`. -/
theorem mem_accCodeOfGenVec_self {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {n : ℕ} [NeZero n] (v : Fin n → F) :
    v ∈ accCodeOfGenVec hF v := by
  refine Submodule.subset_span ⟨⟨0, by have := NeZero.pos n; omega⟩, ?_⟩
  simp

/-- `accCodeOfGenVec hF v` is an additive conjucyclic code. -/
theorem isConjucyclicCode_accCodeOfGenVec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {n : ℕ} (v : Fin n → F) :
    IsConjucyclicCode hF (accCodeOfGenVec hF v) := by
  rw [isConjucyclicCode_iff_map_le, accCodeOfGenVec_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have hshift_eq : ∀ w : Fin n → F, conjucyclicShift hF n w = conjucyclicShiftEquiv hF n w := by
    intro w
    ext j
    simp only [conjucyclicShift_apply, conjucyclicShiftEquiv_apply]
  rw [hshift_eq, ← mul_apply_eq_comp, ← pow_succ']
  by_cases hi : (i : ℕ) + 1 < 2 * n
  · exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, hi⟩, rfl⟩
  · have heq : (i : ℕ) + 1 = 2 * n := by omega
    rw [heq, conjucyclicShiftEquiv_pow_two_mul_self]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      refine Submodule.subset_span ⟨⟨0, by omega⟩, ?_⟩
      simp

private lemma traceVec_conjucyclicShiftEquiv_pow {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) (n k : ℕ) (v : Fin n → F) :
    traceVec ((conjucyclicShiftEquiv hF n ^ k) v) =
      (TauCeti.cyclicShiftEquiv (ZMod 2) n ^ k) (traceVec v) := by
  have hstep : ∀ w : Fin n → F,
      traceVec (conjucyclicShiftEquiv hF n w) =
        TauCeti.cyclicShiftEquiv (ZMod 2) n (traceVec w) := by
    intro w
    ext i
    simp only [traceVec_apply, conjucyclicShiftEquiv_apply, TauCeti.cyclicShiftEquiv_apply]
    split_ifs
    · exact trace_conj hF _
    · rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, hstep, ih]

/-- The binary trace code of `accCodeOfGenVec hF v` is spanned by the cyclic shifts of
`traceVec v`. -/
theorem traceCode_accCodeOfGenVec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {n : ℕ} (v : Fin n → F) :
    traceCode (accCodeOfGenVec hF v) =
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (2 * n) ↦
          (TauCeti.cyclicShiftEquiv (ZMod 2) n ^ (i : ℕ)) (traceVec v)) := by
  rw [traceCode_def, accCodeOfGenVec_def, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp [traceVec_conjucyclicShiftEquiv_pow]

private def threeRepetitionVec (s : ℕ) (w : Fin 3 → ZMod 2) : Fin (3 * s) → ZMod 2 :=
  fun i ↦ w ⟨(i : ℕ) % 3, Nat.mod_lt _ (by decide)⟩

private def threeRepetitionParityCheck (s : ℕ) (_hs : 1 ≤ s) :
    Matrix (Fin (3 * s - 2)) (Fin (3 * s)) (ZMod 2) :=
  Matrix.of fun r c ↦
    if (r : ℕ) = 0 then
      if (c : ℕ) < 3 then 1 else 0
    else
      if (c : ℕ) = (r : ℕ) + 2 ∨ (c : ℕ) = ((r : ℕ) + 2) % 3 then 1 else 0

private lemma threeRepetition_traceCode_properties {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {s : ℕ} (hs : Odd s) (v : Fin (3 * s) → F)
    (htr : traceVec v = threeRepetitionVec s ![1, 1, 0]) :
    let C := accCodeOfGenVec hF v
    Module.finrank (ZMod 2) (traceCode C) = 2 ∧
      (∀ x ∈ traceCode C, x ≠ 0 → 2 * s ≤ hammingNorm x) ∧
      (traceCode C).IsLCD ∧
      HasEAQECParams (ZMod 2) (3 * s) 2 (2 * s) (3 * s - 2) ∧
      IsMaximalEntanglementEAQEC (3 * s) 2 (3 * s - 2) := by
  intro C
  have hs_pos : 1 ≤ s := Nat.succ_le_of_lt hs.pos
  have : NeZero (3 * s) := ⟨by omega⟩
  let u₀ : Fin (3 * s) → ZMod 2 := threeRepetitionVec s ![1, 1, 0]
  let u₁ : Fin (3 * s) → ZMod 2 := threeRepetitionVec s ![0, 1, 1]
  let u₂ : Fin (3 * s) → ZMod 2 := threeRepetitionVec s ![1, 0, 1]
  have hu_add : u₀ + u₁ = u₂ := by
    ext i
    simp only [u₀, u₁, u₂, Pi.add_apply, threeRepetitionVec]
    generalize (⟨(i : ℕ) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = r
    fin_cases r <;> decide
  have hshift_rep : ∀ (w : Fin 3 → ZMod 2),
      TauCeti.cyclicShift (ZMod 2) (3 * s) (threeRepetitionVec s w) =
        threeRepetitionVec s ![w 2, w 0, w 1] := by
    intro w
    ext i
    rw [TauCeti.cyclicShift_apply, threeRepetitionVec, threeRepetitionVec]
    by_cases hi0 : (i : ℕ) = 0
    · have hperm : ((TauCeti.cyclicShiftPerm (3 * s)).symm i : ℕ) = 3 * s - 1 := by
        rw [TauCeti.cyclicShiftPerm_symm_apply_val, hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hmod3 : (3 * s - 1) % 3 = 2 := by omega
      simp [hi0, hperm, hmod3]
    · have hperm : ((TauCeti.cyclicShiftPerm (3 * s)).symm i : ℕ) = (i : ℕ) - 1 := by
        rw [TauCeti.cyclicShiftPerm_symm_apply_val]
        have heq : (i : ℕ) + (3 * s - 1) = ((i : ℕ) - 1) + (3 * s) * 1 := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hmod_cases : (i : ℕ) % 3 = 0 ∨ (i : ℕ) % 3 = 1 ∨ (i : ℕ) % 3 = 2 := by omega
      rcases hmod_cases with hm | hm | hm
      · have hm' : ((i : ℕ) - 1) % 3 = 2 := by omega
        simp [hperm, hm, hm']
      · have hm' : ((i : ℕ) - 1) % 3 = 0 := by omega
        simp [hperm, hm, hm']
      · have hm' : ((i : ℕ) - 1) % 3 = 1 := by omega
        simp [hperm, hm, hm']
  have hshift_pow : ∀ k : ℕ,
      (TauCeti.cyclicShiftEquiv (ZMod 2) (3 * s) ^ k) u₀ =
        if k % 3 = 0 then u₀ else if k % 3 = 1 then u₁ else u₂ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change TauCeti.cyclicShift (ZMod 2) (3 * s)
        ((TauCeti.cyclicShiftEquiv (ZMod 2) (3 * s) ^ k) u₀) = _
      rw [ih]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with hk | hk | hk
      · have hk1 : (k + 1) % 3 = 1 := by omega
        simp only [hk, hk1, ↓reduceIte, one_ne_zero]
        rw [hshift_rep]
        congr 1
      · have hk1 : (k + 1) % 3 = 2 := by omega
        simp only [hk, hk1, ↓reduceIte, one_ne_zero, Nat.reduceEqDiff]
        rw [hshift_rep]
        congr 1
      · have hk1 : (k + 1) % 3 = 0 := by omega
        have hk2 : k % 3 ≠ 0 ∧ k % 3 ≠ 1 := by omega
        simp only [hk2.1, hk2.2, hk1, ↓reduceIte]
        rw [hshift_rep]
        congr 1
  have htr_eq : traceCode C = Submodule.span (ZMod 2) {u₀, u₁} := by
    rw [traceCode_accCodeOfGenVec, htr]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change (TauCeti.cyclicShiftEquiv (ZMod 2) (3 * s) ^ (i : ℕ)) u₀ ∈ _
      rw [hshift_pow]
      split_ifs
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · rw [← hu_add]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · refine Submodule.subset_span ⟨⟨0, by omega⟩, ?_⟩
        simp [u₀]
      · refine Submodule.subset_span ⟨⟨1, by omega⟩, ?_⟩
        have h1 := hshift_pow 1
        simp only [Nat.one_mod, one_ne_zero, ↓reduceIte] at h1
        exact h1
  let bvec : Fin 2 → (Fin (3 * s) → ZMod 2) := ![u₀, u₁]
  have hspan_b : traceCode C = Submodule.span (ZMod 2) (Set.range bvec) := by
    rw [htr_eq]
    congr 1
    ext x
    simp [bvec, or_comm]
  have hli_b : LinearIndependent (ZMod 2) bvec := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    rw [Fin.sum_univ_two] at hα
    have h0 := congrFun hα ⟨0, by omega⟩
    have h2 := congrFun hα ⟨2, by omega⟩
    simp only [bvec, Matrix.cons_val_zero, Matrix.cons_val_one, u₀, u₁, threeRepetitionVec,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Nat.zero_mod] at h0 h2
    have hmod2 : 2 % 3 = 2 := by decide
    simp only [hmod2, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue] at h0 h2
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h2
  have hfinrank : Module.finrank (ZMod 2) (traceCode C) = 2 := by
    rw [hspan_b, finrank_span_eq_card hli_b, Fintype.card_fin]
  have hmem_iff : ∀ x : Fin (3 * s) → ZMod 2,
      x ∈ traceCode C ↔ x = 0 ∨ x = u₀ ∨ x = u₁ ∨ x = u₂ := by
    intro x
    rw [hspan_b, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      rw [Fin.sum_univ_two]
      have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hc (c 0) with hc0 | hc0 <;> rcases hc (c 1) with hc1 | hc1
      · left; ext i; simp [hc0, hc1]
      · right; right; left; ext i; simp [hc0, hc1, bvec]
      · right; left; ext i; simp [hc0, hc1, bvec]
      · right; right; right
        rw [← hu_add]
        ext i; simp [hc0, hc1, bvec]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨![1, 0], by rw [Fin.sum_univ_two]; simp [bvec]⟩
      · exact ⟨![0, 1], by rw [Fin.sum_univ_two]; simp [bvec]⟩
      · exact ⟨![1, 1], by rw [Fin.sum_univ_two, ← hu_add]; simp [bvec]⟩
  have hwt_rep : ∀ w : Fin 3 → ZMod 2,
      hammingNorm (threeRepetitionVec s w) = s * hammingNorm w := by
    intro w
    rw [hammingNorm, hammingNorm]
    have hcard :
        (Finset.univ.filter fun i : Fin (3 * s) ↦ threeRepetitionVec s w i ≠ 0).card =
          ((Finset.univ : Finset (Fin s)) ×ˢ
            (Finset.univ.filter fun j : Fin 3 ↦ w j ≠ 0)).card := by
      refine Finset.card_bij
        (fun i _ ↦ (⟨(i : ℕ) / 3, by omega⟩, ⟨(i : ℕ) % 3, Nat.mod_lt _ (by decide)⟩))
        ?_ ?_ ?_
      · intro i hi
        have hi' : threeRepetitionVec s w i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩⟩
      · intro i₁ _ i₂ _ h
        have hq := congrArg (fun p : Fin s × Fin 3 ↦ (p.1 : ℕ)) h
        have hr := congrArg (fun p : Fin s × Fin 3 ↦ (p.2 : ℕ)) h
        dsimp at hq hr
        ext; omega
      · rintro ⟨q, r⟩ hqr
        have hr : w r ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hqr).2).2
        refine ⟨⟨3 * (q : ℕ) + (r : ℕ), by omega⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hmod : (3 * (q : ℕ) + (r : ℕ)) % 3 = (r : ℕ) := by omega
          simp only [threeRepetitionVec, hmod]
          exact hr
        · ext <;> dsimp <;> omega
    rw [hcard, Finset.card_product, Finset.card_fin]
  have hd : ∀ x ∈ traceCode C, x ≠ 0 → 2 * s ≤ hammingNorm x := by
    intro x hx hx0
    rcases (hmem_iff x).mp hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · rw [hwt_rep]
      have hw : hammingNorm (![1, 1, 0] : Fin 3 → ZMod 2) = 2 := by decide
      rw [hw]; omega
    · rw [hwt_rep]
      have hw : hammingNorm (![0, 1, 1] : Fin 3 → ZMod 2) = 2 := by decide
      rw [hw]; omega
    · rw [hwt_rep]
      have hw : hammingNorm (![1, 0, 1] : Fin 3 → ZMod 2) = 2 := by decide
      rw [hw]; omega
  have hdot_rep : ∀ w₁ w₂ : Fin 3 → ZMod 2,
      threeRepetitionVec s w₁ ⬝ᵥ threeRepetitionVec s w₂ = (s : ZMod 2) * (w₁ ⬝ᵥ w₂) := by
    intro w₁ w₂
    let e : Fin s × Fin 3 ≃ Fin (3 * s) :=
      { toFun p := ⟨3 * (p.1 : ℕ) + (p.2 : ℕ), by omega⟩
        invFun i := (⟨(i : ℕ) / 3, by omega⟩, ⟨(i : ℕ) % 3, Nat.mod_lt _ (by decide)⟩)
        left_inv p := by
          ext <;> dsimp <;> omega
        right_inv i := by
          ext; dsimp; omega }
    rw [dotProduct, dotProduct, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ q : Fin s,
        (∑ r : Fin 3, threeRepetitionVec s w₁ (e (q, r)) * threeRepetitionVec s w₂ (e (q, r))) =
          ∑ r : Fin 3, w₁ r * w₂ r := by
      intro q
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmod : (3 * (q : ℕ) + (r : ℕ)) % 3 = (r : ℕ) := by omega
      simp [e, threeRepetitionVec, hmod]
    simp [hinner]
  have hs_zmod : (s : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hs
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  have hLCD : (traceCode C).IsLCD := by
    rw [Submodule.isLCD_iff_inf_eq_bot, eq_bot_iff]
    rintro x ⟨hxC, hxD⟩
    change x ∈ Submodule.euclideanDual (traceCode C) at hxD
    rw [Submodule.mem_euclideanDual] at hxD
    have h0 := hxD u₀ ((hmem_iff u₀).mpr (Or.inr (Or.inl rfl)))
    have h1 := hxD u₁ ((hmem_iff u₁).mpr (Or.inr (Or.inr (Or.inl rfl))))
    rcases (hmem_iff x).mp hxC with rfl | rfl | rfl | rfl
    · exact Submodule.zero_mem _
    · rw [hdot_rep, hs_zmod, one_mul] at h1
      have hval : ((![0, 1, 1] : Fin 3 → ZMod 2) ⬝ᵥ (![1, 1, 0] : Fin 3 → ZMod 2)) = 1 := by
        decide
      rw [hval] at h1
      exact absurd h1 (by decide)
    · rw [hdot_rep, hs_zmod, one_mul] at h0
      have hval : ((![1, 1, 0] : Fin 3 → ZMod 2) ⬝ᵥ (![0, 1, 1] : Fin 3 → ZMod 2)) = 1 := by
        decide
      rw [hval] at h0
      exact absurd h0 (by decide)
    · rw [hdot_rep, hs_zmod, one_mul] at h1
      have hval : ((![0, 1, 1] : Fin 3 → ZMod 2) ⬝ᵥ (![1, 0, 1] : Fin 3 → ZMod 2)) = 1 := by
        decide
      rw [hval] at h1
      exact absurd h1 (by decide)
  let H := threeRepetitionParityCheck s hs_pos
  have hH_li : LinearIndependent (ZMod 2) H.row := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hα_pos : ∀ r : Fin (3 * s - 2), (r : ℕ) ≠ 0 → α r = 0 := by
      intro r hr0
      have hc := congrFun hα ⟨(r : ℕ) + 2, by omega⟩
      rw [Finset.sum_apply, Pi.zero_apply] at hc
      rw [Finset.sum_eq_single r] at hc
      · simp only [H, threeRepetitionParityCheck, Matrix.row_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, hr0, ↓reduceIte, true_or, mul_one] at hc
        exact hc
      · intro r' _ hr'
        have hne : (r : ℕ) + 2 ≠ (r' : ℕ) + 2 := fun h ↦ hr' (Fin.ext (by omega))
        have hmod_lt : ((r' : ℕ) + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
        have hne3 : (r : ℕ) + 2 ≠ ((r' : ℕ) + 2) % 3 := by omega
        by_cases hr'0 : (r' : ℕ) = 0
        · have hlt3 : ¬ (r : ℕ) + 2 < 3 := by omega
          simp only [H, threeRepetitionParityCheck, Matrix.row_apply, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul, hr'0, ↓reduceIte, hlt3, mul_zero]
        · simp only [H, threeRepetitionParityCheck, Matrix.row_apply, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul, hr'0, ↓reduceIte, hne, hne3, or_self, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ r) hmem
    intro r
    by_cases hr0 : (r : ℕ) = 0
    · have hc0 := congrFun hα ⟨0, by omega⟩
      rw [Finset.sum_apply, Pi.zero_apply] at hc0
      rw [Finset.sum_eq_single r] at hc0
      · have h03 : (0 : ℕ) < 3 := by decide
        simp only [H, threeRepetitionParityCheck, Matrix.row_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, hr0, ↓reduceIte, h03, mul_one] at hc0
        exact hc0
      · intro r' _ hr'
        have hr'0 : (r' : ℕ) ≠ 0 := fun h ↦ hr' (Fin.ext (by omega))
        rw [hα_pos r' hr'0, zero_smul, Pi.zero_apply]
      · intro hmem
        exact absurd (Finset.mem_univ r) hmem
    · exact hα_pos r hr0
  have hH_pcm : (traceCode C).IsParityCheckMatrix H := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]
    intro x
    let mod3Fin (m : ℕ) : Fin (3 * s) :=
      ⟨m % 3, by have := Nat.mod_lt m (by decide : 0 < 3); omega⟩
    have hrow_eval : ∀ (y : Fin (3 * s) → ZMod 2) (r : Fin (3 * s - 2)),
        (H *ᵥ y) r = if (r : ℕ) = 0 then y ⟨0, by omega⟩ + y ⟨1, by omega⟩ + y ⟨2, by omega⟩
          else y ⟨(r : ℕ) + 2, by omega⟩ + y (mod3Fin ((r : ℕ) + 2)) := by
      intro y r
      rw [Matrix.mulVec, dotProduct]
      by_cases hr0 : (r : ℕ) = 0
      · let c₀ : Fin (3 * s) := ⟨0, by omega⟩
        let c₁ : Fin (3 * s) := ⟨1, by omega⟩
        let c₂ : Fin (3 * s) := ⟨2, by omega⟩
        let S : Finset (Fin (3 * s)) := {c₀, c₁, c₂}
        have hsub : (∑ c ∈ S, H r c * y c) = ∑ c : Fin (3 * s), H r c * y c := by
          refine Finset.sum_subset (Finset.subset_univ S) fun c _ hcS ↦ ?_
          have hc0 : c ≠ c₀ := fun h ↦ hcS (by simp [S, h])
          have hc1 : c ≠ c₁ := fun h ↦ hcS (by simp [S, h])
          have hc2 : c ≠ c₂ := fun h ↦ hcS (by simp [S, h])
          have h0 : (c : ℕ) ≠ 0 := fun h ↦ hc0 (Fin.ext h)
          have h1 : (c : ℕ) ≠ 1 := fun h ↦ hc1 (Fin.ext h)
          have h2 : (c : ℕ) ≠ 2 := fun h ↦ hc2 (Fin.ext h)
          have hc3 : ¬ (c : ℕ) < 3 := by omega
          simp [H, threeRepetitionParityCheck, hr0, hc3]
        have hc01 : c₀ ∉ ({c₁, c₂} : Finset (Fin (3 * s))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;> have hv := congrArg Fin.val h <;> dsimp [c₀, c₁, c₂] at hv <;> omega
        have hc12 : c₁ ≠ c₂ := by
          intro h; have hv := congrArg Fin.val h; dsimp [c₁, c₂] at hv; omega
        rw [← hsub]
        have h13 : (1 : ℕ) < 3 := by decide
        have h23 : (2 : ℕ) < 3 := by decide
        simp only [S, Finset.sum_insert hc01, Finset.sum_pair hc12, H, threeRepetitionParityCheck,
          Matrix.of_apply, hr0, ↓reduceIte, c₀, c₁, c₂, Nat.ofNat_pos, h13, h23, one_mul, add_assoc]
      · let c₁ : Fin (3 * s) := ⟨(r : ℕ) + 2, by omega⟩
        let c₂ : Fin (3 * s) := mod3Fin ((r : ℕ) + 2)
        have hc12 : c₁ ≠ c₂ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [c₁, c₂, mod3Fin] at hv
          have hlt := Nat.mod_lt ((r : ℕ) + 2) (by decide : 0 < 3)
          omega
        let S : Finset (Fin (3 * s)) := {c₁, c₂}
        have hsub : (∑ c ∈ S, H r c * y c) = ∑ c : Fin (3 * s), H r c * y c := by
          refine Finset.sum_subset (Finset.subset_univ S) fun c _ hcS ↦ ?_
          have hne1 : (c : ℕ) ≠ (r : ℕ) + 2 := fun h ↦
            hcS (by simp [S, c₁, (Fin.ext h : c = c₁)])
          have hne2 : (c : ℕ) ≠ ((r : ℕ) + 2) % 3 := fun h ↦
            hcS (by simp [S, c₂, mod3Fin, (Fin.ext h : c = c₂)])
          simp [H, threeRepetitionParityCheck, hr0, hne1, hne2]
        rw [← hsub]
        simp only [S, Finset.sum_pair hc12, H, threeRepetitionParityCheck, Matrix.of_apply, hr0,
          ↓reduceIte, c₁, c₂, mod3Fin, true_or, or_true, one_mul]
    constructor
    · intro hx
      ext r
      rw [hrow_eval x r, Pi.zero_apply]
      rcases (hmem_iff x).mp hx with rfl | rfl | rfl | rfl
      · split_ifs <;> simp
      · split_ifs
        · simp only [u₀, threeRepetitionVec]
          rfl
        · simp only [u₀, threeRepetitionVec, mod3Fin, Nat.mod_mod]
          exact CharTwo.add_self_eq_zero _
      · split_ifs
        · simp only [u₁, threeRepetitionVec]
          rfl
        · simp only [u₁, threeRepetitionVec, mod3Fin, Nat.mod_mod]
          exact CharTwo.add_self_eq_zero _
      · split_ifs
        · simp only [u₂, threeRepetitionVec]
          rfl
        · simp only [u₂, threeRepetitionVec, mod3Fin, Nat.mod_mod]
          exact CharTwo.add_self_eq_zero _
    · intro hx
      have hrow_eq : ∀ (r : Fin (3 * s - 2)),
          (if (r : ℕ) = 0 then x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + x ⟨2, by omega⟩
            else x ⟨(r : ℕ) + 2, by omega⟩ + x (mod3Fin ((r : ℕ) + 2))) = 0 := by
        intro r
        have hxr := congrFun hx r
        rw [hrow_eval x r, Pi.zero_apply] at hxr
        exact hxr
      have hx012 : x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + x ⟨2, by omega⟩ = 0 := by
        simpa using hrow_eq ⟨0, by omega⟩
      have hx_rep : ∀ i : Fin (3 * s), x i = x (mod3Fin (i : ℕ)) := by
        intro i
        by_cases hi3 : (i : ℕ) < 3
        · congr 1
          ext; dsimp [mod3Fin]; exact (Nat.mod_eq_of_lt hi3).symm
        · have hr := hrow_eq ⟨(i : ℕ) - 2, by omega⟩
          have hr0 : (i : ℕ) - 2 ≠ 0 := by omega
          simp only [hr0, ↓reduceIte] at hr
          have hc1 : (⟨(i : ℕ) - 2 + 2, by omega⟩ : Fin (3 * s)) = i := Fin.ext (by dsimp; omega)
          have hc2 : mod3Fin ((i : ℕ) - 2 + 2) = mod3Fin (i : ℕ) :=
            Fin.ext (by dsimp [mod3Fin]; omega)
          rw [hc1, hc2] at hr
          calc x i = x i + x (mod3Fin (i : ℕ)) + x (mod3Fin (i : ℕ)) := by
                  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = x (mod3Fin (i : ℕ)) := by rw [hr, zero_add]
      have hx2 : x ⟨2, by omega⟩ = x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
        calc x ⟨2, by omega⟩ =
              (x ⟨0, by omega⟩ + x ⟨1, by omega⟩ + x ⟨2, by omega⟩) +
                (x ⟨0, by omega⟩ + x ⟨1, by omega⟩) := by
                  rw [add_right_comm (x ⟨0, by omega⟩ + x ⟨1, by omega⟩),
                    CharTwo.add_self_eq_zero, zero_add]
          _ = x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by
              rw [hx012, zero_add]
      have hx_mod_val : ∀ i : Fin (3 * s),
          x (mod3Fin (i : ℕ)) =
            ![x ⟨0, by omega⟩, x ⟨1, by omega⟩, x ⟨2, by omega⟩]
              ⟨(i : ℕ) % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ := by
        intro i
        have hm : (i : ℕ) % 3 = 0 ∨ (i : ℕ) % 3 = 1 ∨ (i : ℕ) % 3 = 2 := by omega
        rcases hm with hm | hm | hm
        · have hidx : mod3Fin (i : ℕ) = ⟨0, by omega⟩ := Fin.ext hm
          simp [hidx, hm]
        · have hidx : mod3Fin (i : ℕ) = ⟨1, by omega⟩ := Fin.ext hm
          simp [hidx, hm]
        · have hidx : mod3Fin (i : ℕ) = ⟨2, by omega⟩ := Fin.ext hm
          simp [hidx, hm]
      have hvals : ∀ z₀ z₁ : ZMod 2,
          (z₀ = 0 ∧ z₁ = 0) ∨ (z₀ = 1 ∧ z₁ = 0) ∨ (z₀ = 0 ∧ z₁ = 1) ∨ (z₀ = 1 ∧ z₁ = 1) := by
        decide
      rw [hmem_iff]
      rcases hvals (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left
        ext i
        rw [hx_rep i, hx_mod_val i, hx2, h0, h1]
        simp only [add_zero, Pi.zero_apply]
        generalize (⟨(i : ℕ) % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3) = q
        fin_cases q <;> decide
      · right; right; right
        ext i
        rw [hx_rep i, hx_mod_val i, hx2, h0, h1]
        simp [u₂, threeRepetitionVec]
      · right; right; left
        ext i
        rw [hx_rep i, hx_mod_val i, hx2, h0, h1]
        simp [u₁, threeRepetitionVec]
      · right; left
        ext i
        rw [hx_rep i, hx_mod_val i, hx2, h0, h1]
        simp only [u₀, threeRepetitionVec]
        generalize (⟨(i : ℕ) % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3) = q
        fin_cases q <;> decide
  obtain ⟨_, hparams, hmax⟩ :=
    hasEAQECParams_and_isMaximalEntanglement_traceCode_of_isLCD hF C hd hLCD hH_pcm hH_li
  rw [hfinrank] at hparams hmax
  exact ⟨hfinrank, hd, hLCD, hparams, hmax⟩

/-- **Table 2, Row 1 (`acc_code.tex`, line 567)**: generator vector `(ω^2, ω, 0)` of length `3`. -/
def table2Row1GenVec {F : Type*} [Field F] (ω : F) : Fin 3 → F :=
  ![ω ^ 2, ω, 0]

/-- The length-`3` ACC code of Table 2, Row 1. -/
noncomputable def table2Row1Code {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) (ω : F) : Submodule (ZMod 2) (Fin 3 → F) :=
  accCodeOfGenVec hF (table2Row1GenVec ω)

/-- **Table 2, Row 1 witness (`acc_code.tex`, line 567)**: `Tr(C)` is a `[3, 2, 2]` binary code
yielding a maximal-entanglement, catalytic `[[3, 2, 2; 1]]_2` EAQEC code. -/
theorem table2Row1_eaqec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    let C := table2Row1Code hF ω
    IsConjucyclicCode hF C ∧
      Module.finrank (ZMod 2) (traceCode C) = 2 ∧
      (∀ x ∈ traceCode C, x ≠ 0 → 2 ≤ hammingNorm x) ∧
      HasEAQECParams (ZMod 2) 3 2 2 1 ∧
      IsMaximalEntanglementEAQEC 3 2 1 ∧
      IsCatalyticEAQEC 2 1 := by
  intro C
  have htrω : Algebra.trace (ZMod 2) F ω = 1 := trace_root_eq_one hF hω
  have htrω2 : Algebra.trace (ZMod 2) F (ω ^ 2) = 1 := by
    rw [← conj_root hF, trace_conj hF, htrω]
  have htr : traceVec (table2Row1GenVec ω) = threeRepetitionVec 1 ![1, 1, 0] := by
    ext i
    fin_cases i <;> simp [table2Row1GenVec, threeRepetitionVec, htrω, htrω2]
  obtain ⟨hdim, hd, _, hparams, hmax⟩ :=
    threeRepetition_traceCode_properties hF (by decide : Odd 1) (table2Row1GenVec ω) htr
  exact ⟨isConjucyclicCode_accCodeOfGenVec hF _, hdim, hd, hparams, hmax,
    (isCatalyticEAQEC_iff 2 1).mpr (by decide)⟩

/-- **Table 2, Row 2 (`acc_code.tex`, line 571)**: generator vector `(ω^2, ω^2, 0)^3` of length `9`.
-/
def table2Row2GenVec {F : Type*} [Field F] (ω : F) : Fin 9 → F :=
  ![ω ^ 2, ω ^ 2, 0, ω ^ 2, ω ^ 2, 0, ω ^ 2, ω ^ 2, 0]

/-- The length-`9` ACC code of Table 2, Row 2. -/
noncomputable def table2Row2Code {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) (ω : F) : Submodule (ZMod 2) (Fin 9 → F) :=
  accCodeOfGenVec hF (table2Row2GenVec ω)

/-- **Table 2, Row 2 witness (`acc_code.tex`, line 571)**: `Tr(C)` is a `[9, 2, 6]` binary code
yielding a maximal-entanglement `[[9, 2, 6; 7]]_2` EAQEC code. -/
theorem table2Row2_eaqec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    let C := table2Row2Code hF ω
    IsConjucyclicCode hF C ∧
      Module.finrank (ZMod 2) (traceCode C) = 2 ∧
      (∀ x ∈ traceCode C, x ≠ 0 → 6 ≤ hammingNorm x) ∧
      HasEAQECParams (ZMod 2) 9 2 6 7 ∧
      IsMaximalEntanglementEAQEC 9 2 7 := by
  intro C
  have htrω : Algebra.trace (ZMod 2) F ω = 1 := trace_root_eq_one hF hω
  have htrω2 : Algebra.trace (ZMod 2) F (ω ^ 2) = 1 := by
    rw [← conj_root hF, trace_conj hF, htrω]
  have htr : traceVec (table2Row2GenVec ω) = threeRepetitionVec 3 ![1, 1, 0] := by
    ext i
    fin_cases i <;> simp [table2Row2GenVec, threeRepetitionVec, htrω2]
  obtain ⟨hdim, hd, _, hparams, hmax⟩ :=
    threeRepetition_traceCode_properties hF (by decide : Odd 3) (table2Row2GenVec ω) htr
  exact ⟨isConjucyclicCode_accCodeOfGenVec hF _, hdim, hd, hparams, hmax⟩

/-- **Table 2, Row 3 (`acc_code.tex`, line 574)**: generator vector `(ω^2, ω, 0)^5` of length `15`.
-/
def table2Row3GenVec {F : Type*} [Field F] (ω : F) : Fin 15 → F :=
  ![ω ^ 2, ω, 0, ω ^ 2, ω, 0, ω ^ 2, ω, 0, ω ^ 2, ω, 0, ω ^ 2, ω, 0]

/-- The length-`15` ACC code of Table 2, Row 3. -/
noncomputable def table2Row3Code {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) (ω : F) : Submodule (ZMod 2) (Fin 15 → F) :=
  accCodeOfGenVec hF (table2Row3GenVec ω)

/-- **Table 2, Row 3 witness (`acc_code.tex`, line 574)**: `Tr(C)` is a `[15, 2, 10]` binary code
yielding a maximal-entanglement `[[15, 2, 10; 13]]_2` EAQEC code. -/
theorem table2Row3_eaqec {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    let C := table2Row3Code hF ω
    IsConjucyclicCode hF C ∧
      Module.finrank (ZMod 2) (traceCode C) = 2 ∧
      (∀ x ∈ traceCode C, x ≠ 0 → 10 ≤ hammingNorm x) ∧
      HasEAQECParams (ZMod 2) 15 2 10 13 ∧
      IsMaximalEntanglementEAQEC 15 2 13 := by
  intro C
  have htrω : Algebra.trace (ZMod 2) F ω = 1 := trace_root_eq_one hF hω
  have htrω2 : Algebra.trace (ZMod 2) F (ω ^ 2) = 1 := by
    rw [← conj_root hF, trace_conj hF, htrω]
  have htr : traceVec (table2Row3GenVec ω) = threeRepetitionVec 5 ![1, 1, 0] := by
    ext i
    fin_cases i <;> simp [table2Row3GenVec, threeRepetitionVec, htrω, htrω2]
  obtain ⟨hdim, hd, _, hparams, hmax⟩ :=
    threeRepetition_traceCode_properties hF (by decide : Odd 5) (table2Row3GenVec ω) htr
  exact ⟨isConjucyclicCode_accCodeOfGenVec hF _, hdim, hd, hparams, hmax⟩

end TableTwoWitnesses

end Papers.arxiv_2309_01983
