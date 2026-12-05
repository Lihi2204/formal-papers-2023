module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08611.TruncatedCohomology

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 5: Recurrence, Euclidean Division, BSGS Frobenius, and Constant-Term Formulas

This module formalizes all algebraic correctness results of Section 5 of Musleh–Schost
(`main.tex:814-1215`):

* **Lemma 1** (`lemma_rec`, `main.tex:882-888`): the recurrence
  `∑_{i=0}^r Δ_i^{[t]} τ^{t+i} = y * τ^t` in the `L[y]`-module `L{τ}τ`.
* Companion matrix `companionMat φ t` (`A_t`, `main.tex:901`), coordinate row vectors `kappa φ t`,
  step recurrence (`main.tex:914-926`), block lower-triangular `r`-step recurrence (for Theorem 2
  part 1), and the arbitrary-endomorphism matrix product (`main.tex:942-975`).
* Section 5.2 divide-and-conquer right Euclidean division expansion (`dcExpand`, `dcBasisCoords`,
  `main.tex:979-1034`).
* Section 5.3 Frobenius matrix `matB φ` (`main.tex:1058-1070`), **Lemma 2** (`lemma_frob_mod`,
  `main.tex:1103-1113`), and the baby-step giant-step factorization (`main.tex:1076-1156`).
* Section 5.4 Garai–Papikian constant-term formula (`drinfeldCharpoly_frob_coeff_zero`,
  `main.tex:1208-1209`):
  `a_0 = (-1)^{n(r+1)+r} N_{L/F}(Δ_r)^{-1} 𝔭^{n/m}`.
* Concrete counterexample (`charPolyFrobenius_line1150_sign_counterexample`) showing that line
  1150 of Algorithm `CharPolyFrobenius` (`det(Ā - Z I)`) has the wrong sign for odd rank `r` and
  odd characteristic, while `det(Z I - Ā)` is monic and exact.
-/

public section

open scoped Polynomial
open TauCeti

namespace Papers.arxiv_2302_08611

noncomputable section

section RecurrenceAndCompanion

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- The element `τ^t ∈ L{τ}τ` for `t ≥ 1`. -/
def tauPowMod (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) : SkewTauMod φ :=
  ⟨tau ^ t, by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [pow_succ', OreExtension.coeff_X_mul_zero, SigmaDerivation.coe_zero, Pi.zero_apply]⟩

theorem tauPowMod_val (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) :
    (tauPowMod φ t ht).val = tau ^ t := by rfl

theorem tauPowMod_eq_tauBasisElem (φ : DrinfeldModule F L γ r) (i : Fin r) :
    tauPowMod φ (i.1 + 1) (Nat.succ_pos _) = tauBasisElem φ i := by
  apply SkewTauMod.ext
  rw [tauPowMod_val, tauBasisElem_val]

variable [FiniteDimensional F L]

/-- **Lemma 1** (`lemma_rec`, `main.tex:882-888`): for every `t ≥ 1`, in the `L[y]`-module
`L{τ}τ`, `∑_{i=0}^r Δ_i^{[t]} τ^{t+i} = y * τ^t`. -/
theorem lemma_rec (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) :
    (∑ i ∈ Finset.range (r + 1),
        Polynomial.C (frobZPow F L (t : ℤ) (φ.coeff i)) •
          tauPowMod φ (t + i) (by omega)) =
      (Polynomial.X : L[X]) • tauPowMod φ t ht := by
  apply SkewTauMod.ext
  rw [SkewTauMod.val_finsetSum, SkewTauMod.val_smul_X, tauPowMod_val, φ.phiX_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SkewTauMod.val_smul_C, tauPowMod_val, ← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc,
    tau_pow_mul_C_frob, mul_assoc, ← pow_add]

/-- Normalized recurrence coefficient `Λ_i = -Δ_i / Δ_r` (`main.tex:897`). -/
def lambdaCoeff (φ : DrinfeldModule F L γ r) (i : ℕ) : L :=
  -(φ.coeff i / φ.coeff r)

omit [FiniteDimensional F L] in
theorem lambdaCoeff_eq (φ : DrinfeldModule F L γ r) (i : ℕ) :
    lambdaCoeff φ i = -(φ.coeff i / φ.coeff r) := by
  rfl

/-- The order-`t` companion matrix `A_t ∈ L[y]^{r × r}` (`main.tex:901-907`). -/
def companionMat (φ : DrinfeldModule F L γ r) (t : ℤ) : Matrix (Fin r) (Fin r) L[X] :=
  Matrix.of fun i j =>
    if i.1 = 0 then
      Polynomial.C (frobZPow F L t (lambdaCoeff φ (r - 1 - j.1))) +
        if j.1 = r - 1 then
          Polynomial.C ((frobZPow F L t (φ.coeff r))⁻¹) * Polynomial.X
        else 0
    else if j.1 + 1 = i.1 then 1 else 0

theorem companionMat_apply (φ : DrinfeldModule F L γ r) (t : ℤ) (i j : Fin r) :
    companionMat φ t i j =
      if i.1 = 0 then
        Polynomial.C (frobZPow F L t (lambdaCoeff φ (r - 1 - j.1))) +
          if j.1 = r - 1 then
            Polynomial.C ((frobZPow F L t (φ.coeff r))⁻¹) * Polynomial.X
          else 0
      else if j.1 + 1 = i.1 then 1 else 0 := by
  rfl

/-- The Frobenius base matrix `B ∈ L[y]^{r × r}` (`main.tex:1058-1070`). -/
def matB (φ : DrinfeldModule F L γ r) : Matrix (Fin r) (Fin r) L[X] :=
  companionMat φ 0

/-- `A_t = B^{[t]}` for every integer `t` (`main.tex:1073`). -/
theorem companionMat_eq_matFrob_matB (φ : DrinfeldModule F L γ r) (t : ℤ) :
    companionMat φ t = matFrob F L t (matB φ) := by
  apply Matrix.ext
  intro i j
  simp only [companionMat, matB, matFrob_apply, Matrix.of_apply]
  split_ifs with h0 hj h1
  · simp [frobZPow_zero]
  · simp [frobZPow_zero]
  · simp
  · simp

/-- Coordinate row vector `κ_t ∈ L[y]^r` of `τ^t` in the canonical basis `(τ, …, τ^r)`
(`main.tex:909-911`). -/
def kappa (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) : Fin r → L[X] :=
  fun j => (canonicalBasisSkew φ).repr (tauPowMod φ t ht) j

omit [FiniteDimensional F L] in
/-- Proof-irrelevance congruence for `kappa`. -/
theorem kappa_congr (φ : DrinfeldModule F L γ r) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a = b) (j : Fin r) : kappa φ a ha j = kappa φ b hb j := by
  subst h; rfl

/-- The `r × r` block matrix `[κ_{t+r-1}; κ_{t+r-2}; …; κ_t]` (`main.tex:920-925`). -/
def kappaBlock (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) : Matrix (Fin r) (Fin r) L[X] :=
  Matrix.of fun i j => kappa φ (t + r - 1 - i.1) (by omega) j

omit [FiniteDimensional F L] in
theorem kappaBlock_apply (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) (i j : Fin r) :
    kappaBlock φ t ht i j = kappa φ (t + r - 1 - i.1) (by omega) j := by
  rfl

omit [FiniteDimensional F L] in
theorem kappaBlock_congr (φ : DrinfeldModule F L γ r) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a = b) : kappaBlock φ a ha = kappaBlock φ b hb := by
  subst h; rfl

/-- The `r × r` anti-diagonal reversal matrix `J_{i,j} = δ_{i + j, r - 1}`. -/
def reversalMatrix (R : Type*) [Zero R] [One R] (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if i.1 + j.1 = r - 1 then 1 else 0

theorem reversalMatrix_mul_self (R : Type*) [Semiring R] (r : ℕ) :
    reversalMatrix R r * reversalMatrix R r = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hlt : r - 1 - i.1 < r := by omega
  let k0 : Fin r := ⟨r - 1 - i.1, hlt⟩
  rw [Finset.sum_eq_single k0]
  · simp only [reversalMatrix, Matrix.of_apply, k0]
    have h1 : i.1 + (r - 1 - i.1) = r - 1 := by omega
    simp only [h1, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij
      have h2 : r - 1 - i.1 + i.1 = r - 1 := by omega
      simp [h2]
    · have h2 : r - 1 - i.1 + j.1 ≠ r - 1 := fun h => hij (Fin.ext (by omega))
      simp [hij, h2]
  · intro k _ hk
    simp only [reversalMatrix, Matrix.of_apply]
    have hne : i.1 + k.1 ≠ r - 1 := fun h => hk (Fin.ext (by dsimp [k0]; omega))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [FiniteDimensional F L] in
theorem kappa_basis (φ : DrinfeldModule F L γ r) (j : Fin r) :
    kappa φ (j.1 + 1) (Nat.succ_pos _) = fun l => if l = j then 1 else 0 := by
  funext l
  dsimp only [kappa]
  rw [tauPowMod_eq_tauBasisElem, ← canonicalBasisSkew_apply, Module.Basis.repr_self]
  by_cases h : l = j
  · subst h; simp
  · simp [h]

omit [FiniteDimensional F L] in
/-- Initial condition: `[κ_r; κ_{r-1}; …; κ_1]` is the reversal matrix `J`. -/
theorem kappaBlock_one (φ : DrinfeldModule F L γ r) :
    kappaBlock φ 1 le_rfl = reversalMatrix L[X] r := by
  apply Matrix.ext
  intro i j
  simp only [kappaBlock, reversalMatrix, Matrix.of_apply]
  let idx : Fin r := ⟨r - 1 - i.1, by omega⟩
  have hkap := kappa_congr φ (a := 1 + r - 1 - i.1) (b := idx.1 + 1) (by omega) (Nat.succ_pos _)
    (by dsimp [idx]; omega) j
  rw [hkap, kappa_basis]
  by_cases h : i.1 + j.1 = r - 1
  · have hj : j = idx := Fin.ext (by dsimp [idx]; omega)
    simp only [h, ↓reduceIte]
    simp [hj]
  · have hj : j ≠ idx := fun he => h (by have := congrArg Fin.val he; dsimp [idx] at this; omega)
    simp only [h, ↓reduceIte]
    simp [hj]

/-- Coordinate recurrence for `κ_{t+r}` (`main.tex:901-926`). -/
theorem kappa_rec (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) (j : Fin r) :
    kappa φ (t + r) (by omega) j =
      (∑ l : Fin r,
          Polynomial.C (frobZPow F L (t : ℤ) (lambdaCoeff φ (r - 1 - l.1))) *
            kappa φ (t + r - 1 - l.1) (by omega) j) +
        Polynomial.C ((frobZPow F L (t : ℤ) (φ.coeff r))⁻¹) * Polynomial.X *
          kappa φ t ht j := by
  have hlem := congrArg (fun v => (canonicalBasisSkew φ).repr v j) (lemma_rec φ t ht)
  rw [map_sum, map_smul, Finsupp.smul_apply, smul_eq_mul] at hlem
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Fin r →₀ L[X]),
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply, Finset.sum_range_succ] at hlem
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hlem
  have hΔr : frobZPow F L (t : ℤ) (φ.coeff r) ≠ 0 := by
    intro h0
    have := (frobZPow F L (t : ℤ)).injective (h0.trans (map_zero _).symm)
    exact φ.leadingCoeff_ne_zero this
  have htop : Polynomial.C (frobZPow F L (t : ℤ) (φ.coeff r)) * kappa φ (t + r) (by omega) j =
      Polynomial.X * kappa φ t ht j -
        ∑ i ∈ Finset.range r,
          Polynomial.C (frobZPow F L (t : ℤ) (φ.coeff i)) * kappa φ (t + i) (by omega) j := by
    dsimp only [kappa]
    exact eq_sub_of_add_eq' hlem
  have hmul_inv := congrArg (fun p => Polynomial.C ((frobZPow F L (t : ℤ) (φ.coeff r))⁻¹) * p) htop
  rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hΔr, Polynomial.C_1, one_mul,
    mul_sub, Finset.mul_sum] at hmul_inv
  rw [hmul_inv]
  have hreindex : (∑ l : Fin r,
      Polynomial.C (frobZPow F L (t : ℤ) (lambdaCoeff φ (r - 1 - l.1))) *
        kappa φ (t + r - 1 - l.1) (by omega) j) =
      -(∑ i ∈ Finset.range r,
        Polynomial.C ((frobZPow F L (t : ℤ) (φ.coeff r))⁻¹) *
          (Polynomial.C (frobZPow F L (t : ℤ) (φ.coeff i)) * kappa φ (t + i) (by omega) j)) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_equiv (Fin.revPerm) (fun _ => by simp) fun l _ => ?_
    have hl : (Fin.revPerm l).1 = r - 1 - l.1 := by
      change (Fin.rev l).1 = r - 1 - l.1
      rw [Fin.val_rev]; omega
    have hkap := kappa_congr φ (a := t + r - 1 - l.1) (b := t + (Fin.revPerm l).1)
      (by omega) (by omega) (by omega) j
    rw [hkap, ← hl, lambdaCoeff, map_neg, map_div₀, div_eq_inv_mul, Polynomial.C_neg,
      Polynomial.C_mul, neg_mul, ← mul_assoc]
  rw [hreindex]
  ring

/-- Matrix recurrence `[κ_{t+r}; …; κ_{t+1}] = A_t [κ_{t+r-1}; …; κ_t]` (`main.tex:914-926`). -/
theorem kappaBlock_succ (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) :
    kappaBlock φ (t + 1) (by omega) = companionMat φ (t : ℤ) * kappaBlock φ t ht := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  by_cases hi : i.1 = 0
  · have hlhs : kappaBlock φ (t + 1) (by omega) i j = kappa φ (t + r) (by omega) j := by
      dsimp only [kappaBlock, Matrix.of_apply]
      exact kappa_congr φ _ _ (by omega) j
    rw [hlhs, kappa_rec φ t ht j]
    have hrhs : (∑ l : Fin r, companionMat φ (t : ℤ) i l * kappaBlock φ t ht l j) =
        (∑ l : Fin r,
          Polynomial.C (frobZPow F L (t : ℤ) (lambdaCoeff φ (r - 1 - l.1))) *
            kappa φ (t + r - 1 - l.1) (by omega) j) +
        (∑ l : Fin r,
          (if l.1 = r - 1 then Polynomial.C ((frobZPow F L (t : ℤ) (φ.coeff r))⁻¹) * Polynomial.X
            else 0) * kappa φ (t + r - 1 - l.1) (by omega) j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [companionMat, kappaBlock, Matrix.of_apply, hi, ↓reduceIte, add_mul]
    rw [hrhs]
    congr 1
    let last : Fin r := ⟨r - 1, Nat.sub_lt φ.rank_pos Nat.one_pos⟩
    rw [Finset.sum_eq_single last]
    · simp only [last, ↓reduceIte]
      rw [kappa_congr φ (a := t + r - 1 - (r - 1)) (b := t) (by omega) ht (by omega) j]
    · intro l _ hl
      have hne : l.1 ≠ r - 1 := fun h => hl (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let prev : Fin r := ⟨i.1 - 1, by omega⟩
    rw [Finset.sum_eq_single prev]
    · simp only [companionMat, kappaBlock, Matrix.of_apply, hi, ↓reduceIte, prev]
      have h1 : i.1 - 1 + 1 = i.1 := by omega
      simp only [h1, ↓reduceIte, one_mul]
      exact kappa_congr φ _ _ (by omega) j
    · intro l _ hl
      simp only [companionMat, Matrix.of_apply, hi, ↓reduceIte]
      have hne : l.1 + 1 ≠ i.1 := fun h => hl (Fin.ext (by dsimp [prev]; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Companion matrix product `A_s * A_{s-1} * ⋯ * A_1` (`A_s` on the left). -/
def companionProd (φ : DrinfeldModule F L γ r) : ℕ → Matrix (Fin r) (Fin r) L[X]
  | 0 => 1
  | s + 1 => companionMat φ ((s + 1 : ℕ) : ℤ) * companionProd φ s

theorem companionProd_zero (φ : DrinfeldModule F L γ r) :
    companionProd φ 0 = 1 := by
  rfl

theorem companionProd_succ (φ : DrinfeldModule F L γ r) (s : ℕ) :
    companionProd φ (s + 1) = companionMat φ ((s + 1 : ℕ) : ℤ) * companionProd φ s := by
  rfl

theorem kappaBlock_eq_companionProd (φ : DrinfeldModule F L γ r) (s : ℕ) :
    kappaBlock φ (s + 1) (Nat.succ_pos _) = companionProd φ s * reversalMatrix L[X] r := by
  induction s with
  | zero =>
    rw [companionProd, Matrix.one_mul]
    exact kappaBlock_one φ
  | succ s ih =>
    rw [companionProd, Matrix.mul_assoc, ← ih]
    exact kappaBlock_succ φ (s + 1) (Nat.succ_pos _)

/-- The Frobenius companion product `A_n ⋯ A_1` equals `J * (endoMatrix φ (frobEnd φ))ᵀ * J`
(`main.tex:1050`). -/
theorem companionProd_finrank_eq_conj_endoMatrix (φ : DrinfeldModule F L γ r) :
    companionProd φ (Module.finrank F L) =
      reversalMatrix L[X] r * (endoMatrix φ (frobEnd φ)).transpose * reversalMatrix L[X] r := by
  have hkb_eq : kappaBlock φ (Module.finrank F L + 1) (Nat.succ_pos _) =
      reversalMatrix L[X] r * (endoMatrix φ (frobEnd φ)).transpose := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    let ir : Fin r := ⟨r - 1 - i.1, by omega⟩
    rw [Finset.sum_eq_single ir]
    · simp only [reversalMatrix, kappaBlock, Matrix.of_apply, ir]
      have hir : i.1 + (r - 1 - i.1) = r - 1 := by omega
      simp only [hir, ↓reduceIte, one_mul, Matrix.transpose_apply, kappa, endoMatrix_apply]
      have htau : tauPowMod φ (Module.finrank F L + 1 + r - 1 - i.1) (by omega) =
          endoSkewMod φ (frobEnd φ) (tauBasisElem φ ⟨r - 1 - i.1, by omega⟩) := by
        apply SkewTauMod.ext
        rw [tauPowMod_val, endoSkewMod_apply_val, tauBasisElem_val, frobEnd_val]
        change (tau : SkewRing F L) ^ (Module.finrank F L + 1 + r - 1 - i.1) =
          (tau : SkewRing F L) ^ (r - 1 - i.1 + 1) * tau ^ Module.finrank F L
        rw [← pow_add]
        congr 1
        omega
      rw [htau]
    · intro k _ hk
      simp only [reversalMatrix, Matrix.of_apply]
      have hne : i.1 + k.1 ≠ r - 1 := fun h => hk (Fin.ext (by dsimp [ir]; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hkb := kappaBlock_eq_companionProd φ (Module.finrank F L)
  have hmul := congrArg (· * reversalMatrix L[X] r) (hkb.symm.trans hkb_eq)
  simpa only [Matrix.mul_assoc, reversalMatrix_mul_self, Matrix.mul_one] using hmul

/-- The characteristic polynomial of `A_n ⋯ A_1` equals `charpolyLPoly φ (frobEnd φ)`
(`main.tex:1044-1053`). -/
theorem charpoly_companionProd_finrank (φ : DrinfeldModule F L γ r) :
    (companionProd φ (Module.finrank F L)).charpoly = charpolyLPoly φ (frobEnd φ) := by
  rw [companionProd_finrank_eq_conj_endoMatrix, charpolyLPoly_eq,
    Matrix.charpoly_mul_comm (reversalMatrix L[X] r * (endoMatrix φ (frobEnd φ)).transpose),
    ← Matrix.mul_assoc, reversalMatrix_mul_self, Matrix.one_mul, Matrix.charpoly_transpose]

/-- Block lower-triangular `r`-step recurrence matrix `L_t` (`r × r`, unit lower-triangular)
for computing `r` consecutive coordinate vectors `[κ_{t+r}; …; κ_{t+2r-1}]` simultaneously via
`L_t Y = U_t X` (achieving `O((d + r) r^{ω-1} k)` field operations in Theorem 2 part 1). -/
def blockRecLower (φ : DrinfeldModule F L γ r) (t : ℕ) : Matrix (Fin r) (Fin r) L[X] :=
  Matrix.of fun i j =>
    if j.1 = i.1 then 1
    else if j.1 < i.1 then
      -Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (r - (i.1 - j.1))))
    else 0

/-- Block upper-triangular `r`-step recurrence matrix `U_t` (`r × r`) paired with
`blockRecLower`. -/
def blockRecUpper (φ : DrinfeldModule F L γ r) (t : ℕ) : Matrix (Fin r) (Fin r) L[X] :=
  Matrix.of fun i j =>
    if i.1 ≤ j.1 then
      Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (j.1 - i.1))) +
        if j.1 = i.1 then
          Polynomial.C ((frobZPow F L ((t + i.1 : ℕ) : ℤ) (φ.coeff r))⁻¹) * Polynomial.X
        else 0
    else 0

/-- `blockRecLower φ t` is unit lower-triangular and hence has determinant `1`. -/
theorem det_blockRecLower (φ : DrinfeldModule F L γ r) (t : ℕ) :
    (blockRecLower φ t).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (blockRecLower φ t) (by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    simp only [blockRecLower, Matrix.of_apply]
    have hne : j.1 ≠ i.1 := by omega
    have hnot : ¬(j.1 < i.1) := by omega
    simp [hne, hnot])]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [blockRecLower]

/-- `r`-step block lower-triangular identity:
`L_t * [κ_{t+r}; …; κ_{t+2r-1}] = U_t * [κ_t; …; κ_{t+r-1}]`. -/
theorem blockRecurrence_eq (φ : DrinfeldModule F L γ r) (t : ℕ) (ht : 1 ≤ t) :
    blockRecLower φ t *
        (Matrix.of fun i j : Fin r => kappa φ (t + r + i.1) (by omega) j) =
      blockRecUpper φ t *
        (Matrix.of fun i j : Fin r => kappa φ (t + i.1) (by omega) j) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hrec := kappa_rec φ (t + i.1) (by omega) j
  have hti : t + i.1 + r = t + r + i.1 := by omega
  have hsplit : (∑ l : Fin r,
      Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (r - 1 - l.1))) *
        kappa φ (t + i.1 + r - 1 - l.1) (by omega) j) =
      (∑ k : Fin r, if k.1 < i.1 then
        Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (r - (i.1 - k.1)))) *
          kappa φ (t + r + k.1) (by omega) j else 0) +
      (∑ k : Fin r, if i.1 ≤ k.1 then
        Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (k.1 - i.1))) *
          kappa φ (t + k.1) (by omega) j else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l : Fin r => r - 1 - l.1 ≥ r - i.1)]
    congr 1
    · refine Finset.sum_bij (fun l hl => ⟨i.1 - (r - (r - 1 - l.1)), by
          have := (Finset.mem_filter.mp hl).2; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl
        have := (Finset.mem_filter.mp hl).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro l₁ hl₁ l₂ hl₂ h
        have h1 := (Finset.mem_filter.mp hl₁).2
        have h2 := (Finset.mem_filter.mp hl₂).2
        have hv : i.1 - (r - (r - 1 - l₁.1)) = i.1 - (r - (r - 1 - l₂.1)) := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        refine ⟨⟨i.1 - 1 - k.1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext; dsimp only; omega
      · intro l hl
        have hl' := (Finset.mem_filter.mp hl).2
        have := l.2; have := i.2
        congr 1
        · congr 3; dsimp only; omega
        · exact kappa_congr φ _ _ (by dsimp only; omega) j
    · refine Finset.sum_bij (fun l hl => ⟨i.1 + (r - 1 - l.1), by
          have := (Finset.mem_filter.mp hl).2; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl
        have := (Finset.mem_filter.mp hl).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro l₁ hl₁ l₂ hl₂ h
        have h1 := (Finset.mem_filter.mp hl₁).2
        have h2 := (Finset.mem_filter.mp hl₂).2
        have hv : i.1 + (r - 1 - l₁.1) = i.1 + (r - 1 - l₂.1) := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        refine ⟨⟨r - 1 - (k.1 - i.1), by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext; dsimp only; omega
      · intro l hl
        have hl' := (Finset.mem_filter.mp hl).2
        have := l.2; have := i.2
        congr 1
        · congr 3; dsimp only; omega
        · exact kappa_congr φ _ _ (by dsimp only; omega) j
  have hlhs_eq : (∑ k : Fin r, blockRecLower φ t i k * kappa φ (t + r + k.1) (by omega) j) =
      kappa φ (t + r + i.1) (by omega) j -
        ∑ k : Fin r, if k.1 < i.1 then
          Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (r - (i.1 - k.1)))) *
            kappa φ (t + r + k.1) (by omega) j else 0 := by
    have h1 : (∑ k : Fin r, blockRecLower φ t i k * kappa φ (t + r + k.1) (by omega) j) =
        (∑ k : Fin r, (if k.1 = i.1 then 1 else 0) * kappa φ (t + r + k.1) (by omega) j) +
        (∑ k : Fin r, (if k.1 < i.1 then
          -Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (r - (i.1 - k.1))))
          else 0) * kappa φ (t + r + k.1) (by omega) j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [blockRecLower, Matrix.of_apply]
      by_cases hki : k.1 = i.1
      · simp [hki]
      · by_cases hlt : k.1 < i.1 <;> simp [hki, hlt]
    rw [h1, Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hlt : k.1 < i.1 <;> simp [hlt]
    · intro k _ hki
      have : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs_eq : (∑ k : Fin r, blockRecUpper φ t i k * kappa φ (t + k.1) (by omega) j) =
      (∑ k : Fin r, if i.1 ≤ k.1 then
        Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (k.1 - i.1))) *
          kappa φ (t + k.1) (by omega) j else 0) +
      Polynomial.C ((frobZPow F L ((t + i.1 : ℕ) : ℤ) (φ.coeff r))⁻¹) * Polynomial.X *
        kappa φ (t + i.1) (by omega) j := by
    have h1 : (∑ k : Fin r, blockRecUpper φ t i k * kappa φ (t + k.1) (by omega) j) =
        (∑ k : Fin r, if i.1 ≤ k.1 then
          Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (k.1 - i.1))) *
            kappa φ (t + k.1) (by omega) j else 0) +
        (∑ k : Fin r, if k.1 = i.1 then
          Polynomial.C ((frobZPow F L ((t + i.1 : ℕ) : ℤ) (φ.coeff r))⁻¹) * Polynomial.X *
            kappa φ (t + k.1) (by omega) j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [blockRecUpper, Matrix.of_apply]
      by_cases hle : i.1 ≤ k.1
      · by_cases hki : k.1 = i.1 <;> simp [hle, hki, add_mul]
      · have hne : k.1 ≠ i.1 := by omega
        simp [hle, hne]
    rw [h1]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (∑ k : Fin r, blockRecLower φ t i k * kappa φ (t + r + k.1) (by omega) j) =
    ∑ k : Fin r, blockRecUpper φ t i k * kappa φ (t + k.1) (by omega) j
  rw [hlhs_eq, hrhs_eq]
  have hrec' : kappa φ (t + r + i.1) (by omega) j =
      (∑ l : Fin r,
        Polynomial.C (frobZPow F L ((t + i.1 : ℕ) : ℤ) (lambdaCoeff φ (r - 1 - l.1))) *
          kappa φ (t + i.1 + r - 1 - l.1) (by omega) j) +
      Polynomial.C ((frobZPow F L ((t + i.1 : ℕ) : ℤ) (φ.coeff r))⁻¹) * Polynomial.X *
        kappa φ (t + i.1) (by omega) j := by
    rw [kappa_congr φ (a := t + r + i.1) (b := t + i.1 + r) (by omega) (by omega) (by omega) j]
    exact hrec
  rw [hrec', hsplit]
  ring

/-- Arbitrary endomorphism matrix expression (`main.tex:942-973`): the `(l, i)` entry of
`endoMatrix φ u` equals `∑_{j=0}^d u_j^{[i+1]} * κ_{i + 1 + j} l`. -/
theorem endoMatrix_eq_sum_kappa (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (l i : Fin r) :
    endoMatrix φ u l i =
      ∑ j ∈ Finset.range (skewNatDegree u.1 + 1),
        Polynomial.C (frobZPow F L ((i.1 + 1 : ℕ) : ℤ) (u.1.coeff j)) *
          kappa φ (i.1 + 1 + j) (by omega) l := by
  rw [endoMatrix_apply]
  have hmod : endoSkewMod φ u (tauBasisElem φ i) =
      ∑ j ∈ Finset.range (skewNatDegree u.1 + 1),
        Polynomial.C (frobZPow F L ((i.1 + 1 : ℕ) : ℤ) (u.1.coeff j)) •
          tauPowMod φ (i.1 + 1 + j) (by omega) := by
    apply SkewTauMod.ext
    rw [endoSkewMod_apply_val, tauBasisElem_val, SkewTauMod.val_finsetSum]
    have hu : u.1 = ∑ j ∈ Finset.range (skewNatDegree u.1 + 1),
        OreExtension.monomial j (u.1.coeff j) := by
      ext k
      rw [OreExtension.finsetSum_coeff]
      by_cases hk : k ≤ skewNatDegree u.1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          rw [OreExtension.coeff_monomial, ite_eq_right_iff]
          intro h; exact absurd h hjk
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [coeff_eq_zero_of_skewNatDegree_lt (by omega)]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : j < skewNatDegree u.1 + 1 := Finset.mem_range.mp hj
        rw [OreExtension.coeff_monomial, ite_eq_right_iff]
        intro h; omega
    conv_lhs => rw [hu]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [SkewTauMod.val_smul_C, tauPowMod_val, ← OreExtension.C_mul_X_pow_eq_monomial,
      ← mul_assoc, tau_pow_mul_C_frob, mul_assoc, ← pow_add]
  rw [hmod, map_sum]
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Fin r →₀ L[X]),
      (∑ j ∈ s, f j) l = ∑ j ∈ s, f j l := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- Banded `r × (d + r)` Frobenius-shifted coefficient matrix of `u` (`main.tex:961-967`). -/
def endoBandedMat (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    Matrix (Fin r) (Fin (skewNatDegree u.1 + r)) L[X] :=
  Matrix.of fun i j =>
    if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + skewNatDegree u.1 then
      Polynomial.C (frobZPow F L ((i.1 + 1 : ℕ) : ℤ) (u.1.coeff (j.1 - i.1)))
    else 0

/-- Matrix product formula for `(endoMatrix φ u)ᵀ` (`main.tex:961-973`). -/
theorem endoMatrix_transpose_eq_banded_mul (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (endoMatrix φ u).transpose =
      endoBandedMat φ u *
        (Matrix.of fun (t : Fin (skewNatDegree u.1 + r)) (l : Fin r) =>
          kappa φ (t.1 + 1) (Nat.succ_pos _) l) := by
  apply Matrix.ext
  intro i l
  rw [Matrix.transpose_apply, endoMatrix_eq_sum_kappa, Matrix.mul_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  simp only [Matrix.of_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (skewNatDegree u.1 + r) => i.1 ≤ j.1 ∧ j.1 ≤ i.1 + skewNatDegree u.1)]
  have hzero : (∑ j ∈ Finset.univ.filter
      (fun j : Fin (skewNatDegree u.1 + r) => ¬(i.1 ≤ j.1 ∧ j.1 ≤ i.1 + skewNatDegree u.1)),
      endoBandedMat φ u i j * kappa φ (j.1 + 1) (Nat.succ_pos _) l) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot := (Finset.mem_filter.mp hj).2
    simp [endoBandedMat, hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j hj => ⟨j.1 - i.1, by
      have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hv : j₁.1 - i.1 = j₂.1 - i.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro t _
    refine ⟨⟨i.1 + t.1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · apply Fin.ext; dsimp only; omega
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    simp only [endoBandedMat, Matrix.of_apply, hj', and_self, ↓reduceIte]
    congr 1
    exact kappa_congr φ _ _ (by omega) l

end RecurrenceAndCompanion

section DivideAndConquerDivision

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- Section 5.2 divide-and-conquer right Euclidean expansion (`main.tex:993-1005`):
for depth `m`, expands `f ∈ L{τ}` in base `φ_x` as `∑_{i < 2^m} f_i φ_x^i`. -/
def dcExpand (φ : DrinfeldModule F L γ r) :
    (m : ℕ) → SkewRing F L → Fin (2 ^ m) → SkewRing F L
  | 0, f, _ => f
  | m + 1, f, idx =>
    let half := 2 ^ m
    let divisor := φ.phiX ^ half
    let q := skewRightDiv f divisor
    let rem := skewRightMod f divisor
    if h : idx.1 < half then
      dcExpand φ m rem ⟨idx.1, h⟩
    else
      dcExpand φ m q ⟨idx.1 - half, by
        have hlt : idx.1 < 2 ^ (m + 1) := idx.2
        have h2 : 2 ^ (m + 1) = half + half := by dsimp [half]; ring
        omega⟩

omit [FiniteDimensional F L] in
theorem dcExpand_zero (φ : DrinfeldModule F L γ r) (f : SkewRing F L) (i : Fin (2 ^ 0)) :
    dcExpand φ 0 f i = f := by
  rfl

omit [FiniteDimensional F L] in
theorem dcExpand_succ (φ : DrinfeldModule F L γ r) (m : ℕ) (f : SkewRing F L)
    (idx : Fin (2 ^ (m + 1))) :
    dcExpand φ (m + 1) f idx =
      if h : idx.1 < 2 ^ m then
        dcExpand φ m (skewRightMod f (φ.phiX ^ (2 ^ m))) ⟨idx.1, h⟩
      else
        dcExpand φ m (skewRightDiv f (φ.phiX ^ (2 ^ m))) ⟨idx.1 - 2 ^ m,
          Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h)
            (by rw [← mul_two, ← pow_succ]; exact idx.2)⟩ := by
  rfl

omit [FiniteDimensional F L] in
/-- Correctness of `dcExpand`: when `skewNatDegree f < 2^m * r`, `f = ∑ f_i φ_x^i` with every
`skewNatDegree f_i < r` (`main.tex:995-1005`). -/
theorem dcExpand_spec (φ : DrinfeldModule F L γ r) (m : ℕ) (f : SkewRing F L)
    (hdeg : skewNatDegree f < 2 ^ m * r) :
    f = ∑ i : Fin (2 ^ m), dcExpand φ m f i * φ.phiX ^ i.1 ∧
    ∀ i : Fin (2 ^ m), skewNatDegree (dcExpand φ m f i) < r := by
  induction m generalizing f with
  | zero =>
    refine ⟨?_, fun i => by simpa [dcExpand] using hdeg⟩
    simp [dcExpand]
  | succ m ih =>
    let half := 2 ^ m
    let divisor := φ.phiX ^ half
    have hdiv_ne : divisor ≠ 0 := pow_ne_zero half φ.phiX_ne_zero
    have hdiv_deg : skewNatDegree divisor = half * r := by
      rw [skew_natDegree_pow φ.phiX_ne_zero, φ.phiX_natDegree]
    let q := skewRightDiv f divisor
    let rem := skewRightMod f divisor
    obtain ⟨hdiv_eq, hrem_spec⟩ := skewRightDivMod_spec f hdiv_ne
    have hrem_deg : skewNatDegree rem < half * r := by
      dsimp only [rem]
      rcases hrem_spec with h0 | hlt
      · rw [h0, skewNatDegree_zero]
        exact Nat.mul_pos (Nat.two_pow_pos m) φ.rank_pos
      · rwa [hdiv_deg] at hlt
    have hq_deg : skewNatDegree q < half * r := by
      by_cases hq0 : q = 0
      · rw [hq0, skewNatDegree_zero]
        exact Nat.mul_pos (Nat.two_pow_pos m) φ.rank_pos
      · have hqdiv : skewNatDegree (q * divisor) = skewNatDegree q + half * r := by
          rw [skew_natDegree_mul hq0 hdiv_ne, hdiv_deg]
        have hqdiv_le : skewNatDegree (q * divisor) < 2 ^ (m + 1) * r := by
          have hsub : q * divisor = f - rem := eq_sub_of_add_eq hdiv_eq.symm
          rw [hsub, sub_eq_add_neg]
          have hle := skewNatDegree_add_le f (-rem)
          rw [skewNatDegree_neg] at hle
          have h2 : 2 ^ (m + 1) * r = half * r + half * r := by dsimp [half]; ring
          exact lt_of_le_of_lt hle (max_lt hdeg (by omega))
        have h2 : 2 ^ (m + 1) * r = half * r + half * r := by dsimp [half]; ring
        omega
    obtain ⟨hrem_sum, hrem_lt⟩ := ih rem hrem_deg
    obtain ⟨hq_sum, hq_lt⟩ := ih q hq_deg
    constructor
    · have h2 : 2 ^ (m + 1) = half + half := by dsimp [half]; ring
      let splitEquiv : Fin (2 ^ (m + 1)) ≃ Fin half ⊕ Fin half :=
        (finCongr h2).trans finSumFinEquiv.symm
      have hsum_eq : (∑ i : Fin (2 ^ (m + 1)), dcExpand φ (m + 1) f i * φ.phiX ^ i.1) =
          ∑ x : Fin half ⊕ Fin half,
            match x with
            | Sum.inl i => dcExpand φ m rem i * φ.phiX ^ i.1
            | Sum.inr i => dcExpand φ m q i * φ.phiX ^ (half + i.1) := by
        refine Fintype.sum_equiv splitEquiv _ _ fun idx => ?_
        dsimp only [splitEquiv, Equiv.trans_apply, finCongr_apply]
        by_cases hlt : idx.1 < half
        · have hsym : (finSumFinEquiv (m := half) (n := half)).symm (finCongr h2 idx) =
              Sum.inl ⟨idx.1, hlt⟩ := by
            apply (finSumFinEquiv (m := half) (n := half)).injective
            apply Fin.ext
            simp
          rw [hsym]
          simp [dcExpand, half, hlt, rem, divisor]
        · have hsub_lt : idx.1 - half < half := by
            have := idx.2; dsimp [half] at *; omega
          have hsym : (finSumFinEquiv (m := half) (n := half)).symm (finCongr h2 idx) =
              Sum.inr ⟨idx.1 - half, hsub_lt⟩ := by
            apply (finSumFinEquiv (m := half) (n := half)).injective
            apply Fin.ext
            simp only [finSumFinEquiv_apply_right, Fin.natAdd_mk, Equiv.apply_symm_apply,
              finCongr_apply, Fin.val_cast]
            omega
          rw [hsym]
          have hadd : half + (idx.1 - half) = idx.1 := by omega
          simp [dcExpand, half, hlt, hadd, q, divisor]
      rw [hsum_eq, Fintype.sum_sum_type, ← hrem_sum, add_comm, hdiv_eq]
      congr 1
      change q * divisor = ∑ i : Fin half, dcExpand φ m q i * φ.phiX ^ (half + i.1)
      conv_lhs => rw [hq_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, add_comm i.1 half]
    · intro idx
      dsimp only [dcExpand]
      split_ifs with hlt
      · exact hrem_lt _
      · exact hq_lt _

/-- Section 5.2 basis coordinate extraction via left-factoring `τ` and `dcExpand`
(`main.tex:1011-1024`). -/
def dcBasisCoords (φ : DrinfeldModule F L γ r) (m : ℕ) (v : SkewTauMod φ) : Fin r → L[X] :=
  fun j =>
    let g := leftFactorTau v.val
    let coeffs := dcExpand φ m g
    ∑ i : Fin (2 ^ m), Polynomial.monomial i.1 (frobZPow F L 1 ((coeffs i).coeff j.1))

theorem dcBasisCoords_apply (φ : DrinfeldModule F L γ r) (m : ℕ) (v : SkewTauMod φ) (j : Fin r) :
    dcBasisCoords φ m v j =
      ∑ i : Fin (2 ^ m),
        Polynomial.monomial i.1
          (frobZPow F L 1 ((dcExpand φ m (leftFactorTau v.val) i).coeff j.1)) := by
  rfl

/-- Correctness of `dcBasisCoords`: for `2^m * r > skewNatDegree (leftFactorTau v.val)`,
`dcBasisCoords φ m v` equals `(canonicalBasisSkew φ).repr v` (`main.tex:1019-1024`). -/
theorem dcBasisCoords_eq_repr (φ : DrinfeldModule F L γ r) (m : ℕ) (v : SkewTauMod φ)
    (hdeg : skewNatDegree (leftFactorTau v.val) < 2 ^ m * r) :
    dcBasisCoords φ m v = fun j => (canonicalBasisSkew φ).repr v j := by
  have hv_eq : v = ∑ j : Fin r, dcBasisCoords φ m v j • canonicalBasisSkew φ j := by
    apply SkewTauMod.ext
    rw [SkewTauMod.val_finsetSum]
    obtain ⟨hg_sum, hg_lt⟩ := dcExpand_spec φ m (leftFactorTau v.val) hdeg
    calc v.val = tau * leftFactorTau v.val := (tau_mul_leftFactorTau v.coeff_zero).symm
      _ = tau * ∑ i : Fin (2 ^ m), dcExpand φ m (leftFactorTau v.val) i * φ.phiX ^ i.1 := by
          rw [← hg_sum]
      _ = ∑ i : Fin (2 ^ m), (tau * dcExpand φ m (leftFactorTau v.val) i) * φ.phiX ^ i.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      _ = ∑ i : Fin (2 ^ m), ∑ j : Fin r,
            OreExtension.C (frobZPow F L 1 ((dcExpand φ m (leftFactorTau v.val) i).coeff j.1)) *
              tau ^ (j.1 + 1) * φ.phiX ^ i.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hgi : dcExpand φ m (leftFactorTau v.val) i =
              ∑ j : Fin r, OreExtension.monomial j.1
                ((dcExpand φ m (leftFactorTau v.val) i).coeff j.1) := by
            ext k
            rw [OreExtension.finsetSum_coeff]
            by_cases hk : k < r
            · rw [Finset.sum_eq_single ⟨k, hk⟩]
              · simp
              · intro j _ hjk
                rw [OreExtension.coeff_monomial, ite_eq_right_iff]
                intro h; exact absurd (Fin.ext h) hjk
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [coeff_eq_zero_of_skewNatDegree_lt (lt_of_lt_of_le (hg_lt i) (by omega))]
              symm
              refine Finset.sum_eq_zero fun j _ => ?_
              rw [OreExtension.coeff_monomial, ite_eq_right_iff]
              intro h; have := j.2; omega
          conv_lhs => rw [hgi]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc]
          have htau1 : (tau : SkewRing F L) *
                OreExtension.C ((dcExpand φ m (leftFactorTau v.val) i).coeff j.1) =
              OreExtension.C (frobZPow F L 1 ((dcExpand φ m (leftFactorTau v.val) i).coeff j.1)) *
                (tau : SkewRing F L) := by
            simpa only [pow_one, Nat.cast_one] using
              tau_pow_mul_C_frob (F := F) (L := L) 1
                ((dcExpand φ m (leftFactorTau v.val) i).coeff j.1)
          rw [htau1]
          change OreExtension.C _ * tau * tau ^ j.1 * φ.phiX ^ i.1 =
            OreExtension.C _ * tau ^ (j.1 + 1) * φ.phiX ^ i.1
          rw [mul_assoc (OreExtension.C _), ← pow_succ']
      _ = ∑ j : Fin r, ∑ i : Fin (2 ^ m),
            OreExtension.C (frobZPow F L 1 ((dcExpand φ m (leftFactorTau v.val) i).coeff j.1)) *
              tau ^ (j.1 + 1) * φ.phiX ^ i.1 := Finset.sum_comm
      _ = ∑ j : Fin r, (dcBasisCoords φ m v j • canonicalBasisSkew φ j).val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [canonicalBasisSkew_apply, dcBasisCoords, Finset.sum_smul, SkewTauMod.val_finsetSum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [SkewTauMod.val_smul_monomial, tauBasisElem_val]
  funext j
  conv_rhs => rw [hv_eq]
  rw [map_sum]
  have hsum_apply : ∀ (s : Finset (Fin r)) (f : Fin r → Fin r →₀ L[X]),
      (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum_apply, Finset.sum_eq_single j]
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro k _ hkj
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hkj.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end DivideAndConquerDivision

section FrobeniusBSGS

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The modulus `μ = (y - γ_x)^k ∈ L[y]` (`main.tex:869`). -/
def crysModulus (γ : F[X] →ₐ[F] L) (k : ℕ) : L[X] :=
  (Polynomial.X - Polynomial.C (γ Polynomial.X)) ^ k

theorem crysModulus_monic (γ : F[X] →ₐ[F] L) (k : ℕ) :
    (crysModulus γ k).Monic :=
  (Polynomial.monic_X_sub_C _).pow k

variable [Fintype F] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- **Lemma 2** (`lemma_frob_mod`, `main.tex:1103-1113`): for `f ∈ L[y]`, `μ = (y - γ_x)^k`, and
any `t : ℤ`, `f^{[t]} mod μ = (f mod μ^{[-t]})^{[t]}`. -/
theorem lemma_frob_mod (γ : F[X] →ₐ[F] L) (k : ℕ) (f : L[X]) (t : ℤ) :
    (polyFrob F L t f) %ₘ (crysModulus γ k) =
      polyFrob F L t (f %ₘ (polyFrob F L (-t) (crysModulus γ k))) := by
  have hμ : (crysModulus γ k).Monic := crysModulus_monic γ k
  have hμneg : (polyFrob F L (-t) (crysModulus γ k)).Monic := polyFrob_monic (-t) hμ
  let g := f %ₘ (polyFrob F L (-t) (crysModulus γ k))
  let a := f /ₘ (polyFrob F L (-t) (crysModulus γ k))
  have hdiv : f = polyFrob F L (-t) (crysModulus γ k) * a + g :=
    (Polynomial.modByMonic_add_div f _).symm.trans (add_comm _ _)
  have hft : polyFrob F L t f = crysModulus γ k * polyFrob F L t a + polyFrob F L t g := by
    have h1 := congrArg (polyFrob F L t) hdiv
    rw [map_add, map_mul, ← polyFrob_add_int, add_neg_cancel, polyFrob_zero_int] at h1
    exact h1
  have hdeg_g : (polyFrob F L t g).degree < (crysModulus γ k).degree := by
    have hg_lt : g.degree < (polyFrob F L (-t) (crysModulus γ k)).degree :=
      Polynomial.degree_modByMonic_lt f hμneg
    have hdeg_eq : ∀ p : L[X], (polyFrob F L t p).degree = p.degree := fun p => by
      by_cases hp : p = 0
      · subst hp; simp
      · have hp' : polyFrob F L t p ≠ 0 :=
          fun h => hp ((polyFrob F L t).injective (h.trans (map_zero _).symm))
        rw [Polynomial.degree_eq_natDegree hp', Polynomial.degree_eq_natDegree hp,
          natDegree_polyFrob]
    have hdeg_neg : (polyFrob F L (-t) (crysModulus γ k)).degree = (crysModulus γ k).degree := by
      have hne : crysModulus γ k ≠ 0 := hμ.ne_zero
      have hne' : polyFrob F L (-t) (crysModulus γ k) ≠ 0 := hμneg.ne_zero
      rw [Polynomial.degree_eq_natDegree hne', Polynomial.degree_eq_natDegree hne,
        natDegree_polyFrob]
    rw [hdeg_eq, ← hdeg_neg]
    exact hg_lt
  have hmul0 : (crysModulus γ k * polyFrob F L t a) %ₘ crysModulus γ k = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hμ).mpr (dvd_mul_right _ _)
  rw [hft, Polynomial.add_modByMonic, hmul0, zero_add,
    (Polynomial.modByMonic_eq_self_iff hμ).mpr hdeg_g]

/-- Descending range product of Frobenius-shifted matrices `B^{[start + len]} ⋯ B^{[start + 1]}`. -/
def matBShiftProd (φ : DrinfeldModule F L γ r) (start : ℕ) :
    ℕ → Matrix (Fin r) (Fin r) L[X]
  | 0 => 1
  | len + 1 => matFrob F L ((start + len + 1 : ℕ) : ℤ) (matB φ) * matBShiftProd φ start len

theorem matBShiftProd_zero (φ : DrinfeldModule F L γ r) (start : ℕ) :
    matBShiftProd φ start 0 = 1 := by
  rfl

theorem matBShiftProd_succ (φ : DrinfeldModule F L γ r) (start len : ℕ) :
    matBShiftProd φ start (len + 1) =
      matFrob F L ((start + len + 1 : ℕ) : ℤ) (matB φ) * matBShiftProd φ start len := by
  rfl

theorem companionProd_eq_matBShiftProd (φ : DrinfeldModule F L γ r) (s : ℕ) :
    companionProd φ s = matBShiftProd φ 0 s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [companionProd, matBShiftProd, zero_add, companionMat_eq_matFrob_matB, ih]

theorem matFrob_matBShiftProd (φ : DrinfeldModule F L γ r) (shift start len : ℕ) :
    matFrob F L (shift : ℤ) (matBShiftProd φ start len) =
      matBShiftProd φ (start + shift) len := by
  induction len with
  | zero =>
    simp [matBShiftProd, matFrob_one]
  | succ len ih =>
    simp only [matBShiftProd, matFrob_mul, ← matFrob_add_int, ih]
    congr 2
    push_cast
    ring

theorem matBShiftProd_add (φ : DrinfeldModule F L γ r) (start a b : ℕ) :
    matBShiftProd φ start (a + b) =
      matBShiftProd φ (start + a) b * matBShiftProd φ start a := by
  induction b with
  | zero => simp [matBShiftProd]
  | succ b ih =>
    rw [← Nat.add_assoc, matBShiftProd, matBShiftProd, ih, Matrix.mul_assoc]
    congr 2
    push_cast
    ring

/-- Baby-step giant-step descending block product (`main.tex:1084`):
`C^{[(n₁ - 1) n*]} ⋯ C^{[n*]} C C₀` where `C = B^{[n*+n₀]} ⋯ B^{[n₀+1]}` and
`C₀ = B^{[n₀]} ⋯ B^{[1]}`. -/
def bsgsGiantProd (φ : DrinfeldModule F L γ r) (nStar n0 : ℕ) :
    ℕ → Matrix (Fin r) (Fin r) L[X]
  | 0 => 1
  | n1 + 1 =>
    matFrob F L ((n1 * nStar : ℕ) : ℤ) (matBShiftProd φ n0 nStar) *
      bsgsGiantProd φ nStar n0 n1

/-- Exact BSGS matrix factorization (`main.tex:1076-1085`):
for `n = nStar * n1 + n0`, `A_n ⋯ A_1 = bsgsGiantProd φ nStar n0 n1 * C₀`. -/
theorem bsgs_factorization (φ : DrinfeldModule F L γ r) (nStar n1 n0 : ℕ) :
    companionProd φ (nStar * n1 + n0) =
      bsgsGiantProd φ nStar n0 n1 * matBShiftProd φ 0 n0 := by
  rw [companionProd_eq_matBShiftProd]
  induction n1 with
  | zero => simp [bsgsGiantProd]
  | succ n1 ih =>
    have hadd : nStar * (n1 + 1) + n0 = (nStar * n1 + n0) + nStar := by ring
    rw [hadd, matBShiftProd_add, zero_add, ih, bsgsGiantProd, Matrix.mul_assoc]
    congr 1
    rw [matFrob_matBShiftProd]
    congr 1
    ring

/-- Truncated BSGS product over `W_k = L[y]/(μ)` computed via Lemma 2 (`main.tex:1148-1149`,
using descending giant-step product order `i = n₁ - 1` down to `0` on the left). -/
def bsgsGiantProdMod (φ : DrinfeldModule F L γ r) (k nStar n0 : ℕ) :
    ℕ → Matrix (Fin r) (Fin r) (TruncRing γ k)
  | 0 => 1
  | n1 + 1 =>
    let C := matBShiftProd φ n0 nStar
    let shift : ℤ := (n1 * nStar : ℕ)
    let CshiftMod : Matrix (Fin r) (Fin r) L[X] :=
      C.map fun f => polyFrob F L shift (f %ₘ polyFrob F L (-shift) (crysModulus γ k))
    CshiftMod.map (Ideal.Quotient.mk (crysIdeal γ ^ k)) * bsgsGiantProdMod φ k nStar n0 n1

theorem bsgsGiantProdMod_zero (φ : DrinfeldModule F L γ r) (k nStar n0 : ℕ) :
    bsgsGiantProdMod φ k nStar n0 0 = 1 := by
  rfl

theorem bsgsGiantProdMod_succ (φ : DrinfeldModule F L γ r) (k nStar n0 n1 : ℕ) :
    bsgsGiantProdMod φ k nStar n0 (n1 + 1) =
      ((matBShiftProd φ n0 nStar).map fun f =>
        polyFrob F L ((n1 * nStar : ℕ) : ℤ)
          (f %ₘ polyFrob F L (-((n1 * nStar : ℕ) : ℤ)) (crysModulus γ k))).map
          (Ideal.Quotient.mk (crysIdeal γ ^ k)) *
        bsgsGiantProdMod φ k nStar n0 n1 := by
  rfl

/-- Full truncated Frobenius matrix `Ā ∈ W_k^{r × r}` produced by the BSGS algorithm. -/
def bsgsFrobMatrixWk (φ : DrinfeldModule F L γ r) (k nStar : ℕ) :
    Matrix (Fin r) (Fin r) (TruncRing γ k) :=
  let n := Module.finrank F L
  let n1 := n / nStar
  let n0 := n % nStar
  let C0 := matBShiftProd φ 0 n0
  bsgsGiantProdMod φ k nStar n0 n1 * C0.map (Ideal.Quotient.mk (crysIdeal γ ^ k))

theorem bsgsFrobMatrixWk_eq (φ : DrinfeldModule F L γ r) (k nStar : ℕ) :
    bsgsFrobMatrixWk φ k nStar =
      bsgsGiantProdMod φ k nStar (Module.finrank F L % nStar) (Module.finrank F L / nStar) *
        (matBShiftProd φ 0 (Module.finrank F L % nStar)).map
          (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
  rfl

/-- Correctness of the truncated BSGS algorithm (`main.tex:1076-1156`): for any `nStar`,
`bsgsFrobMatrixWk φ k nStar` equals `(companionProd φ n) mod I^k` and its characteristic
polynomial equals `charpolyWk φ k (frobEnd φ)`. -/
theorem bsgsFrobMatrixWk_eq_map_companionProd (φ : DrinfeldModule F L γ r) (k nStar : ℕ) :
    bsgsFrobMatrixWk φ k nStar =
      (companionProd φ (Module.finrank F L)).map (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
  let n := Module.finrank F L
  let n1 := n / nStar
  let n0 := n % nStar
  have hdiv : n = nStar * n1 + n0 := (Nat.div_add_mod n nStar).symm
  dsimp only [bsgsFrobMatrixWk]
  change bsgsGiantProdMod φ k nStar n0 n1 *
      (matBShiftProd φ 0 n0).map (Ideal.Quotient.mk (crysIdeal γ ^ k)) =
    (companionProd φ n).map (Ideal.Quotient.mk (crysIdeal γ ^ k))
  rw [hdiv, bsgs_factorization φ nStar n1 n0, Matrix.map_mul]
  congr 1
  have hmod_mk : ∀ p : L[X],
      Ideal.Quotient.mk (crysIdeal γ ^ k) (p %ₘ crysModulus γ k) =
        Ideal.Quotient.mk (crysIdeal γ ^ k) p := fun p => by
    rw [Ideal.Quotient.eq, crysIdeal_pow_eq_span, Ideal.mem_span_singleton]
    refine ⟨-(p /ₘ crysModulus γ k), ?_⟩
    have h := Polynomial.modByMonic_add_div p (crysModulus γ k)
    change p %ₘ crysModulus γ k - p = crysModulus γ k * -(p /ₘ crysModulus γ k)
    rw [mul_neg, eq_neg_iff_add_eq_zero]
    have : p %ₘ crysModulus γ k - p + crysModulus γ k * (p /ₘ crysModulus γ k) =
        (p %ₘ crysModulus γ k + crysModulus γ k * (p /ₘ crysModulus γ k)) - p := by ring
    rw [this, h, sub_self]
  dsimp only [n1]
  generalize (n / nStar) = k1
  induction k1 with
  | zero =>
    simp [bsgsGiantProdMod, bsgsGiantProd, Matrix.map_one]
  | succ m ih =>
    simp only [bsgsGiantProdMod, bsgsGiantProd, Matrix.map_mul, ih]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, matFrob_apply]
    rw [← lemma_frob_mod γ k, hmod_mk]

theorem charpoly_bsgsFrobMatrixWk (φ : DrinfeldModule F L γ r) (k nStar : ℕ) :
    (bsgsFrobMatrixWk φ k nStar).charpoly = charpolyWk φ k (frobEnd φ) := by
  rw [bsgsFrobMatrixWk_eq_map_companionProd φ k nStar, charpolyWk_eq_map_charpolyLPoly,
    ← charpoly_companionProd_finrank]
  rw [Matrix.charpoly, Matrix.charpoly]
  change ((companionProd φ (Module.finrank F L)).map
      (Ideal.Quotient.mk (crysIdeal γ ^ k))).charmatrix.det =
    (Polynomial.mapRingHom (Ideal.Quotient.mk (crysIdeal γ ^ k)))
      (companionProd φ (Module.finrank F L)).charmatrix.det
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [hij]

end FrobeniusBSGS

section GaraiPapikianConstantTerm

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- Determinant of the companion matrix `A_t`:
`det(A_t) = (-1)^{r + 1} (Δ_r^{[t]})⁻¹ (y - γ_x^{[t]})`. -/
theorem det_companionMat (φ : DrinfeldModule F L γ r) (t : ℤ) :
    (companionMat φ t).det =
      (-1 : L[X]) ^ (r + 1) *
        Polynomial.C ((frobZPow F L t (φ.coeff r))⁻¹) *
        (Polynomial.X - Polynomial.C (frobZPow F L t (γ Polynomial.X))) := by
  have hr : r ≠ 0 := Nat.ne_of_gt φ.rank_pos
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [Nat.succ_eq_add_one] at hr'
  subst hr'
  let last : Fin (r' + 1) := Fin.last r'
  let first : Fin (r' + 1) := 0
  rw [Matrix.det_succ_column (companionMat φ t) last]
  rw [Finset.sum_eq_single first]
  · have hsign : (-1 : L[X]) ^ ((first : ℕ) + (last : ℕ)) = (-1 : L[X]) ^ (r' + 1 + 1) := by
      dsimp only [first, last]
      simp only [Fin.val_zero, Fin.val_last, zero_add]
      rw [show r' + 1 + 1 = r' + 2 from rfl, pow_add]
      norm_num
    have hentry : companionMat φ t first last =
        Polynomial.C ((frobZPow F L t (φ.coeff (r' + 1)))⁻¹) *
          (Polynomial.X - Polynomial.C (frobZPow F L t (γ Polynomial.X))) := by
      simp only [companionMat, Matrix.of_apply, first, last, Fin.val_zero, Fin.val_last,
        Nat.add_sub_cancel, ↓reduceIte]
      have h0 : r' - r' = 0 := Nat.sub_self _
      rw [h0, lambdaCoeff, φ.coeff_zero, map_neg, map_div₀, div_eq_inv_mul,
        Polynomial.C_neg, Polynomial.C_mul]
      ring
    have hsub : (companionMat φ t).submatrix first.succAbove last.succAbove = 1 := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.submatrix_apply, companionMat, Matrix.of_apply, Matrix.one_apply]
      have hi : (first.succAbove i).1 = i.1 + 1 := by
        simp [first, Fin.succAbove]
      have hj : (last.succAbove j).1 = j.1 := by
        simp [last, Fin.succAbove_last]
      rw [hi, hj]
      have hi0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hi0, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        simp [hij, hne]
    rw [hsign, hentry, hsub, Matrix.det_one, mul_one, mul_assoc]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    have hnot : last.1 + 1 ≠ i.1 := by have := i.2; dsimp [last]; omega
    simp only [companionMat, Matrix.of_apply, hi0, hnot, ↓reduceIte, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem frob_shift_prod {M : Type*} [CommMonoid M] (g : L → M) (c : L) :
    (∏ t ∈ Finset.range (Module.finrank F L), g (frobZPow F L ((t + 1 : ℕ) : ℤ) c)) =
      ∏ t ∈ Finset.range (Module.finrank F L), g (frobZPow F L (t : ℤ) c) := by
  have hn_pos : 0 < Module.finrank F L := Module.finrank_pos
  have hn' : Module.finrank F L = (Module.finrank F L - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
  conv_lhs => rw [hn', Finset.prod_range_succ]
  conv_rhs => rw [hn', Finset.prod_range_succ']
  have hlast : frobZPow F L (((Module.finrank F L - 1) + 1 : ℕ) : ℤ) c =
      frobZPow F L ((0 : ℕ) : ℤ) c := by
    rw [← hn', frobZPow_finrank_apply, Nat.cast_zero, frobZPow_zero]; rfl
  rw [hlast, mul_comm]

/-- Determinant of the Frobenius companion product `A_n ⋯ A_1`:
`det(A_n ⋯ A_1) = (-1)^{n(r+1)} N_{L/F}(Δ_r)^{-1} (𝔭(y))^{n/m}`. -/
theorem det_companionProd_finrank (φ : DrinfeldModule F L γ r) :
    (companionProd φ (Module.finrank F L)).det =
      embedAtoLPoly F L
        (Polynomial.C ((-1 : F) ^ (Module.finrank F L * (r + 1)) *
            (Algebra.norm F (φ.coeff r))⁻¹) *
          (frakp F L γ) ^ (Module.finrank F L / (frakp F L γ).natDegree)) := by
  classical
  have _ : Finite L := Module.finite_of_finite F
  let n := Module.finrank F L
  let m := (frakp F L γ).natDegree
  have hdet_prod : ∀ s : ℕ,
      (companionProd φ s).det =
        (-1 : L[X]) ^ (s * (r + 1)) *
          Polynomial.C (∏ t ∈ Finset.range s, (frobZPow F L ((t + 1 : ℕ) : ℤ) (φ.coeff r))⁻¹) *
          ∏ t ∈ Finset.range s,
            (Polynomial.X - Polynomial.C (frobZPow F L ((t + 1 : ℕ) : ℤ) (γ Polynomial.X))) := by
    intro s
    induction s with
    | zero => simp [companionProd]
    | succ s ih =>
      rw [companionProd, Matrix.det_mul, det_companionMat, ih,
        Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.C_mul]
      have hpow : (-1 : L[X]) ^ ((s + 1) * (r + 1)) =
          (-1 : L[X]) ^ (r + 1) * (-1 : L[X]) ^ (s * (r + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      ring
  -- Norm product: `∏_{t=0}^{n-1} Δ_r^{q^t} = algebraMap F L (Algebra.norm F Δ_r)`.
  have hnorm : (∏ t ∈ Finset.range n, (frobZPow F L ((t + 1 : ℕ) : ℤ) (φ.coeff r))⁻¹) =
      algebraMap F L (Algebra.norm F (φ.coeff r))⁻¹ := by
    rw [Finset.prod_inv_distrib, map_inv₀]
    congr 1
    have hsh := frob_shift_prod (F := F) (L := L) (fun x : L => x) (φ.coeff r)
    rw [show n = Module.finrank F L from rfl, hsh]
    have hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
    have hfn := FiniteField.algebraMap_norm_eq_prod_pow (K := F) (L := L) (x := φ.coeff r)
    rw [hfn]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [frobZPow_natCast_apply, hcard]
  -- Linear factor product: `∏_{t=0}^{n-1} (X - C (γ_x^{q^t})) = (embedAtoLPoly (frakp))^(n/m)`.
  have hlin : (∏ t ∈ Finset.range n,
        (Polynomial.X - Polynomial.C (frobZPow F L ((t + 1 : ℕ) : ℤ) (γ Polynomial.X)))) =
      (embedAtoLPoly F L (frakp F L γ)) ^ (n / m) := by
    rw [frob_shift_prod (F := F) (L := L) (fun x => Polynomial.X - Polynomial.C x)]
    have hm_pos : 0 < m := frakp_natDegree_pos γ
    have hm_dvd : m ∣ n := frakp_natDegree_dvd_finrank γ
    -- First show `γ_x^{q^m} = γ_x` and `γ_x, γ_x^q, …, γ_x^{q^{m-1}}` are pairwise distinct.
    let Ksub := IntermediateField.adjoin F ({γ Polynomial.X} : Set L)
    have hfrakp_min : minpoly F (γ Polynomial.X) = frakp F L γ :=
      (minpoly.eq_of_irreducible_of_monic (frakp_irreducible γ)
        (by rw [← gamma_eq_aeval γ]; exact frakp_aeval_zero γ) (frakp_monic γ)).symm
    have hfin_Ksub : Module.finrank F Ksub = m := by
      dsimp only [m, Ksub]
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (γ Polynomial.X)),
        hfrakp_min]
    have _ : Finite Ksub := Module.finite_of_finite F
    let _ : Fintype Ksub := Fintype.ofFinite Ksub
    have hcard_Ksub : Fintype.card Ksub = Fintype.card F ^ m := by
      rw [← hfin_Ksub]
      exact Module.card_eq_pow_finrank (K := F) (V := Ksub)
    have hfix_m : frobZPow F L (m : ℤ) (γ Polynomial.X) = γ Polynomial.X := by
      have hmem : γ Polynomial.X ∈ Ksub := IntermediateField.mem_adjoin_simple_self F _
      let xK : Ksub := ⟨γ Polynomial.X, hmem⟩
      have hpow : xK ^ (Fintype.card F ^ m) = xK := by
        rw [← hcard_Ksub]
        exact FiniteField.pow_card xK
      rw [frobZPow_natCast_apply]
      exact congrArg Subtype.val hpow
    have hper : ∀ t : ℕ, frobZPow F L ((t + m : ℕ) : ℤ) (γ Polynomial.X) =
        frobZPow F L (t : ℤ) (γ Polynomial.X) := fun t => by
      rw [Nat.cast_add, frobZPow_add_apply, hfix_m]
    have hper_mul : ∀ q t : ℕ, frobZPow F L ((q * m + t : ℕ) : ℤ) (γ Polynomial.X) =
        frobZPow F L (t : ℤ) (γ Polynomial.X) := by
      intro q t
      induction q with
      | zero => simp
      | succ q ih =>
        have : (q + 1) * m + t = (q * m + t) + m := by ring
        rw [this, hper, ih]
    have hdistinct : ∀ i j : ℕ, i < m → j < m →
        frobZPow F L (i : ℤ) (γ Polynomial.X) = frobZPow F L (j : ℤ) (γ Polynomial.X) → i = j := by
      intro i j hi hj heq
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
      have hfix_d : frobZPow F L ((j - i : ℕ) : ℤ) (γ Polynomial.X) = γ Polynomial.X := by
        apply (frobZPow F L (i : ℤ)).injective
        rw [← frobZPow_add_apply, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact heq.symm
      -- Every element of `Ksub` is fixed by `frobZPow (j - i)`, so `|Ksub| ≤ q^{j - i} < q^m`.
      let d := j - i
      have hd_pos : 0 < d := by omega
      have hd_lt : d < m := by omega
      have hall : ∀ y ∈ Ksub, y ^ (Fintype.card F ^ d) = y := by
        let pb := IntermediateField.adjoin.powerBasis
          (Algebra.IsIntegral.isIntegral (R := F) (γ Polynomial.X))
        intro y hy
        have hfix_y : frobZPow F L (d : ℤ) y = y := by
          have hsum := congrArg (IntermediateField.val _) (pb.basis.sum_repr ⟨y, hy⟩)
          rw [map_sum] at hsum
          have hy_eq : y = ∑ k : Fin pb.dim,
              algebraMap F L (pb.basis.repr ⟨y, hy⟩ k) * (γ Polynomial.X) ^ (k : ℕ) := by
            refine hsum.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
            rw [map_smul, PowerBasis.basis_eq_pow, map_pow, Algebra.smul_def,
              IntermediateField.adjoin.powerBasis_gen]
            rfl
          rw [hy_eq, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, map_pow, (frobZPow F L (d : ℤ)).commutes, hfix_d]
        simpa only [frobZPow_natCast_apply] using hfix_y
      let p : L[X] := Polynomial.X ^ (Fintype.card F ^ d) - Polynomial.X
      have hp_ne : p ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : L[X] => f.coeff (Fintype.card F ^ d)) h0
        have hgt : 1 < Fintype.card F ^ d :=
          one_lt_pow₀ Fintype.one_lt_card (Nat.ne_of_gt hd_pos)
        have hne1 : 1 ≠ Fintype.card F ^ d := Nat.ne_of_lt hgt
        simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, hne1] at hc
      have hdeg_p : p.natDegree ≤ Fintype.card F ^ d := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one, sup_le_iff,
          Std.le_refl, true_and]
        exact Nat.one_le_pow _ _ Fintype.card_pos
      have hsub_roots : Finset.univ.image (fun x : Ksub => (x : L)) ⊆ p.roots.toFinset := by
        intro y hy
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
        simp [p, hall x.1 x.2]
      have hcard_le : Fintype.card Ksub ≤ Fintype.card F ^ d := by
        calc Fintype.card Ksub
            = (Finset.univ.image (fun x : Ksub => (x : L))).card := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
          _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub_roots
          _ ≤ p.roots.card := Multiset.toFinset_card_le _
          _ ≤ p.natDegree := Polynomial.card_roots' p
          _ ≤ Fintype.card F ^ d := hdeg_p
      rw [hcard_Ksub] at hcard_le
      have hstrict : Fintype.card F ^ d < Fintype.card F ^ m :=
        Nat.pow_lt_pow_right Fintype.one_lt_card hd_lt
      omega
    -- Show `∏_{t=0}^{m-1} (X - C (γ_x^{q^t})) = embedAtoLPoly (frakp)`.
    have hprod_m : (∏ t ∈ Finset.range m,
          (Polynomial.X - Polynomial.C (frobZPow F L (t : ℤ) (γ Polynomial.X)))) =
        embedAtoLPoly F L (frakp F L γ) := by
      let P := ∏ t ∈ Finset.range m,
        (Polynomial.X - Polynomial.C (frobZPow F L (t : ℤ) (γ Polynomial.X)))
      let Q := embedAtoLPoly F L (frakp F L γ)
      have hP_mon : P.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hQ_mon : Q.Monic := by
        dsimp only [Q]
        rw [embedAtoLPoly_apply]; exact (frakp_monic γ).map _
      have hP_deg : P.natDegree = m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
        simp
      have hQ_deg : Q.natDegree = m := by
        dsimp only [Q]
        rw [embedAtoLPoly_apply,
          Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]
      have hdvd : P ∣ Q := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro i hi j hj hij
          have hne : frobZPow F L (i : ℤ) (γ Polynomial.X) ≠
              frobZPow F L (j : ℤ) (γ Polynomial.X) := fun h =>
            hij (hdistinct i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h)
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
        · intro i _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          have h1 : Q.eval (frobZPow F L (i : ℤ) (γ Polynomial.X)) =
              frobZPow F L (i : ℤ) (γ (frakp F L γ)) := by
            dsimp only [Q]
            rw [embedAtoLPoly_apply, Polynomial.eval_map]
            have hγ := congrArg (fun f : F[X] →ₐ[F] L => f (frakp F L γ)) (gamma_eq_aeval γ)
            rw [hγ, Polynomial.aeval_def]
            change Polynomial.eval₂ (algebraMap F L)
                ((frobZPow F L (i : ℤ)).toRingHom (γ Polynomial.X)) (frakp F L γ) =
              (frobZPow F L (i : ℤ)).toRingHom
                (Polynomial.eval₂ (algebraMap F L) (γ Polynomial.X) (frakp F L γ))
            rw [Polynomial.hom_eval₂]
            congr 1
            ext c; exact ((frobZPow F L (i : ℤ)).commutes c).symm
          rw [h1, frakp_aeval_zero, map_zero]
      obtain ⟨c, hc⟩ := hdvd
      have hc_ne : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact hQ_mon.ne_zero hc
      have hc_deg : c.natDegree = 0 := by
        have h := congrArg Polynomial.natDegree hc
        rw [hQ_deg, hP_mon.natDegree_mul' hc_ne, hP_deg] at h
        omega
      have hc_eq : c = Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc_deg
      have hc0 : c.coeff 0 = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hc
        rw [hQ_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff, one_mul,
          hc_eq, Polynomial.leadingCoeff_C] at hlc
        exact hlc.symm
      exact (hc.trans (by rw [hc_eq, hc0, Polynomial.C_1, mul_one])).symm
    -- Split `Finset.range n` into `n / m` blocks of length `m`.
    have hsplit : ∀ k : ℕ,
        (∏ t ∈ Finset.range (k * m),
          (Polynomial.X - Polynomial.C (frobZPow F L (t : ℤ) (γ Polynomial.X)))) =
        (∏ t ∈ Finset.range m,
          (Polynomial.X - Polynomial.C (frobZPow F L (t : ℤ) (γ Polynomial.X)))) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [hper_mul k t]
    have hn_eq : Module.finrank F L = (n / m) * m := (Nat.div_mul_cancel hm_dvd).symm
    conv_lhs => rw [hn_eq]
    rw [hsplit (n / m), hprod_m]
  rw [hdet_prod n, hnorm, hlin, map_mul, map_pow, embedAtoLPoly_C, map_mul, map_pow, map_neg,
    map_one, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]

/-- **Garai–Papikian constant-term formula** (`main.tex:1208-1209`, generalized to all `m ∣ n` and
correcting the `γ_{Δ_r}` typo to `Δ_r`):
`a_0 = (-1)^{n(r+1)+r} N_{L/F}(Δ_r)^{-1} 𝔭^{n/m}`. -/
theorem drinfeldCharpoly_frob_coeff_zero (φ : DrinfeldModule F L γ r) :
    (drinfeldCharpoly φ (frobEnd φ)).coeff 0 =
      Polynomial.C ((-1 : F) ^ (Module.finrank F L * (r + 1) + r) *
          (Algebra.norm F (φ.coeff r))⁻¹) *
        (frakp F L γ) ^ (Module.finrank F L / (frakp F L γ).natDegree) := by
  apply embedAtoLPoly_injective (F := F) (L := L)
  have hc0 : embedAtoLPoly F L ((drinfeldCharpoly φ (frobEnd φ)).coeff 0) =
      (companionProd φ (Module.finrank F L)).charpoly.coeff 0 := by
    rw [charpoly_companionProd_finrank, ← map_crysCharpolyA, ← drinfeldCharpoly_eq_crysCharpolyA,
      Polynomial.coeff_map]
    rfl
  rw [hc0]
  have hchar0 : ∀ M : Matrix (Fin r) (Fin r) L[X],
      M.charpoly.coeff 0 = (-1 : L[X]) ^ r * M.det := by
    intro M
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.charpoly]
    change Polynomial.evalRingHom 0 M.charmatrix.det = (-1 : L[X]) ^ r * M.det
    rw [RingHom.map_det]
    have heval : (Polynomial.evalRingHom 0).mapMatrix M.charmatrix = (-1 : L[X]) • M := by
      apply Matrix.ext
      intro i j
      by_cases hij : i = j <;> simp [hij]
    rw [heval, Matrix.det_smul, Fintype.card_fin]
  rw [hchar0, det_companionProd_finrank, map_mul, map_pow, embedAtoLPoly_C, map_mul, map_pow,
    map_neg, map_one, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1,
    map_mul, map_pow, embedAtoLPoly_C, map_mul, map_pow, map_neg, map_one, Polynomial.C_mul,
    Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
  rw [pow_add]
  ring

/-- Specialization to the prime-field case (`m = n`, `main.tex:1208-1209`):
`a_0 = (-1)^{n(r+1)+r} N_{L/F}(Δ_r)^{-1} 𝔭`. -/
theorem drinfeldCharpoly_frob_coeff_zero_primeField (φ : DrinfeldModule F L γ r)
    (hprime : IsPrimeField F L γ) :
    (drinfeldCharpoly φ (frobEnd φ)).coeff 0 =
      Polynomial.C ((-1 : F) ^ (Module.finrank F L * (r + 1) + r) *
          (Algebra.norm F (φ.coeff r))⁻¹) *
        frakp F L γ := by
  rw [drinfeldCharpoly_frob_coeff_zero, (isPrimeField_iff F L γ).mp hprime,
    Nat.div_self Module.finrank_pos, pow_one]

end GaraiPapikianConstantTerm

section SourceNoteCounterexample

/-- Concrete counterexample to Algorithm `CharPolyFrobenius` line 1150 (`main.tex:1150`):
for odd rank `r = 1` over `F = L = ZMod 3` (`q = 3, n = 1`), the printed formula `det(Ā - Z I)`
gives `1 - Z` (not monic) instead of `det(Z I - Ā) = Z - 1`. -/
theorem charPolyFrobenius_line1150_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) (ZMod 3) := Matrix.of fun _ _ => 1
    let printed := (A.map Polynomial.C - Matrix.scalar (Fin 1) Polynomial.X).det
    printed ≠ A.charpoly ∧ ¬printed.Monic ∧ A.charpoly.Monic := by
  intro A printed
  have hpr : printed = 1 - Polynomial.X := by
    simp [printed, A, Matrix.det_unique]
  have hch : A.charpoly = Polynomial.X - 1 := by
    simp [Matrix.charpoly, A, Matrix.det_unique]
  have hcoeff_pr : (1 - Polynomial.X : (ZMod 3)[X]).coeff 1 = -1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
    simp
  have hcoeff_ch : (Polynomial.X - 1 : (ZMod 3)[X]).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
    simp
  refine ⟨?_, ?_, A.charpoly_monic⟩
  · intro heq
    rw [hpr, hch] at heq
    have hc := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) heq
    rw [hcoeff_pr, hcoeff_ch] at hc
    exact absurd hc (by decide)
  · rw [hpr]
    intro hmon
    have hdeg : (1 - Polynomial.X : (ZMod 3)[X]).natDegree = 1 := by
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      · rw [hcoeff_pr]; decide
    have hlc := hmon.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg, hcoeff_pr] at hlc
    exact absurd hlc (by decide)

end SourceNoteCounterexample

end

end Papers.arxiv_2302_08611
