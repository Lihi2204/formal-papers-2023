module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksander J. Cianciara, Zachary Coleman,
   S. James Gates, Youngik Tom Lee, Ziyang Zhang, "$\cal N$=2 SUSY and the
   Hexipentisteriruncicantitruncated 7-Simplex", arXiv:2304.09830 (v1),
   https://arxiv.org/abs/2304.09830v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09830.SupermultipletDefs
import all Papers.arxiv_2304_09830.SupermultipletDefs

/-!
# Recursive Construction of Supermultiplets

Formalizes Sections 2, 2.1, 2.2, and 2.3 of `arXiv:2304.09830v1` under standard Lean axioms: Pauli
lifts, `chiralGamma` / `IsGardenAlgebra` equivalence, rectangular `IsRectGardenAlgebra`
impossibility, $\mathcal{N}=1$ quartet Garden algebras and $S_4$ / `BC(4)` partitions,
$\mathcal{N}=2$ octet classification, rank-1 `ccOctet` `HasOnShellObstruction`, unsigned Kronecker
recursion, boolean factor bijections, 8-window cyclic 4-bit flip classification, bitflip-dual sign
recursion, HYMN chirality dissection, and BK-weight rank-sum preservation.
-/

public section

namespace Papers.arxiv_2304_09830

open scoped Matrix Kronecker

/-! ### 1. Pauli Identities, Chiral Lift, and Off-Shell Garden Algebra Equivalence -/

/-- Pauli raising/lowering identities and complex `chiralGamma` lift formulas. -/
theorem pauli_sigma_and_chiralGamma_identities {d : ℕ} (L Rm : Matrix (Fin d) (Fin d) ℂ) :
    (1 / 2 : ℂ) • (pauli1 + Complex.I • pauli2) = unitPlus ℂ ∧
      (1 / 2 : ℂ) • (pauli1 - Complex.I • pauli2) = unitMinus ℂ ∧
      (1 / (Real.sqrt 2 : ℂ)) • sigmaPlus = (1 / 2 : ℂ) • (pauli1 + Complex.I • pauli2) ∧
      (1 / (Real.sqrt 2 : ℂ)) • sigmaPlus = unitPlus ℂ ∧
      (1 / (Real.sqrt 2 : ℂ)) • sigmaMinus = (1 / 2 : ℂ) • (pauli1 - Complex.I • pauli2) ∧
      (1 / (Real.sqrt 2 : ℂ)) • sigmaMinus = unitMinus ℂ ∧
      chiralGamma L Rm = kronFlatten ((1 / 2 : ℂ) • (pauli1 + Complex.I • pauli2)) L +
        kronFlatten ((1 / 2 : ℂ) • (pauli1 - Complex.I • pauli2)) Rm ∧
      chiralGamma L Rm = kronFlatten ((1 / (Real.sqrt 2 : ℂ)) • sigmaPlus) L +
        kronFlatten ((1 / (Real.sqrt 2 : ℂ)) • sigmaMinus) Rm := by
  have hp1 : (1 / 2 : ℂ) • (pauli1 + Complex.I • pauli2) = unitPlus ℂ := by
    ext i j; rw [pauli1_def, pauli2_def]; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
    ring
  have hm1 : (1 / 2 : ℂ) • (pauli1 - Complex.I • pauli2) = unitMinus ℂ := by
    ext i j; rw [pauli1_def, pauli2_def]; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
    ring
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity)
  have hp2 : (1 / (Real.sqrt 2 : ℂ)) • sigmaPlus = (1 / 2 : ℂ) • (pauli1 + Complex.I • pauli2) := by
    rw [sigmaPlus_def, smul_smul]; congr 1; field_simp [h2]
  have hm2 : (1 / (Real.sqrt 2 : ℂ)) • sigmaMinus =
      (1 / 2 : ℂ) • (pauli1 - Complex.I • pauli2) := by
    rw [sigmaMinus_def, smul_smul]; congr 1; field_simp [h2]
  exact ⟨hp1, hm1, hp2, hp2.trans hp1, hm2, hm2.trans hm1,
    by rw [chiralGamma_def, hp1, hm1], by rw [chiralGamma_def, hp2.trans hp1, hm2.trans hm1]⟩

private lemma kronFlatten_ext {d : ℕ} {R : Type*} {M N : Matrix (Fin (2 * d)) (Fin (2 * d)) R}
    (h : ∀ p q : Fin 2 × Fin d, M (finProdFinEquiv p) (finProdFinEquiv q) =
      N (finProdFinEquiv p) (finProdFinEquiv q)) : M = N := by
  ext x y; obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective y; exact h p q
private lemma kronFlatten_proj_add_eq_iff {d : ℕ} {R : Type*} [Semiring R]
    (A B C D : Matrix (Fin d) (Fin d) R) :
    kronFlatten (projPlus R) A + kronFlatten (projMinus R) B =
      kronFlatten (projPlus R) C + kronFlatten (projMinus R) D ↔ A = C ∧ B = D := by
  refine ⟨fun h ↦ ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  · simpa [Matrix.add_apply] using
      congrFun (congrFun h (finProdFinEquiv (0, i))) (finProdFinEquiv (0, j))
  · simpa [Matrix.add_apply] using
      congrFun (congrFun h (finProdFinEquiv (1, i))) (finProdFinEquiv (1, j))
private lemma kronFlatten_smul_one {d : ℕ} {R : Type*} [Semiring R] (c : R) :
    c • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) R) =
      kronFlatten (projPlus R) (c • 1) + kronFlatten (projMinus R) (c • 1) :=
  kronFlatten_ext fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
    fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply, finProdFinEquiv.injective.eq_iff]
private lemma kronFlatten_proj_combo {d : ℕ} {R : Type*} [Semiring R] (c₁ c₂ : R)
    (A B : Matrix (Fin d) (Fin d) R) :
    c₁ • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) R) +
      c₂ • (kronFlatten (projPlus R) A + kronFlatten (projMinus R) B) =
      kronFlatten (projPlus R) (c₁ • 1 + c₂ • A) + kronFlatten (projMinus R) (c₁ • 1 + c₂ • B) :=
  kronFlatten_ext fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.add_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, smul_eq_mul]
private lemma chiralGamma_mul_chiralGamma {d : ℕ} {R : Type*} [Semiring R]
    (L₁ R₁ L₂ R₂ : Matrix (Fin d) (Fin d) R) :
    chiralGamma L₁ R₁ * chiralGamma L₂ R₂ =
      kronFlatten (projPlus R) (L₁ * R₂) + kronFlatten (projMinus R) (R₁ * L₂) := by
  rw [chiralGamma_def, chiralGamma_def]; refine kronFlatten_ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply, kronFlatten_apply]
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
private lemma kronFlatten_proj_mul {d : ℕ} {R : Type*} [Semiring R]
    (A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) R) :
    (kronFlatten (projPlus R) A₁ + kronFlatten (projMinus R) B₁) *
      (kronFlatten (projPlus R) A₂ + kronFlatten (projMinus R) B₂) =
      kronFlatten (projPlus R) (A₁ * A₂) + kronFlatten (projMinus R) (B₁ * B₂) :=
  kronFlatten_ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply, kronFlatten_apply]
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

/-- Anticommutator of two chiral gamma lifts decomposed into upper and lower diagonal blocks. -/
theorem matrixAnticomm_chiralGamma {d : ℕ} {R : Type*} [Semiring R]
    (L₁ R₁ L₂ R₂ : Matrix (Fin d) (Fin d) R) :
    matrixAnticomm (chiralGamma L₁ R₁) (chiralGamma L₂ R₂) =
      kronFlatten (projPlus R) (L₁ * R₂ + L₂ * R₁) +
        kronFlatten (projMinus R) (R₁ * L₂ + R₂ * L₁) := by
  rw [matrixAnticomm_apply_eq, chiralGamma_mul_chiralGamma, chiralGamma_mul_chiralGamma]
  exact kronFlatten_ext fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
    fin_cases a <;> fin_cases b <;> simp [Matrix.add_apply, add_comm]

/-- Euclidean Clifford anticommutation of `chiralGamma` is equivalent to `IsGardenAlgebra`. -/
theorem chiralGamma_anticomm_iff_isGardenAlgebra {d N : ℕ} {R : Type*} [Semiring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) :
    (∀ I J : Fin N, matrixAnticomm (chiralGamma (L I) (Rm I)) (chiralGamma (L J) (Rm J)) =
      (if I = J then (2 : R) else 0) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) R)) ↔
      IsGardenAlgebra L Rm := by
  rw [isGardenAlgebra_iff]; refine forall₂_congr fun I J ↦ ?_
  rw [matrixAnticomm_chiralGamma, kronFlatten_smul_one, kronFlatten_proj_add_eq_iff]

/-- Over any commutative ring of characteristic zero, a nonempty rectangular Garden algebra forces
$d_L = d_R$ (so none exists when $d_L \ne d_R$). -/
theorem eq_of_isRectGardenAlgebra {dL dR N : ℕ} {R : Type*} [CommRing R] [CharZero R]
    (hN : 0 < N) {L : Fin N → Matrix (Fin dL) (Fin dR) R}
    {Rm : Fin N → Matrix (Fin dR) (Fin dL) R} (hG : IsRectGardenAlgebra L Rm) : dL = dR := by
  obtain ⟨hL, hR⟩ := (isRectGardenAlgebra_iff L Rm).mp hG ⟨0, hN⟩ ⟨0, hN⟩
  simp only [↓reduceIte] at hL hR
  have htL := congrArg Matrix.trace hL; have htR := congrArg Matrix.trace hR
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htL htR
  rw [Matrix.trace_mul_comm (L ⟨0, hN⟩) (Rm ⟨0, hN⟩)] at htL
  have heq : ((2 * dL : ℕ) : R) = ((2 * dR : ℕ) : R) := by
    push_cast; simpa [two_mul] using htL.symm.trans htR
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (Nat.cast_injective heq)

/-! ### 2. Signed-Permutation Matrix Algebra and Six 4D $\mathcal{N}=1$ Quartets -/

private def negOneSignedPerm (d : ℕ) : SignedPerm d := ⟨1, fun _ ↦ true⟩

/-- Left sign-shift action multiplying the sign vector of `w : SignedPerm d` by `b`. -/
@[expose] def signShift {d : ℕ} (b : Fin d → Bool) (w : SignedPerm d) : SignedPerm d :=
  ⟨w.perm, fun i ↦ xor (b i) (w.sign i)⟩
@[simp] lemma signShift_perm {d : ℕ} (b : Fin d → Bool) (w : SignedPerm d) :
    (signShift b w).perm = w.perm := (rfl)
@[simp] lemma signShift_sign {d : ℕ} (b : Fin d → Bool) (w : SignedPerm d) (i : Fin d) :
    (signShift b w).sign i = xor (b i) (w.sign i) := (rfl)

/-- `signedPermMatrix` maps `(1 : SignedPerm d)` to `1`. -/
@[simp] theorem signedPermMatrix_one {d : ℕ} (R : Type*) [Ring R] :
    signedPermMatrix R (1 : SignedPerm d) = 1 := by
  ext i j; simp [SignedPerm.one_perm, SignedPerm.one_sign, Matrix.one_apply, eq_comm]
private lemma spm_negOne {d : ℕ} (R : Type*) [Ring R] :
    signedPermMatrix R (negOneSignedPerm d) = -1 := by
  ext i j; by_cases h : i = j <;> simp [negOneSignedPerm, h, eq_comm]
/-- Transpose of `signedPermMatrix R w` is `signedPermMatrix R w⁻¹`. -/
theorem signedPermMatrix_transpose {d : ℕ} (R : Type*) [Ring R] (w : SignedPerm d) :
    (signedPermMatrix R w)ᵀ = signedPermMatrix R w⁻¹ := by
  ext i j; simp only [Matrix.transpose_apply, signedPermMatrix_apply, SignedPerm.inv_perm,
    SignedPerm.inv_sign]
  by_cases h : j = w.perm.symm i
  · subst h; simp
  · simp [h, show i ≠ w.perm j from fun hi ↦ h (by subst hi; simp)]
/-- Row-indexed product law `signedPermMatrix R u * signedPermMatrix R v =
signedPermMatrix R (v * u)`. -/
theorem signedPermMatrix_mul {d : ℕ} (R : Type*) [Ring R] (u v : SignedPerm d) :
    signedPermMatrix R u * signedPermMatrix R v = signedPermMatrix R (v * u) := by
  ext i k; rw [Matrix.mul_apply, Fintype.sum_eq_single (u.perm i)]
  · simp only [signedPermMatrix_apply, ↓reduceIte, SignedPerm.mul_perm, Equiv.Perm.mul_apply,
      SignedPerm.mul_sign]
    by_cases hk : k = v.perm (u.perm i)
    · subst hk; by_cases b1 : u.sign i = true <;> by_cases b2 : v.sign (u.perm i) = true <;>
        simp [b1, b2]
    · simp [hk]
  · intro j hj; simp [signedPermMatrix_apply, hj]

private def gardenEntryInt {d : ℕ} (u v : SignedPerm d) (i k : Fin d) : ℤ :=
  (if v.perm k = u.perm i then if xor (u.sign i) (v.sign k) then -1 else 1 else 0) +
    (if u.perm k = v.perm i then if xor (v.sign i) (u.sign k) then -1 else 1 else 0)
private def gardenRightInt {d : ℕ} (u v : SignedPerm d) (i k : Fin d) : ℤ :=
  (∑ j : Fin d, if i = u.perm j ∧ k = v.perm j then if xor (u.sign j) (v.sign j) then -1 else 1
    else 0) + (∑ j : Fin d, if i = v.perm j ∧ k = u.perm j then
      if xor (v.sign j) (u.sign j) then -1 else 1 else 0)
private def checkGardenPair {d : ℕ} (u v : SignedPerm d) : Bool :=
  (List.finRange d).all fun i ↦ (List.finRange d).all fun k ↦ decide (gardenEntryInt u v i k = 0)
private def checkGardenFast {d N : ℕ} (w : Fin N → SignedPerm d) : Bool :=
  (List.finRange N).all fun I ↦ (List.finRange N).all fun J ↦
    (I == J) || checkGardenPair (w I) (w J)
private lemma gardenEntryInt_cast {d : ℕ} (R : Type*) [Ring R] (u v : SignedPerm d) (i k : Fin d) :
    (gardenEntryInt u v i k : R) = (signedPermMatrix R u * (signedPermMatrix R v)ᵀ +
      signedPermMatrix R v * (signedPermMatrix R u)ᵀ) i k := by
  have hmul (a b : SignedPerm d) : (signedPermMatrix R a * (signedPermMatrix R b)ᵀ) i k =
      if b.perm k = a.perm i then (if xor (a.sign i) (b.sign k) then -1 else 1) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (a.perm i)]
    · simp only [Matrix.transpose_apply, signedPermMatrix_apply, ↓reduceIte]
      by_cases hk : a.perm i = b.perm k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, ite_eq_left_iff.mpr fun h ↦ absurd hk.symm h]
        by_cases b1 : a.sign i = true <;> by_cases b2 : b.sign k = true <;> simp [b1, b2]
      · simp [hk, Ne.symm hk]
    · intro j hj; simp [signedPermMatrix_apply, hj]
  rw [Matrix.add_apply, hmul, hmul]; simp only [gardenEntryInt, Int.cast_add]; congr 1 <;>
    split_ifs <;> simp
private lemma gardenRightInt_cast {d : ℕ} (R : Type*) [Ring R] (u v : SignedPerm d) (i k : Fin d) :
    (gardenRightInt u v i k : R) = ((signedPermMatrix R u)ᵀ * signedPermMatrix R v +
      (signedPermMatrix R v)ᵀ * signedPermMatrix R u) i k := by
  have hmul (a b : SignedPerm d) : ((signedPermMatrix R a)ᵀ * signedPermMatrix R b) i k =
      ∑ j : Fin d, if i = a.perm j ∧ k = b.perm j then
        (if xor (a.sign j) (b.sign j) then -1 else 1) else 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.transpose_apply, signedPermMatrix_apply]
    by_cases h1 : i = a.perm j <;> by_cases h2 : k = b.perm j <;> simp [h1, h2]
    by_cases s1 : a.sign j = true <;> by_cases s2 : b.sign j = true <;> simp [s1, s2]
  rw [Matrix.add_apply, hmul, hmul]; simp only [gardenRightInt, Int.cast_add, Int.cast_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> split_ifs <;> simp
private lemma checkGardenPair_of_anticomm {d : ℕ} {R : Type*} [Ring R] [CharZero R]
    {u v : SignedPerm d} (hmat : signedPermMatrix R u * (signedPermMatrix R v)ᵀ +
      signedPermMatrix R v * (signedPermMatrix R u)ᵀ = 0) : checkGardenPair u v = true := by
  simp only [checkGardenPair, List.all_eq_true, decide_eq_true_eq]; intro i _ k _
  exact Int.cast_eq_zero.mp ((gardenEntryInt_cast R u v i k).trans (congrFun (congrFun hmat i) k))
private lemma isGardenAlgebra_of_checkGardenFast {d N : ℕ} (R : Type*) [Ring R]
    {w : Fin N → SignedPerm d} (hc : checkGardenFast w = true) :
    IsGardenAlgebra (fun I ↦ signedPermMatrix R (w I)) (fun I ↦ (signedPermMatrix R (w I))ᵀ) := by
  simp only [checkGardenFast, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  rw [isGardenAlgebra_iff]; intro I J; by_cases hIJ : I = J
  · subst hIJ; simp [signedPermMatrix_transpose, signedPermMatrix_mul, two_smul]
  · simp only [hIJ, ↓reduceIte, zero_smul]
    rcases hc I (List.mem_finRange I) J (List.mem_finRange J) with rfl | hp
    · exact absurd rfl hIJ
    · simp only [checkGardenPair, List.all_eq_true, decide_eq_true_eq] at hp
      have hL : signedPermMatrix R (w I) * (signedPermMatrix R (w J))ᵀ +
          signedPermMatrix R (w J) * (signedPermMatrix R (w I))ᵀ = 0 := Matrix.ext fun i k ↦ by
        have h := hp i (List.mem_finRange i) k (List.mem_finRange k)
        have h' := gardenEntryInt_cast R (w I) (w J) i k; rw [h, Int.cast_zero] at h'; exact h'.symm
      let A := signedPermMatrix R (w I); let B := signedPermMatrix R (w J)
      have hAA : Aᵀ * A = 1 := by
        dsimp [A]; rw [signedPermMatrix_transpose, signedPermMatrix_mul, mul_inv_cancel,
          signedPermMatrix_one]
      refine ⟨hL, ?_⟩
      calc Aᵀ * B + Bᵀ * A = (Aᵀ * A) * (Bᵀ * A) + (Aᵀ * B) * (Aᵀ * A) := by
            rw [hAA, one_mul, mul_one, add_comm]
        _ = Aᵀ * (A * Bᵀ + B * Aᵀ) * A := by simp only [mul_add, add_mul, mul_assoc]
        _ = 0 := by rw [show A * Bᵀ + B * Aᵀ = 0 from hL, mul_zero, zero_mul]
private lemma isGardenAlgebra_iff_checkGardenFast {d N : ℕ} (R : Type*) [Ring R] [CharZero R]
    (w : Fin N → SignedPerm d) :
    IsGardenAlgebra (fun I ↦ signedPermMatrix R (w I)) (fun I ↦ (signedPermMatrix R (w I))ᵀ) ↔
      checkGardenFast w = true := by
  refine ⟨fun hG ↦ ?_, isGardenAlgebra_of_checkGardenFast R⟩
  simp only [checkGardenFast, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]; intro I _ J _
  exact if hIJ : I = J then Or.inl hIJ else Or.inr (checkGardenPair_of_anticomm (R := R)
    (by simpa [hIJ] using ((isGardenAlgebra_iff _ _).mp hG I J).1))

/-- Left sign-shifting any `SignedPerm d` family by `b` preserves `IsGardenAlgebra`. -/
theorem isGardenAlgebra_signShift {d N : ℕ} (R : Type*) [Ring R] (b : Fin d → Bool)
    {w : Fin N → SignedPerm d} (hG : IsGardenAlgebra (fun I ↦ signedPermMatrix R (w I))
      (fun I ↦ (signedPermMatrix R (w I))ᵀ)) :
    IsGardenAlgebra (fun I ↦ signedPermMatrix R (signShift b (w I)))
      (fun I ↦ (signedPermMatrix R (signShift b (w I)))ᵀ) := by
  let sb : SignedPerm d := ⟨1, b⟩; let S := signedPermMatrix R sb
  have hsb : sb * sb = 1 := by ext i <;> simp [sb, SignedPerm.mul_sign]
  have hS : S * S = 1 := by dsimp [S]; rw [signedPermMatrix_mul, hsb, signedPermMatrix_one]
  have hu (u : SignedPerm d) : signShift b u = u * sb := by ext i <;> simp [sb, Bool.xor_comm]
  have hL_eq (u : SignedPerm d) : signedPermMatrix R (signShift b u) = S * signedPermMatrix R u :=
    by dsimp [S]; rw [hu, signedPermMatrix_mul]
  have hR_eq (u : SignedPerm d) : (signedPermMatrix R (signShift b u))ᵀ =
      (signedPermMatrix R u)ᵀ * S := by
    dsimp [S]; rw [signedPermMatrix_transpose, hu, mul_inv_rev, mul_eq_one_iff_inv_eq.mp hsb,
      ← signedPermMatrix_mul, ← signedPermMatrix_transpose]
  rw [isGardenAlgebra_iff] at hG ⊢; intro I J; obtain ⟨hL, hR⟩ := hG I J
  rw [hR_eq, hR_eq, hL_eq, hL_eq]
  have hmid (A B : Matrix (Fin d) (Fin d) R) : (A * S) * (S * B) = A * B := by
    rw [mul_assoc, ← mul_assoc S, hS, one_mul]
  have hfac (A B C D : Matrix (Fin d) (Fin d) R) :
      S * A * (B * S) + S * C * (D * S) = S * (A * B + C * D) * S := by
    simp only [mul_add, add_mul, mul_assoc]
  refine ⟨?_, by simpa only [hmid] using hR⟩
  rw [hfac, hL]; by_cases hIJ : I = J <;> simp [hIJ, two_smul, mul_add, add_mul, hS]

/-- Indexed family of the six 4D $\mathcal{N}=1$ quartets `(CM, TM, VM, VM₁, VM₂, VM₃)`. -/
@[expose] def n1QuartetFamily : Fin 6 → Fin 4 → SignedPerm 4
  | 0 => cmQuartet | 1 => tmQuartet | 2 => vmQuartet
  | 3 => vm1Quartet | 4 => vm2Quartet | 5 => vm3Quartet

/-- Off-shell $\mathcal{GR}(4, 4)$ `IsGardenAlgebra` holds for all six $\mathcal{N}=1$ quartets. -/
theorem isGardenAlgebra_n1Quartets (R : Type*) [Ring R] :
    (∀ k : Fin 6, IsGardenAlgebra (fun I ↦ signedPermMatrix R (n1QuartetFamily k I))
      (fun I ↦ (signedPermMatrix R (n1QuartetFamily k I))ᵀ)) ∧
      (∀ q ∈ [cmQuartet, tmQuartet, vmQuartet, vm1Quartet, vm2Quartet, vm3Quartet],
        IsGardenAlgebra (fun I ↦ signedPermMatrix R (q I))
          (fun I ↦ (signedPermMatrix R (q I))ᵀ)) := by
  have hk (k : Fin 6) : IsGardenAlgebra (fun I ↦ signedPermMatrix R (n1QuartetFamily k I))
      (fun I ↦ (signedPermMatrix R (n1QuartetFamily k I))ᵀ) := by
    fin_cases k <;> exact isGardenAlgebra_of_checkGardenFast R (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hk, hk 0, hk 1, hk 2, hk 3, hk 4, hk 5⟩

/-- Unsigned permutation `Finset` of a 4-element signed-permutation quartet. -/
@[expose] def quartetPermSet (q : Fin 4 → SignedPerm 4) : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.image fun I ↦ (q I).perm
/-- Signed `Finset` of a 4-element `SignedPerm 4` quartet. -/
@[expose] def quartetSignedSet (q : Fin 4 → SignedPerm 4) : Finset (SignedPerm 4) :=
  Finset.univ.image q

/-- The unsigned projections of the six $\mathcal{N}=1$ quartets partition $S_4$ (`6 × 4 = 24`),
their raw signed union in `SignedPerm 4` (`|BC(4)| = 384`) has size `24` and omits `1`, and closing
under `signShift` yields `96` disjoint 4-element `IsGardenAlgebra` quartets partitioning `BC(4)`. -/
theorem n1Quartet_partition_and_shifted_bc4_repair (R : Type*) [Ring R] :
    (∀ k : Fin 6, (quartetPermSet (n1QuartetFamily k)).card = 4) ∧
      (∀ j k : Fin 6, j ≠ k →
        Disjoint (quartetPermSet (n1QuartetFamily j)) (quartetPermSet (n1QuartetFamily k))) ∧
      Finset.univ.biUnion (fun k : Fin 6 ↦ quartetPermSet (n1QuartetFamily k)) = Finset.univ ∧
      Fintype.card (SignedPerm 4) = 384 ∧
      (Finset.univ.biUnion (fun k : Fin 6 ↦ quartetSignedSet (n1QuartetFamily k))).card = 24 ∧
      (∀ k : Fin 6, (1 : SignedPerm 4) ∉ quartetSignedSet (n1QuartetFamily k)) ∧
      Finset.univ.biUnion (fun k : Fin 6 ↦ quartetSignedSet (n1QuartetFamily k)) ≠ Finset.univ ∧
      Fintype.card (Fin 6 × (Fin 4 → Bool)) = 96 ∧
      (∀ p : Fin 6 × (Fin 4 → Bool),
        (quartetSignedSet (fun I ↦ signShift p.2 (n1QuartetFamily p.1 I))).card = 4 ∧
          IsGardenAlgebra (fun I ↦ signedPermMatrix R (signShift p.2 (n1QuartetFamily p.1 I)))
            (fun I ↦ (signedPermMatrix R (signShift p.2 (n1QuartetFamily p.1 I)))ᵀ)) ∧
      (∀ p q : Fin 6 × (Fin 4 → Bool), p ≠ q →
        Disjoint (quartetSignedSet (fun I ↦ signShift p.2 (n1QuartetFamily p.1 I)))
          (quartetSignedSet (fun I ↦ signShift q.2 (n1QuartetFamily q.1 I)))) ∧
      Finset.univ.biUnion (fun p : Fin 6 × (Fin 4 → Bool) ↦
        quartetSignedSet (fun I ↦ signShift p.2 (n1QuartetFamily p.1 I))) = Finset.univ := by
  have hnot1 : ∀ k : Fin 6, (1 : SignedPerm 4) ∉ quartetSignedSet (n1QuartetFamily k) := by
    intro k hk; simp only [quartetSignedSet, Finset.mem_image, Finset.mem_univ, true_and] at hk
    obtain ⟨I, hI⟩ := hk
    have h0 : ∀ i : Fin 4, (n1QuartetFamily k I).perm i = i ∧
        (n1QuartetFamily k I).sign i = false := fun i ↦
      ⟨by simpa using congrArg (·.perm i) hI, by simpa using congrArg (·.sign i) hI⟩
    have hchk : (List.finRange 6).all (fun k : Fin 6 ↦ (List.finRange 4).all fun I : Fin 4 ↦
        (List.finRange 4).any fun i : Fin 4 ↦
          (n1QuartetFamily k I).perm i != i || (n1QuartetFamily k I).sign i) = true := by decide
    simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
      bne_iff_ne, ne_eq, forall_true_left] at hchk
    obtain ⟨i, hi⟩ := hchk k I
    exact hi.elim (fun hp ↦ hp (h0 i).1) (fun hs ↦ absurd (h0 i).2 (by simp [hs]))
  have hperm_inj : Function.Injective (fun x : Fin 6 × Fin 4 ↦ (n1QuartetFamily x.1 x.2).perm) := by
    rintro ⟨k₁, I₁⟩ ⟨k₂, I₂⟩ h
    have hv : ∀ i : Fin 4, (n1QuartetFamily k₁ I₁).perm i =
        (n1QuartetFamily k₂ I₂).perm i := fun i ↦ congrArg (· i) h
    have hchk : (List.finRange 6).all (fun a₁ ↦ (List.finRange 4).all fun b₁ ↦
        (List.finRange 6).all fun a₂ ↦ (List.finRange 4).all fun b₂ ↦
          ((List.finRange 4).any fun i ↦
            (n1QuartetFamily a₁ b₁).perm i != (n1QuartetFamily a₂ b₂).perm i) ||
          (a₁ == a₂ && b₁ == b₂)) = true := by decide
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.or_eq_true,
      List.any_eq_true, true_and, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk k₁ I₁ k₂ I₂ with ⟨i, hi⟩ | ⟨rfl, rfl⟩
    · exact absurd (hv i) hi
    · rfl
  let gp : Fin 6 × Fin 4 → Equiv.Perm (Fin 4) := fun x ↦ (n1QuartetFamily x.1 x.2).perm
  have hgp_surj : Function.Surjective gp := ((Fintype.bijective_iff_injective_and_card gp).mpr
    ⟨hperm_inj, by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm]; norm_num⟩).2
  let f : (Fin 6 × (Fin 4 → Bool)) × Fin 4 → SignedPerm 4 :=
    fun ⟨⟨k, b⟩, I⟩ ↦ signShift b (n1QuartetFamily k I)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨k₁, b₁⟩, I₁⟩ ⟨⟨k₂, b₂⟩, I₂⟩ heq
    rcases Prod.mk.inj (@hperm_inj (k₁, I₁) (k₂, I₂)
      (by simpa [f] using congrArg SignedPerm.perm heq)) with ⟨rfl, rfl⟩
    have hb : b₁ = b₂ := funext fun m ↦ by
      have hm := congrFun (congrArg SignedPerm.sign heq) m; simp only [f, signShift_sign] at hm
      cases hb1 : b₁ m <;> cases hb2 : b₂ m <;>
        cases hs : (n1QuartetFamily k₁ I₁).sign m <;> simp [hb1, hb2, hs] at hm ⊢
    exact hb ▸ rfl
  have hf_surj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [SignedPerm.card_eq]; simp only [Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]; norm_num⟩).2
  have hcard4 : ∀ k : Fin 6, (quartetPermSet (n1QuartetFamily k)).card = 4 := fun k ↦ by
    rw [quartetPermSet, Finset.card_image_of_injective _ fun I J hIJ ↦
      (Prod.mk.inj (@hperm_inj (k, I) (k, J) hIJ)).2, Finset.card_fin]
  have hcard24 : (Finset.univ.biUnion (fun k : Fin 6 ↦ quartetSignedSet (n1QuartetFamily k))).card =
      24 := by
    rw [Finset.card_biUnion (fun j _ k _ hjk ↦ Finset.disjoint_left.mpr fun w hj hk ↦ ?_)]
    · simp only [quartetSignedSet, Finset.card_image_of_injective _ fun I J hIJ ↦
        (Prod.mk.inj (@hperm_inj (_, I) (_, J) (congrArg SignedPerm.perm hIJ))).2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · simp only [quartetSignedSet, Finset.mem_image, Finset.mem_univ, true_and] at hj hk
      obtain ⟨I, rfl⟩ := hj; obtain ⟨J, hIJ⟩ := hk
      exact hjk (Prod.mk.inj (@hperm_inj (j, I) (k, J) (congrArg SignedPerm.perm hIJ).symm)).1
  have h96 : Fintype.card (Fin 6 × (Fin 4 → Bool)) = 96 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]; norm_num
  refine ⟨hcard4, fun j k hjk ↦ Finset.disjoint_left.mpr fun π hj hk ↦ ?_, ?_,
    by rw [SignedPerm.card_eq]; norm_num, hcard24, hnot1, fun h ↦ ?_, h96,
    fun p ↦ ⟨?_, isGardenAlgebra_signShift R p.2 ((isGardenAlgebra_n1Quartets R).1 p.1)⟩,
    fun p q hpq ↦ Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_, ?_⟩
  · simp only [quartetPermSet, Finset.mem_image, Finset.mem_univ, true_and] at hj hk
    obtain ⟨I, rfl⟩ := hj; obtain ⟨J, hIJ⟩ := hk
    exact hjk (Prod.mk.inj (@hperm_inj (j, I) (k, J) hIJ.symm)).1
  · ext π; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, quartetPermSet,
      Finset.mem_image, iff_true]; obtain ⟨⟨k, I⟩, rfl⟩ := hgp_surj π; exact ⟨k, I, rfl⟩
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (h ▸ Finset.mem_univ (1 : SignedPerm 4))
    exact hnot1 k hk
  · rw [quartetSignedSet, Finset.card_image_of_injective _ fun I J hIJ ↦
      (Prod.mk.inj (@hf_inj (p, I) (p, J) hIJ)).2, Finset.card_fin]
  · simp only [quartetSignedSet, Finset.mem_image, Finset.mem_univ, true_and] at hw1 hw2
    obtain ⟨I₁, rfl⟩ := hw1; obtain ⟨I₂, heq⟩ := hw2
    exact hpq (Prod.mk.inj (@hf_inj (q, I₂) (p, I₁) heq)).1.symm
  · ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, quartetSignedSet,
      Finset.mem_image, iff_true]; obtain ⟨⟨p, I⟩, rfl⟩ := hf_surj w; exact ⟨p, I, rfl⟩

/-! ### 3. Seven 4D $\mathcal{N}=2$ Octets, Rank-1 Obstruction, and Unsigned Recursion -/

/-- Off-shell $\mathcal{GR}(8, 8)$ `IsGardenAlgebra` holds for `cvOctet`, `ctOctet`, and `origOctet`
over any ring `R`, while `ccOctet`, `ttOctet`, `vvOctet`, and `tvOctet` fail in characteristic
zero. -/
theorem isGardenAlgebra_offShell_and_onShell_octets (R : Type*) [Ring R] :
    (∀ oct ∈ [cvOctet, ctOctet, origOctet],
      IsGardenAlgebra (fun I ↦ signedPermMatrix R (oct I))
        (fun I ↦ (signedPermMatrix R (oct I))ᵀ)) ∧
      (CharZero R → ∀ oct ∈ [ccOctet, ttOctet, vvOctet, tvOctet],
        ¬ IsGardenAlgebra (fun I ↦ signedPermMatrix R (oct I))
          (fun I ↦ (signedPermMatrix R (oct I))ᵀ)) := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨isGardenAlgebra_of_checkGardenFast R (by decide),
      isGardenAlgebra_of_checkGardenFast R (by decide),
      isGardenAlgebra_of_checkGardenFast R (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      isGardenAlgebra_iff_checkGardenFast R]
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- Rank-1 Clifford obstruction coefficient tensor $\mathcal{N}_{IJ}^{0}$ for `ccOctet`. -/
@[expose] def ccObstructionCoeff (R : Type*) [Ring R] (I J : Fin 8) (_ : Fin 1) : R :=
  if (I = 0 ∧ J = 5) ∨ (I = 5 ∧ J = 0) ∨ (I = 3 ∧ J = 6) ∨ (I = 6 ∧ J = 3) then 1
  else if (I = 1 ∧ J = 4) ∨ (I = 4 ∧ J = 1) ∨ (I = 2 ∧ J = 7) ∨ (I = 7 ∧ J = 2) then -1 else 0
/-- Single $16 \times 16$ obstruction generator $\kappa_0 = \{\hat{\gamma}_0, \hat{\gamma}_5\}$. -/
@[expose] def ccObstructionKappa (R : Type*) [Ring R] (_ : Fin 1) : Matrix (Fin 16) (Fin 16) R :=
  matrixAnticomm
    (chiralGamma (signedPermMatrix R (ccOctet 0)) (signedPermMatrix R (ccOctet 0))ᵀ)
    (chiralGamma (signedPermMatrix R (ccOctet 5)) (signedPermMatrix R (ccOctet 5))ᵀ)

/-- `ccOctet` satisfies the rank-1 on-shell obstruction relation `HasOnShellObstruction` over any
characteristic-zero ring. -/
theorem hasOnShellObstruction_ccOctet (R : Type*) [Ring R] [CharZero R] :
    HasOnShellObstruction (fun I ↦ signedPermMatrix R (ccOctet I))
      (fun I ↦ (signedPermMatrix R (ccOctet I))ᵀ)
      (ccObstructionCoeff R) (ccObstructionKappa R) := by
  have hint : ∀ I J i k : Fin 8,
      gardenEntryInt (ccOctet I) (ccOctet J) i k = (if I = J then if i = k then 2 else 0 else 0) +
        ccObstructionCoeff ℤ I J 0 * gardenEntryInt (ccOctet 0) (ccOctet 5) i k ∧
      gardenRightInt (ccOctet I) (ccOctet J) i k = (if I = J then if i = k then 2 else 0 else 0) +
        ccObstructionCoeff ℤ I J 0 * gardenRightInt (ccOctet 0) (ccOctet 5) i k := by decide
  have hc_cast (I J : Fin 8) : (ccObstructionCoeff ℤ I J 0 : R) = ccObstructionCoeff R I J 0 := by
    dsimp [ccObstructionCoeff]; split_ifs <;> simp
  rw [hasOnShellObstruction_iff]; refine ⟨fun I J ↦ ?_, ⟨0, 5, fun h0 ↦ ?_⟩⟩
  · rw [Fintype.sum_unique]
    change matrixAnticomm _ _ = (if I = J then (2 : R) else 0) • 1 + ccObstructionCoeff R I J 0 •
      matrixAnticomm
        (chiralGamma (signedPermMatrix R (ccOctet 0)) (signedPermMatrix R (ccOctet 0))ᵀ)
        (chiralGamma (signedPermMatrix R (ccOctet 5)) (signedPermMatrix R (ccOctet 5))ᵀ)
    rw [matrixAnticomm_chiralGamma, matrixAnticomm_chiralGamma, kronFlatten_proj_combo,
      kronFlatten_proj_add_eq_iff]
    refine ⟨Matrix.ext fun i k ↦ ?_, Matrix.ext fun i k ↦ ?_⟩
    · rw [← gardenEntryInt_cast, (hint I J i k).1]; push_cast; rw [hc_cast, gardenEntryInt_cast]
      by_cases hIJ : I = J <;> by_cases hik : i = k <;> simp [hIJ, hik, mul_add]
    · rw [← gardenRightInt_cast, (hint I J i k).2]; push_cast; rw [hc_cast, gardenRightInt_cast]
      by_cases hIJ : I = J <;> by_cases hik : i = k <;> simp [hIJ, hik, mul_add]
  · have hpair : ¬ checkGardenPair (ccOctet 0) (ccOctet 5) = true := by decide
    apply hpair; refine checkGardenPair_of_anticomm (R := R) ?_
    rw [matrixAnticomm_chiralGamma, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      kronFlatten_smul_one, zero_smul, kronFlatten_proj_add_eq_iff] at h0
    exact h0.1

private lemma permMatrix_apply_eq {n : ℕ} (R : Type*) [Semiring R] (σ : Equiv.Perm (Fin n))
    (i j : Fin n) : σ.permMatrix R i j = if j = σ i then 1 else 0 := by
  change σ.toPEquiv.toMatrix i j = _
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, eq_comm]

/-- Projector identities $\frac{1}{2}(I_2 \pm \sigma^3) = \mathbf{P}^{\pm}$ and Kronecker formulas
for `concatPermDiag` and `concatPermOffDiag`. -/
theorem half_one_pm_pauli3_and_concatPerm_permMatrix {d : ℕ} {K R : Type*}
    [DivisionRing K] [CharZero K] [Semiring R] (σ τ : Equiv.Perm (Fin d)) :
    (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauli3) = projPlus ℂ ∧
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli3) = projMinus ℂ ∧
      (1 / 2 : K) • ((1 : Matrix (Fin 2) (Fin 2) K) + realPauli3 K) = projPlus K ∧
      (1 / 2 : K) • ((1 : Matrix (Fin 2) (Fin 2) K) - realPauli3 K) = projMinus K ∧
      (concatPermDiag σ τ).permMatrix R =
        kronFlatten (projPlus R) (σ.permMatrix R) + kronFlatten (projMinus R) (τ.permMatrix R) ∧
      (concatPermOffDiag σ τ).permMatrix R =
        kronFlatten (unitPlus R) (σ.permMatrix R) + kronFlatten (unitMinus R) (τ.permMatrix R) :=
  ⟨by ext i j; rw [pauli3_def]; fin_cases i <;> fin_cases j <;>
      simp [TauCeti.pauli_apply]; norm_num,
    by ext i j; rw [pauli3_def]; fin_cases i <;> fin_cases j <;>
      simp [TauCeti.pauli_apply]; norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [one_add_one_eq_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [one_add_one_eq_two],
    kronFlatten_ext fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
      simp only [permMatrix_apply_eq, concatPermDiag_apply, Matrix.add_apply, kronFlatten_apply]
      fin_cases a <;> fin_cases b <;> simp [finProdFinEquiv.injective.eq_iff],
    kronFlatten_ext fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
      simp only [permMatrix_apply_eq, concatPermOffDiag_apply, Matrix.add_apply, kronFlatten_apply]
      fin_cases a <;> fin_cases b <;> simp [finProdFinEquiv.injective.eq_iff]⟩

/-- Recursive unsigned permutation construction combining `p1, p2 : Fin m → Equiv.Perm (Fin d)`. -/
@[expose] def recursivePermOctet {d m : ℕ} (p1 p2 : Fin m → Equiv.Perm (Fin d)) :
    Fin (2 * m) → Equiv.Perm (Fin (2 * d)) :=
  fun I ↦ let p := finProdFinEquiv.symm I
    if p.1 = 0 then concatPermDiag (p1 p.2) (p2 p.2) else concatPermOffDiag (p1 p.2) (p2 p.2)

/-- Unsigned recursion for `CC, CV, CT, TT, VV, TV` and counterexample to swapped `σ⁻ / σ⁺` order
on `(ctOctet 4).perm`. -/
theorem n2Octet_unsigned_recursion_and_swapped_erratum :
    (ctOctet 4).perm = concatPermOffDiag (cmQuartet 0).perm (tmQuartet 0).perm ∧
      ((ctOctet 4).perm).permMatrix ℤ ≠
        kronFlatten (unitMinus ℤ) ((cmQuartet 0).perm.permMatrix ℤ) +
          kronFlatten (unitPlus ℤ) ((tmQuartet 0).perm.permMatrix ℤ) ∧
      (fun I ↦ (ccOctet I).perm) =
        recursivePermOctet (fun i ↦ (cmQuartet i).perm) (fun i ↦ (cmQuartet i).perm) ∧
      (fun I ↦ (cvOctet I).perm) = recursivePermOctet (fun i ↦ (cmQuartet i).perm)
        (fun i ↦ (vmQuartet (![1, 0, 3, 2] i)).perm) ∧
      (fun I ↦ (ctOctet I).perm) =
        recursivePermOctet (fun i ↦ (cmQuartet i).perm) (fun i ↦ (tmQuartet i).perm) ∧
      (fun I ↦ (ttOctet I).perm) =
        recursivePermOctet (fun i ↦ (tmQuartet i).perm) (fun i ↦ (tmQuartet i).perm) ∧
      (fun I ↦ (vvOctet I).perm) =
        recursivePermOctet (fun i ↦ (vmQuartet i).perm) (fun i ↦ (vmQuartet i).perm) ∧
      (fun I ↦ (tvOctet I).perm) = recursivePermOctet (fun i ↦ (tmQuartet i).perm)
        (fun i ↦ (vmQuartet (![1, 0, 3, 2] i)).perm) := by
  have heq_rec {oct : Fin 8 → SignedPerm 8} {q1 q2 : Fin 4 → Equiv.Perm (Fin 4)}
      (h : ∀ I j : Fin 8, (oct I).perm j = recursivePermOctet q1 q2 I j) :
      (fun I ↦ (oct I).perm) = recursivePermOctet q1 q2 := funext fun I ↦ Equiv.ext fun j ↦ h I j
  refine ⟨Equiv.ext fun j ↦ by revert j; decide, fun h ↦ ?_, heq_rec (by decide),
    heq_rec (by decide), heq_rec (by decide), heq_rec (by decide), heq_rec (by decide),
    heq_rec (by decide)⟩
  have hentry := congrFun (congrFun h (finProdFinEquiv ((0 : Fin 2), (1 : Fin 4))))
    (finProdFinEquiv ((1 : Fin 2), (3 : Fin 4)))
  rw [permMatrix_apply_eq, Matrix.add_apply, kronFlatten_apply, kronFlatten_apply] at hentry
  revert hentry; decide

/-! ### 4. Boolean Factors, Cyclic 4-Bit Flip Matrices, and HYMN Dissection -/

private lemma boolFactorToNat_succ {d : ℕ} (b : Fin (d + 1) → Bool) :
    boolFactorToNat b = (if b 0 then 1 else 0) + 2 * boolFactorToNat (fun j ↦ b j.succ) := by
  rw [boolFactorToNat_def, Fin.sum_univ_succ]; refine congrArg₂ (· + ·) (by simp) ?_
  rw [boolFactorToNat_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by cases b j.succ <;> simp [pow_succ']

/-- `boolFactorToNat` is bounded by $2^d$ and forms a bijection with `natToBoolFactor d`. -/
theorem boolFactorToNat_bijection {d r : ℕ} (b : Fin d → Bool) (hr : r < 2 ^ d) :
    boolFactorToNat b < 2 ^ d ∧ natToBoolFactor d (boolFactorToNat b) = b ∧
      boolFactorToNat (natToBoolFactor d r) = r := by
  refine ⟨?_, ?_, ?_⟩
  · clear hr; induction d with
    | zero => simp [boolFactorToNat_def]
    | succ d ih =>
      have hlt := ih (fun i ↦ b i.succ); rw [boolFactorToNat_succ, pow_succ']
      cases b 0 <;> simp <;> omega
  · clear hr; induction d with
    | zero => funext i; exact i.elim0
    | succ d ih =>
      funext i; rw [natToBoolFactor_apply, boolFactorToNat_succ]
      refine Fin.cases (by simp only [Fin.val_zero, Nat.testBit_zero]; cases b 0 <;>
        simp [Nat.add_mul_mod_self_left]) (fun j ↦ ?_) i
      rw [Fin.val_succ, Nat.testBit_succ, show ((if b 0 then 1 else 0) +
        2 * boolFactorToNat (fun k ↦ b k.succ)) / 2 = boolFactorToNat (fun k ↦ b k.succ) from by
          cases b 0 <;> dsimp <;> omega, ← natToBoolFactor_apply]
      exact congrFun (ih (fun k ↦ b k.succ)) j
  · clear b; induction d generalizing r with
    | zero => rcases Nat.eq_zero_of_le_zero (by omega : r ≤ 0) with rfl; simp [boolFactorToNat_def]
    | succ d ih =>
      have htail : (fun j : Fin d ↦ natToBoolFactor (d + 1) r j.succ) = natToBoolFactor d (r / 2) :=
        funext fun j ↦ by simp [Fin.val_succ, Nat.testBit_succ]
      rw [boolFactorToNat_succ, htail, ih (by rw [pow_succ'] at hr; omega)]
      simp only [natToBoolFactor_apply, Fin.val_zero, Nat.testBit_zero]
      by_cases hmod : r % 2 = 1 <;> simp [hmod] <;> omega

/-- Explicit decomposition of `cmQuartet 0` (`(10)_b ⟨1423⟩ = ⟨1 4̄ 2 3̄⟩`). -/
theorem cmQuartet_zero_decomposition :
    boolFactorToNat (cmQuartet 0).sign = 10 ∧
      signedPermMatrix ℤ (cmQuartet 0) = !![1, 0, 0, 0; 0, 0, 0, -1; 0, 1, 0, 0; 0, 0, -1, 0] ∧
      signDiagMatrix ℤ (cmQuartet 0).sign = !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] ∧
      (cmQuartet 0).perm.permMatrix ℤ = !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0] :=
  ⟨by rw [boolFactorToNat_def]; decide,
    by ext i j; rw [signedPermMatrix_apply]; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; rw [signDiagMatrix_apply]; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; rw [permMatrix_apply_eq]; fin_cases i <;> fin_cases j <;> decide⟩

/-- Concatenation of two length-`d` boolean sign vectors along `finProdFinEquiv`. -/
@[expose] def concatSign {d : ℕ} (b1 b2 : Fin d → Bool) : Fin (2 * d) → Bool :=
  fun k ↦ let p := finProdFinEquiv.symm k; if p.1 = 0 then b1 p.2 else b2 p.2

/-- Kronecker-projector decomposition of `signDiagMatrix R (concatSign b1 b2)`. -/
theorem signDiagMatrix_concatSign {d : ℕ} (R : Type*) [Ring R] (b1 b2 : Fin d → Bool) :
    signDiagMatrix R (concatSign b1 b2) =
      kronFlatten (projPlus R) (signDiagMatrix R b1) +
        kronFlatten (projMinus R) (signDiagMatrix R b2) :=
  kronFlatten_ext fun ⟨a, _⟩ ⟨b, _⟩ ↦ by
    fin_cases a <;> fin_cases b <;> simp [concatSign, finProdFinEquiv.injective.eq_iff]

/-- Involution, zero-trace, and Kronecker block decompositions of `cyclicFourBitMatrix`,
`bitflipCV`, and `bitflipCT`. -/
theorem cyclicFourBitMatrix_and_bitflip_properties (R : Type*) [Ring R] (start : Fin 8) :
    cyclicFourBitMatrix R start * cyclicFourBitMatrix R start = 1 ∧
      (cyclicFourBitMatrix R start).trace = 0 ∧
      bitflipCV R * bitflipCV R = 1 ∧ (bitflipCV R).trace = 0 ∧
      bitflipCT R * bitflipCT R = 1 ∧ (bitflipCT R).trace = 0 ∧
      bitflipCV R = kronFlatten (projPlus R) (halfBitflipCV R) +
        kronFlatten (projMinus R) (- halfBitflipCV R) ∧
      bitflipCT R = kronFlatten (projPlus R) (halfBitflipCT R) +
        kronFlatten (projMinus R) (- halfBitflipCT R) := by
  have hgen (s : Fin 8) : cyclicFourBitMatrix R s * cyclicFourBitMatrix R s = 1 ∧
      (cyclicFourBitMatrix R s).trace = 0 := ⟨by
      rw [cyclicFourBitMatrix_def, signDiagMatrix_def, Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 1; congr 1; ext k; cases cyclicFourBitSign s k <;> simp, by
      rw [cyclicFourBitMatrix_def, signDiagMatrix_def, Matrix.trace_diagonal]
      fin_cases s <;> simp [Fin.sum_univ_eight]⟩
  have hneg (b : Fin 4 → Bool) : signDiagMatrix R (fun i ↦ !b i) = - signDiagMatrix R b := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hb : b i = true <;> simp [hb]
    · simp [hij]
  have hc3 : cyclicFourBitSign 3 = concatSign ![false, false, false, true]
      (fun i ↦ !(![false, false, false, true] i)) := by decide
  have hc5 : cyclicFourBitSign 5 = concatSign ![true, false, false, false]
      (fun i ↦ !(![true, false, false, false] i)) := by decide
  refine ⟨(hgen start).1, (hgen start).2, ?_⟩; rw [bitflipCV_def, bitflipCT_def]
  exact ⟨(hgen 3).1, (hgen 3).2, (hgen 5).1, (hgen 5).2,
    by rw [cyclicFourBitMatrix_def, hc3, signDiagMatrix_concatSign, hneg, ← halfBitflipCV_def],
    by rw [cyclicFourBitMatrix_def, hc5, signDiagMatrix_concatSign, hneg, ← halfBitflipCT_def]⟩

/-- Candidate 4D $\mathcal{N}=2$ signed-permutation octet built recursively from `q1, q2` and a
cyclic 4-bit flip window `start : Fin 8`. -/
@[expose] def cyclicBitflipOctet (q1 q2 : Fin 4 → SignedPerm 4) (start : Fin 8) :
    Fin 8 → SignedPerm 8 :=
  fun I ↦ let p : Fin 2 × Fin 4 := finProdFinEquiv.symm I
    let baseSign := concatSign (q1 p.2).sign (q2 p.2).sign
    if p.1 = 0 then ⟨concatPermDiag (q1 p.2).perm (q2 p.2).perm, baseSign⟩
    else ⟨concatPermOffDiag (q1 p.2).perm (q2 p.2).perm,
      fun k ↦ xor (baseSign k) (cyclicFourBitSign start k)⟩
/-- Candidate octet retaining `oct` on `0..3` and applying `cyclicFourBitSign start` on `4..7`. -/
@[expose] def octetCyclicBitflip (oct : Fin 8 → SignedPerm 8) (start : Fin 8) :
    Fin 8 → SignedPerm 8 :=
  fun I ↦ let p : Fin 2 × Fin 4 := finProdFinEquiv.symm I
    if p.1 = 0 then oct I else ⟨(oct I).perm,
      fun k ↦ xor ((oct (finProdFinEquiv ((0 : Fin 2), p.2))).sign k) (cyclicFourBitSign start k)⟩

/-- Exhaustive 8-window classification of `cyclicBitflipOctet` and `octetCyclicBitflip`. -/
theorem cyclicBitflipOctet_window_classification (R : Type*) [Ring R] [CharZero R] :
    cyclicBitflipOctet cmQuartet tmQuartet 5 = ctOctet ∧
      cyclicBitflipOctet cmQuartet (fun i ↦ vmQuartet (![1, 0, 3, 2] i)) 3 = cvOctet ∧
      octetCyclicBitflip ctOctet 5 = ctOctet ∧ octetCyclicBitflip cvOctet 3 = cvOctet ∧
      (∀ t ∈ ([(cmQuartet, tmQuartet, (1 : Fin 8), (5 : Fin 8)),
          (cmQuartet, fun i ↦ vmQuartet (![1, 0, 3, 2] i), 3, 7),
          (cmQuartet, vmQuartet, 1, 5)] :
          List ((Fin 4 → SignedPerm 4) × (Fin 4 → SignedPerm 4) × Fin 8 × Fin 8)),
        ∀ s : Fin 8, IsGardenAlgebra
          (fun I ↦ signedPermMatrix R (cyclicBitflipOctet t.1 t.2.1 s I))
          (fun I ↦ (signedPermMatrix R (cyclicBitflipOctet t.1 t.2.1 s I))ᵀ) ↔
          s = t.2.2.1 ∨ s = t.2.2.2) ∧
      (∀ w ∈ ([cyclicBitflipOctet cmQuartet cmQuartet, cyclicBitflipOctet tmQuartet tmQuartet,
          cyclicBitflipOctet vmQuartet vmQuartet,
          cyclicBitflipOctet tmQuartet (fun i ↦ vmQuartet (![1, 0, 3, 2] i)),
          cyclicBitflipOctet tmQuartet vmQuartet, octetCyclicBitflip ccOctet,
          octetCyclicBitflip ttOctet, octetCyclicBitflip vvOctet, octetCyclicBitflip tvOctet] :
          List (Fin 8 → Fin 8 → SignedPerm 8)),
        ∀ s : Fin 8, ¬ IsGardenAlgebra (fun I ↦ signedPermMatrix R (w s I))
          (fun I ↦ (signedPermMatrix R (w s I))ᵀ)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      isGardenAlgebra_iff_checkGardenFast R]
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩

/-- Candidate `(CT)` octet repeating the un-tilded half-bitflip sign pattern in both blocks. -/
@[expose] def untildedCtOctet : Fin 8 → SignedPerm 8 :=
  fun I ↦ let p : Fin 2 × Fin 4 := finProdFinEquiv.symm I
    let baseSign := concatSign (cmQuartet p.2).sign (tmQuartet p.2).sign
    if p.1 = 0 then ⟨concatPermDiag (cmQuartet p.2).perm (tmQuartet p.2).perm, baseSign⟩
    else ⟨concatPermOffDiag (cmQuartet p.2).perm (tmQuartet p.2).perm, fun k ↦
      xor (baseSign k) (concatSign ![true, false, false, false] ![true, false, false, false] k)⟩

/-- Counterexample to repeating `halfBitflipCT` in `projMinus` on `ctOctet 4`, `IsGardenAlgebra`
failure of `untildedCtOctet`, and sharp `- halfBitflip*` sign recursion repair for `CT` and `CV`. -/
theorem sign_recursion_erratum_and_repair (R : Type*) [Ring R] (i : Fin 4) :
    kronFlatten (projPlus ℤ) (halfBitflipCT ℤ * signDiagMatrix ℤ (cmQuartet 0).sign) +
        kronFlatten (projMinus ℤ) (halfBitflipCT ℤ * signDiagMatrix ℤ (tmQuartet 0).sign) ≠
      signDiagMatrix ℤ (ctOctet 4).sign ∧
      (CharZero R → ¬ IsGardenAlgebra (fun I ↦ signedPermMatrix R (untildedCtOctet I))
        (fun I ↦ (signedPermMatrix R (untildedCtOctet I))ᵀ)) ∧
      (signDiagMatrix R (ctOctet (finProdFinEquiv ((1 : Fin 2), i))).sign =
          bitflipCT R * signDiagMatrix R (ctOctet (finProdFinEquiv ((0 : Fin 2), i))).sign ∧
        bitflipCT R * signDiagMatrix R (ctOctet (finProdFinEquiv ((0 : Fin 2), i))).sign =
          kronFlatten (projPlus R) (halfBitflipCT R * signDiagMatrix R (cmQuartet i).sign) +
            kronFlatten (projMinus R) ((- halfBitflipCT R) * signDiagMatrix R (tmQuartet i).sign)) ∧
      (signDiagMatrix R (cvOctet (finProdFinEquiv ((1 : Fin 2), i))).sign =
          bitflipCV R * signDiagMatrix R (cvOctet (finProdFinEquiv ((0 : Fin 2), i))).sign ∧
        bitflipCV R * signDiagMatrix R (cvOctet (finProdFinEquiv ((0 : Fin 2), i))).sign =
          kronFlatten (projPlus R) (halfBitflipCV R * signDiagMatrix R (cmQuartet i).sign) +
            kronFlatten (projMinus R)
              ((- halfBitflipCV R) * signDiagMatrix R (vmQuartet (![1, 0, 3, 2] i)).sign)) := by
  have hmul_xor (b m : Fin 8 → Bool) :
      signDiagMatrix R m * signDiagMatrix R b = signDiagMatrix R (fun k ↦ xor (b k) (m k)) := by
    rw [signDiagMatrix_def, signDiagMatrix_def, signDiagMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; cases b k <;> cases m k <;> simp
  have hct0 : (ctOctet (finProdFinEquiv ((0 : Fin 2), i))).sign =
      concatSign (cmQuartet i).sign (tmQuartet i).sign := by fin_cases i <;> decide
  have hct1 : (ctOctet (finProdFinEquiv ((1 : Fin 2), i))).sign = fun k ↦
      xor (concatSign (cmQuartet i).sign (tmQuartet i).sign k) (cyclicFourBitSign 5 k) := by
    fin_cases i <;> decide
  have hcv0 : (cvOctet (finProdFinEquiv ((0 : Fin 2), i))).sign =
      concatSign (cmQuartet i).sign (vmQuartet (![1, 0, 3, 2] i)).sign := by fin_cases i <;> decide
  have hcv1 : (cvOctet (finProdFinEquiv ((1 : Fin 2), i))).sign = fun k ↦
      xor (concatSign (cmQuartet i).sign (vmQuartet (![1, 0, 3, 2] i)).sign k)
        (cyclicFourBitSign 3 k) := by fin_cases i <;> decide
  refine ⟨fun h ↦ ?_, fun _ ↦ by rw [isGardenAlgebra_iff_checkGardenFast R]; decide,
    ⟨by rw [hct0, hct1, bitflipCT_def, cyclicFourBitMatrix_def, hmul_xor],
      by rw [hct0, (cyclicFourBitMatrix_and_bitflip_properties R 0).2.2.2.2.2.2.2,
        signDiagMatrix_concatSign, kronFlatten_proj_mul]⟩,
    ⟨by rw [hcv0, hcv1, bitflipCV_def, cyclicFourBitMatrix_def, hmul_xor],
      by rw [hcv0, (cyclicFourBitMatrix_and_bitflip_properties R 0).2.2.2.2.2.2.1,
        signDiagMatrix_concatSign, kronFlatten_proj_mul]⟩⟩
  have hentry := congrFun (congrFun h (finProdFinEquiv ((1 : Fin 2), (0 : Fin 4))))
    (finProdFinEquiv ((1 : Fin 2), (0 : Fin 4)))
  rw [halfBitflipCT_def, Matrix.add_apply, kronFlatten_apply, kronFlatten_apply,
    Matrix.mul_apply, Fin.sum_univ_four] at hentry
  simp only [projPlus_apply, projMinus_apply, signDiagMatrix_apply] at hentry; revert hentry; decide

/-- HYMN chirality dissection for off-shell (`ctOctet`, `cvOctet`, `origOctet`, giving
$\sigma_3 \otimes I_8$) and on-shell (`ccOctet`, `ttOctet`, `tvOctet`, `vvOctet`, giving $I_{16}$)
octets over any ring `R`. -/
theorem hymnMatrix_offShell_and_onShell_octets (R : Type*) [Ring R] :
    (∀ oct ∈ [ctOctet, cvOctet, origOctet],
      hymnMatrix (fun I ↦ signedPermMatrix R (oct I)) (fun I ↦ (signedPermMatrix R (oct I))ᵀ) =
        kronFlatten (realPauli3 R) (1 : Matrix (Fin 8) (Fin 8) R)) ∧
      (∀ oct ∈ [ccOctet, ttOctet, tvOctet, vvOctet],
        hymnMatrix (fun I ↦ signedPermMatrix R (oct I))
          (fun I ↦ (signedPermMatrix R (oct I))ᵀ) = 1) := by
  have hprod (w : Fin 8 → SignedPerm 8) :
      hymnMatrix (fun I ↦ signedPermMatrix R (w I)) (fun I ↦ (signedPermMatrix R (w I))ᵀ) =
        kronFlatten (projPlus R)
          (signedPermMatrix R ((w 7)⁻¹ * w 6 * (w 5)⁻¹ * w 4 * (w 3)⁻¹ * w 2 * (w 1)⁻¹ * w 0)) +
        kronFlatten (projMinus R)
          (signedPermMatrix R (w 7 * (w 6)⁻¹ * w 5 * (w 4)⁻¹ * w 3 * (w 2)⁻¹ * w 1 * (w 0)⁻¹)) := by
    rw [hymnMatrix_def, (by decide : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7])]
    simp only [List.map_cons, List.map_nil]
    change (chiralGamma _ _ * (chiralGamma _ _ * (chiralGamma _ _ * (chiralGamma _ _ *
      (chiralGamma _ _ * (chiralGamma _ _ * (chiralGamma _ _ * (chiralGamma _ _ * 1)))))))) = _
    have assoc8 (a0 a1 a2 a3 a4 a5 a6 a7 : Matrix (Fin 16) (Fin 16) R) :
        a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * a7)))))) =
          ((a0 * a1) * (a2 * a3)) * ((a4 * a5) * (a6 * a7)) := by simp [mul_assoc]
    rw [mul_one, assoc8, chiralGamma_mul_chiralGamma, chiralGamma_mul_chiralGamma,
      chiralGamma_mul_chiralGamma, chiralGamma_mul_chiralGamma, kronFlatten_proj_mul,
      kronFlatten_proj_mul, kronFlatten_proj_mul]
    simp only [signedPermMatrix_transpose, signedPermMatrix_mul, mul_assoc]
  have h16 : kronFlatten (projPlus R) (1 : Matrix (Fin 8) (Fin 8) R) +
      kronFlatten (projMinus R) (-1) = kronFlatten (realPauli3 R) 1 :=
    kronFlatten_ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ by
      rw [Matrix.add_apply, kronFlatten_apply, kronFlatten_apply, kronFlatten_apply]
      fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hoff {w : Fin 8 → SignedPerm 8}
      (h : (w 7)⁻¹ * w 6 * (w 5)⁻¹ * w 4 * (w 3)⁻¹ * w 2 * (w 1)⁻¹ * w 0 = 1 ∧
        w 7 * (w 6)⁻¹ * w 5 * (w 4)⁻¹ * w 3 * (w 2)⁻¹ * w 1 * (w 0)⁻¹ = negOneSignedPerm 8) :
      hymnMatrix (fun I ↦ signedPermMatrix R (w I)) (fun I ↦ (signedPermMatrix R (w I))ᵀ) =
        kronFlatten (realPauli3 R) 1 := by
    rw [hprod, h.1, h.2, signedPermMatrix_one, spm_negOne, h16]
  have hon {w : Fin 8 → SignedPerm 8}
      (h : (w 7)⁻¹ * w 6 * (w 5)⁻¹ * w 4 * (w 3)⁻¹ * w 2 * (w 1)⁻¹ * w 0 = 1 ∧
        w 7 * (w 6)⁻¹ * w 5 * (w 4)⁻¹ * w 3 * (w 2)⁻¹ * w 1 * (w 0)⁻¹ = 1) :
      hymnMatrix (fun I ↦ signedPermMatrix R (w I)) (fun I ↦ (signedPermMatrix R (w I))ᵀ) = 1 := by
    rw [hprod, h.1, h.2, signedPermMatrix_one]
    simpa using (kronFlatten_smul_one (d := 8) (1 : R)).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨hoff (by decide), hoff (by decide), hoff (by decide)⟩,
    ⟨hon (by decide), hon (by decide), hon (by decide), hon (by decide)⟩⟩

/-! ### 5. Digit-Complementarity and BK-Weight Rank-Sum Preservation -/

/-- `complementPerm` is an involution on `Equiv.Perm (Fin d)`. -/
@[simp] theorem complementPerm_complementPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    complementPerm (complementPerm σ) = σ := by ext i; simp

/-- Digit-sum $d + 1$ characterization and constant `bkWeight` sum under `complementPerm`. -/
theorem digit_sum_and_bkWeight_complementPerm {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    ((∀ i : Fin d, ((τ i).val + 1) + ((σ i).val + 1) = d + 1) ↔ τ = complementPerm σ) ∧
      bkWeight (complementPerm σ) + bkWeight σ = (d + 1) * ∑ i : Fin d, d ^ (d - 1 - i.val) := by
  have hd (π ρ : Equiv.Perm (Fin d)) :
      (∀ i : Fin d, ((ρ i).val + 1) + ((π i).val + 1) = d + 1) ↔ ρ = complementPerm π :=
    ⟨fun h ↦ by ext i; have hi := h i; have hlt := (π i).isLt; simp [Fin.val_rev]; omega,
      fun h i ↦ by subst h; have hlt := (π i).isLt; simp [Fin.val_rev]; omega⟩
  refine ⟨hd σ τ, ?_⟩; rw [bkWeight_def, bkWeight_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Nat.add_mul, (hd σ (complementPerm σ)).mpr rfl i]

private lemma baseSum_injective (b : ℕ) : ∀ {m : ℕ},
    Function.Injective (fun f : Fin m → Fin b ↦ ∑ i : Fin m, (f i).val * b ^ (m - 1 - i.val))
  | 0, f, g, _ => funext fun i ↦ i.elim0
  | m + 1, f, g, h => by
    have hsplit (u : Fin (m + 1) → Fin b) : (∑ i : Fin (m + 1), (u i).val * b ^ (m - i.val)) =
        (∑ i : Fin m, (u i.castSucc).val * b ^ (m - 1 - i.val)) * b + (u (Fin.last m)).val := by
      rw [Fin.sum_univ_castSucc, Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (by simp)
      have hi := i.isLt; have hexp : m - i.val = (m - 1 - i.val) + 1 := by omega
      simp only [Fin.val_castSucc, hexp, pow_succ, mul_assoc]
    simp only [Nat.add_sub_cancel, hsplit] at h
    have hfl := (f (Fin.last m)).isLt; have hgl := (g (Fin.last m)).isLt
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hfl
    have hmod : (f (Fin.last m)).val = (g (Fin.last m)).val := by
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hfl, Nat.mod_eq_of_lt hgl] using
        congrArg (· % b) h
    have hdiv := congrArg (· / b) h
    rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hfl, zero_add,
      add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hgl, zero_add] at hdiv
    exact funext fun i ↦ Fin.lastCases (Fin.ext hmod) (congrFun (baseSum_injective b hdiv)) i

/-- `bkWeight` is injective on `Equiv.Perm (Fin d)` and reversed by `complementPerm`. -/
theorem bkWeight_injective_and_lt_complementPerm {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    Function.Injective (bkWeight (d := d)) ∧
      (bkWeight σ < bkWeight τ ↔ bkWeight (complementPerm τ) < bkWeight (complementPerm σ)) := by
  refine ⟨fun π₁ π₂ h ↦ ?_, ?_⟩
  · have hsum (π : Equiv.Perm (Fin d)) : bkWeight π =
        (∑ i : Fin d, (π i).val * d ^ (d - 1 - i.val)) + ∑ i : Fin d, d ^ (d - 1 - i.val) := by
      rw [bkWeight_def, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum π₁, hsum π₂] at h
    ext i; exact congrArg Fin.val (congrFun (baseSum_injective d (Nat.add_right_cancel h)) i)
  · have hσ := (digit_sum_and_bkWeight_complementPerm σ σ).2
    have hτ := (digit_sum_and_bkWeight_complementPerm τ τ).2; omega

/-- Zero-based BK-weight rank of `σ : Equiv.Perm (Fin d)`. -/
@[expose] def bkRank {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℕ :=
  (Finset.univ.filter fun τ : Equiv.Perm (Fin d) ↦ bkWeight τ < bkWeight σ).card

/-- `bkRank` is injective, pairs `σ` and `complementPerm σ` with 1-based rank sum $d! + 1$, and
characterizes 1-based digit sum $d + 1$. -/
theorem bkRank_add_complementPerm_and_iff {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    Function.Injective (bkRank (d := d)) ∧
      (bkRank σ + 1) + (bkRank (complementPerm σ) + 1) = d.factorial + 1 ∧
      ((bkRank σ + 1) + (bkRank τ + 1) = d.factorial + 1 ↔
        ∀ i : Fin d, ((τ i).val + 1) + ((σ i).val + 1) = d + 1) := by
  have hinj_w := (bkWeight_injective_and_lt_complementPerm σ σ).1
  have hinj_r : Function.Injective (bkRank (d := d)) := by
    have hlt {α β : Equiv.Perm (Fin d)} (hαβ : bkWeight α < bkWeight β) : bkRank α < bkRank β :=
      Finset.card_lt_card ⟨fun π hπ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact lt_trans hπ hαβ,
        fun hsub ↦ lt_irrefl _
          (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hαβ⟩))).2⟩
    intro α β hEq; by_contra hne
    exact (lt_trichotomy (bkWeight α) (bkWeight β)).elim (fun h1 ↦ ne_of_lt (hlt h1) hEq)
      (Or.elim · (fun h2 ↦ hne (hinj_w h2)) fun h3 ↦ ne_of_gt (hlt h3) hEq)
  have hadd (π : Equiv.Perm (Fin d)) :
      (bkRank π + 1) + (bkRank (complementPerm π) + 1) = d.factorial + 1 := by
    let G := Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ bkWeight π < bkWeight ρ
    have hG : (Finset.univ.filter fun ρ ↦ bkWeight ρ < bkWeight (complementPerm π)) =
        G.image complementPerm := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, G]
      refine ⟨fun h ↦ ⟨complementPerm ρ, ?_, complementPerm_complementPerm ρ⟩, ?_⟩
      · rwa [(bkWeight_injective_and_lt_complementPerm π (complementPerm ρ)).2,
          complementPerm_complementPerm]
      · rintro ⟨η, hη, rfl⟩; rwa [← (bkWeight_injective_and_lt_complementPerm π η).2]
    have hGcard : bkRank (complementPerm π) = G.card := by
      dsimp [bkRank]; rw [hG, Finset.card_image_of_injective _
        (Function.Involutive.injective complementPerm_complementPerm)]
    have hnot : (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ ¬ bkWeight ρ < bkWeight π) =
        insert π G := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, G]
      exact ⟨fun h ↦ (eq_or_lt_of_le (not_lt.mp h)).imp (fun heq ↦ (hinj_w heq).symm) id,
        by rintro (rfl | h) <;> omega⟩
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun ρ : Equiv.Perm (Fin d) ↦ bkWeight ρ < bkWeight π)
    rw [hnot, Finset.card_insert_of_notMem (by simp [G]), Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin] at hc
    rw [hGcard]; change (bkRank π + 1) + (G.card + 1) = d.factorial + 1; dsimp [bkRank]; omega
  refine ⟨hinj_r, hadd σ, ?_⟩; rw [(digit_sum_and_bkWeight_complementPerm σ τ).1]
  exact ⟨fun h ↦ hinj_r (by have hc := hadd σ; omega), fun h ↦ h ▸ hadd σ⟩

/-- Digit complementarity swaps `concatPermDiag` and `concatPermOffDiag`, and `recursivePermOctet`
preserves index-reversing digit complementarity and rank sum $(2d)! + 1$. -/
theorem complementPerm_concatPerm_and_recursivePermOctet {d m : ℕ} (σ τ : Equiv.Perm (Fin d))
    {p1 p2 : Fin m → Equiv.Perm (Fin d)}
    (hp1 : ∀ i : Fin m, p1 i.rev = complementPerm (p1 i))
    (hp2 : ∀ i : Fin m, p2 i.rev = complementPerm (p2 i)) (I : Fin (2 * m)) :
    complementPerm (concatPermDiag σ τ) =
        concatPermOffDiag (complementPerm σ) (complementPerm τ) ∧
      complementPerm (concatPermOffDiag σ τ) =
        concatPermDiag (complementPerm σ) (complementPerm τ) ∧
      recursivePermOctet p1 p2 I.rev = complementPerm (recursivePermOctet p1 p2 I) ∧
      (bkRank (recursivePermOctet p1 p2 I) + 1) +
        (bkRank (recursivePermOctet p1 p2 I.rev) + 1) = (2 * d).factorial + 1 := by
  have hrev {n : ℕ} (a : Fin 2) (k : Fin n) :
      (finProdFinEquiv (a, k)).rev = finProdFinEquiv (Equiv.swap 0 1 a, k.rev) := by
    ext; have hk := k.isLt; fin_cases a <;> simp [finProdFinEquiv, Fin.val_rev] <;> omega
  have h1 (α β : Equiv.Perm (Fin d)) : complementPerm (concatPermDiag α β) =
      concatPermOffDiag (complementPerm α) (complementPerm β) := by
    ext x; obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective x; fin_cases a <;> simp [hrev]
  have h2 (α β : Equiv.Perm (Fin d)) : complementPerm (concatPermOffDiag α β) =
      concatPermDiag (complementPerm α) (complementPerm β) := by
    simpa using congrArg complementPerm (h1 (complementPerm α) (complementPerm β)).symm
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective I
  let π := recursivePermOctet p1 p2 (finProdFinEquiv (a, i))
  have heq : recursivePermOctet p1 p2 (finProdFinEquiv (a, i)).rev = complementPerm π := by
    dsimp [π]; rw [hrev]; fin_cases a <;> simp [recursivePermOctet, hp1, hp2, h1, h2]
  exact ⟨h1 σ τ, h2 σ τ, heq, heq ▸ (bkRank_add_complementPerm_and_iff π π).2.1⟩

/-- All six $\mathcal{N}=1$ quartets and all seven $\mathcal{N}=2$ octets pair index `i` with
`i.rev` under `complementPerm`, and `vm3Quartet` has 1-based BK-weight ranks `1, 8, 17, 24`. -/
theorem n1_and_n2_rev_eq_complementPerm_and_vm3_ranks :
    (∀ k : Fin 6, ∀ i : Fin 4,
      (n1QuartetFamily k i.rev).perm = complementPerm (n1QuartetFamily k i).perm) ∧
      (∀ oct ∈ [ccOctet, cvOctet, ctOctet, origOctet, ttOctet, vvOctet, tvOctet],
        ∀ I : Fin 8, (oct I.rev).perm = complementPerm (oct I).perm) ∧
      bkRank (vm3Quartet 0).perm + 1 = 1 ∧ bkRank (vm3Quartet 1).perm + 1 = 8 ∧
      bkRank (vm3Quartet 2).perm + 1 = 17 ∧ bkRank (vm3Quartet 3).perm + 1 = 24 := by
  have hrev8 {oct : Fin 8 → SignedPerm 8}
      (h : ∀ I j : Fin 8, ((oct I.rev).perm j).val = ((oct I).perm j).rev.val) (I : Fin 8) :
      (oct I.rev).perm = complementPerm (oct I).perm :=
    Equiv.ext fun j ↦ Fin.ext (by rw [complementPerm_apply]; exact h I j)
  refine ⟨fun k i ↦ ?_, ?_, by simp only [bkRank, bkWeight_def]; decide⟩
  · ext j; rw [complementPerm_apply]; revert k i j; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hrev8 (by decide), hrev8 (by decide), hrev8 (by decide), hrev8 (by decide),
      hrev8 (by decide), hrev8 (by decide), hrev8 (by decide)⟩

end Papers.arxiv_2304_09830

