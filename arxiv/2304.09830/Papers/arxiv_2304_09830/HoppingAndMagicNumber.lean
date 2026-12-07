module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksander J. Cianciara, Zachary Coleman,
   S. James Gates, Youngik Tom Lee, Ziyang Zhang, "$\cal N$=2 SUSY and the
   Hexipentisteriruncicantitruncated 7-Simplex", arXiv:2304.09830 (v2),
   https://arxiv.org/abs/2304.09830v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2304_09830.SupermultipletDefs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Papers.arxiv_2304_09830.RecursiveConstruction
import all Papers.arxiv_2304_09830.SupermultipletDefs

/-!
# Hopping Operators, Coset Partitions, the $\mathcal{R}_{16}$ No-Go Theorem, and the Magic Number

Formalizes Section 3 and Table 6 of `arXiv:2304.09830v2` under standard Lean axioms:
- Coxeter $BC(d)$ cardinality, `bkWeight_injective`, unique lightest weights, hopper/jumper
  identities, universal holoraumy commutators (repaired factor `4`), and `ℤ`/`ℂ` counterexamples.
- `ranaSubgroupMulEquiv`, 3-fold Kronecker matrices in $S_8$, coset realizations and Garden algebras
  of $\mathcal{R}_4$, $\mathcal{R}_8$, its conjugates, and all their left/right cosets,
  non-normality ($n \ge 3$), and `rana16_no_gardenAlgebra`.
- Average Bruhat distance, unconditional magic number $2^{2n-2}(2^n - 1)$ (`12, 112, 960`), and
  Hamming coset sum $2^n(2^n - 1)$ (`56 ≠ 112` at $n = 3$).
-/

public section

namespace Papers.arxiv_2304_09830

open scoped Matrix Kronecker

/-! ### 1. Coxeter $BC(d)$ Cardinality, `bkWeight` Injectivity, and Lightest Weight -/

/-- The Coxeter group `SignedPerm d` of signed permutations has cardinality `2 ^ d * d!`. -/
theorem signedPerm_card (d : ℕ) : Fintype.card (SignedPerm d) = 2 ^ d * d.factorial :=
  SignedPerm.card_eq d
/-- Forgetting coordinate signs maps `SignedPerm d` surjectively onto `Equiv.Perm (Fin d)`. -/
theorem signedPerm_permHom_surjective (d : ℕ) : Function.Surjective (SignedPerm.permHom d) :=
  fun σ ↦ ⟨⟨σ, fun _ ↦ false⟩, rfl⟩

private lemma baseDigitSum_injective {d : ℕ} (hd : 0 < d) :
    ∀ {m : ℕ} {f g : Fin m → ℕ}, (∀ i, f i < d) → (∀ i, g i < d) →
      (∑ i : Fin m, f i * d ^ i.val) = (∑ i : Fin m, g i * d ^ i.val) → f = g
  | 0, _, _, _, _, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, f, g, hf, hg, hsum => by
    have hsp : ∀ h : Fin (m + 1) → ℕ, ∑ i : Fin (m + 1), h i * d ^ i.val =
        h 0 + d * ∑ j : Fin m, h j.succ * d ^ j.val := fun h ↦ by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      exact congrArg (h 0 + ·)
        (Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_succ, pow_succ]; ring)
    rw [hsp f, hsp g] at hsum
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % d) hsum
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hmod
    have hsucc := baseDigitSum_injective hd (fun j ↦ hf j.succ) (fun j ↦ hg j.succ)
      (Nat.eq_of_mul_eq_mul_left hd (by omega))
    exact funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hsucc j) i

/-- The base-`d` BK-weight map `bkWeight` on `Equiv.Perm (Fin d)` is injective for every `d`. -/
theorem bkWeight_injective (d : ℕ) : Function.Injective (bkWeight (d := d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact fun σ τ _ ↦ Subsingleton.elim σ τ
  · intro σ τ h; rw [bkWeight_def, bkWeight_def] at h
    have hexp : ∀ π : Equiv.Perm (Fin d), (∑ i : Fin d, ((π i).val + 1) * d ^ (d - 1 - i.val)) =
        (∑ j : Fin d, (π j.rev).val * d ^ j.val) + ∑ i : Fin d, d ^ (d - 1 - i.val) := fun π ↦ by
      rw [show (∑ i : Fin d, ((π i).val + 1) * d ^ (d - 1 - i.val)) =
          (∑ i : Fin d, (π i).val * d ^ (d - 1 - i.val)) + ∑ i : Fin d, d ^ (d - 1 - i.val) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      congr 1; refine (Equiv.sum_comp Fin.revPerm _).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [Fin.revPerm_apply]
      rw [show d - 1 - j.rev.val = j.val by simp only [Fin.val_rev]; omega]
    rw [hexp σ, hexp τ] at h
    have hfun := baseDigitSum_injective hd (fun j ↦ (σ j.rev).isLt) (fun j ↦ (τ j.rev).isLt)
      (Nat.add_right_cancel h)
    ext i; simpa only [Fin.rev_rev] using congrFun hfun i.rev
/-- Every nonempty `S : Finset (Equiv.Perm (Fin d))` has a unique lightest-weight element. -/
theorem existsUnique_lightest_bkWeight {d : ℕ} {S : Finset (Equiv.Perm (Fin d))}
    (hS : S.Nonempty) :
    ∃! p1 : Equiv.Perm (Fin d), p1 ∈ S ∧ ∀ p ∈ S, bkWeight p1 ≤ bkWeight p := by
  obtain ⟨p1, hp1S, hmin⟩ := Finset.exists_min_image S bkWeight hS
  exact ⟨p1, ⟨hp1S, hmin⟩, fun p2 ⟨hp2S, hmin2⟩ ↦
    bkWeight_injective d (le_antisymm (hmin2 p1 hp1S) (hmin p2 hp2S))⟩
private lemma perm_eq_of_val {d : ℕ} {σ τ : Equiv.Perm (Fin d)}
    (h : ∀ i : Fin d, (σ i).val = (τ i).val) : σ = τ := by ext i; exact h i
/-- Cycle decompositions of the four Vierergruppe elements `xorPerm 0..3` in $S_4$. -/
theorem xorPerm_two_eq_swaps :
    xorPerm (n := 2) 0 = 1 ∧ xorPerm (n := 2) 1 = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    xorPerm (n := 2) 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∧
    xorPerm (n := 2) 3 = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  refine ⟨perm_eq_of_val ?_, perm_eq_of_val ?_, perm_eq_of_val ?_, perm_eq_of_val ?_⟩ <;>
    (intro i; rw [xorPerm_apply_val]; revert i; decide)
/-- Strict `bkWeight` ordering on the four elements `xorPerm 0..3` of `ranaSubgroup 2`. -/
theorem bkWeight_xorPerm_two_strictMono :
    bkWeight (xorPerm (n := 2) 0) < bkWeight (xorPerm (n := 2) 1) ∧
    bkWeight (xorPerm (n := 2) 1) < bkWeight (xorPerm (n := 2) 2) ∧
    bkWeight (xorPerm (n := 2) 2) < bkWeight (xorPerm (n := 2) 3) := by
  simp only [bkWeight_def, xorPerm_apply_val]; decide

/-! ### 2. Hopping Operators, Jumpers, and Holoraumy Commutators -/

/-- Left-multiplying `p1` by `leftHopper p1 pA` recovers `pA`. -/
theorem leftHopper_mul_cancel {d : ℕ} (p1 pA : Equiv.Perm (Fin d)) :
    leftHopper p1 pA * p1 = pA := by simp
/-- Right-multiplying `p1` by `rightHopper p1 pA` recovers `pA`. -/
theorem mul_rightHopper_cancel {d : ℕ} (p1 pA : Equiv.Perm (Fin d)) :
    p1 * rightHopper p1 pA = pA := by simp
/-- Left-multiplying `pB` by `leftJumper pA pB` jumps `pB` to `pA`. -/
theorem leftJumper_mul_cancel {d : ℕ} (pA pB : Equiv.Perm (Fin d)) :
    leftJumper pA pB * pB = pA := by simp
/-- Right-multiplying `pB` by `rightJumper pB pA` jumps `pB` to `pA`. -/
theorem mul_rightJumper_cancel {d : ℕ} (pB pA : Equiv.Perm (Fin d)) :
    pB * rightJumper pB pA = pA := by simp
/-- Specializing `leftJumper` and `rightJumper` to `p1` yields `leftHopper` and `rightHopper`. -/
theorem jumper_eq_hopper {d : ℕ} (p1 pA : Equiv.Perm (Fin d)) :
    leftJumper pA p1 = leftHopper p1 pA ∧ rightJumper p1 pA = rightHopper p1 pA := by simp
/-- Decompositions of `bosonicHoloraumy` and `fermionicHoloraumy` into signed jumpers. -/
theorem holoraumy_eq_sub_signedJumper {d N : ℕ} {R : Type*} [Ring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) (A B : Fin N) :
    bosonicHoloraumy L Rm A B = signedLeftJumper (L A) (Rm B) - signedLeftJumper (L B) (Rm A) ∧
    fermionicHoloraumy L Rm A B =
      signedRightJumper (Rm A) (L B) - signedRightJumper (Rm B) (L A) := by simp
/-- Symmetry of the Garden algebra relations under swapping `L` and `Rm`. -/
theorem IsGardenAlgebra.symm {d N : ℕ} {R : Type*} [Semiring R]
    {L Rm : Fin N → Matrix (Fin d) (Fin d) R} (hG : IsGardenAlgebra L Rm) :
    IsGardenAlgebra Rm L := by
  rw [isGardenAlgebra_iff] at hG ⊢; exact fun I J ↦ ⟨(hG I J).2, (hG I J).1⟩
private lemma garden_two_one {d : ℕ} {R : Type*} [Ring R] (P : Prop) [Decidable P] :
    (if P then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) = if P then (1 + 1) else 0 := by
  split_ifs <;> [rw [← one_add_one_eq_two, add_smul, one_smul]; simp]
private lemma garden_lr_swap {d N : ℕ} {R : Type*} [Ring R]
    {L Rm : Fin N → Matrix (Fin d) (Fin d) R} (hG : IsGardenAlgebra L Rm) (I J : Fin N) :
    L I * Rm J = (if I = J then (1 + 1 : Matrix (Fin d) (Fin d) R) else 0) - L J * Rm I := by
  have h := ((isGardenAlgebra_iff L Rm).mp hG I J).1; rw [garden_two_one] at h
  exact eq_sub_of_add_eq h
private lemma lr_comm_identity {d N : ℕ} {R : Type*} [Ring R]
    {L Rm : Fin N → Matrix (Fin d) (Fin d) R} (hG : IsGardenAlgebra L Rm) (I J K L' : Fin N) :
    (L I * Rm J) * (L K * Rm L') - (L K * Rm L') * (L I * Rm J) =
      (if J = K then L I * Rm L' + L I * Rm L' else 0) -
      (if I = L' then L K * Rm J + L K * Rm J else 0) +
      (if I = K then L L' * Rm J + L L' * Rm J else 0) +
      (if J = L' then L K * Rm I + L K * Rm I else 0) -
      (if I = K then (if J = L' then (1 + 1 + 1 + 1 : Matrix (Fin d) (Fin d) R) else 0)
        else 0) := by
  rw [show (L I * Rm J) * (L K * Rm L') = L I * (Rm J * L K) * Rm L' by simp only [mul_assoc],
    garden_lr_swap hG.symm J K,
    show L I * ((if J = K then (1 + 1) else 0) - Rm K * L J) * Rm L' =
      (if J = K then L I * Rm L' + L I * Rm L' else 0) - (L I * Rm K) * (L J * Rm L') by
      split_ifs <;> noncomm_ring,
    garden_lr_swap hG I K, garden_lr_swap hG J L',
    show ((if I = K then (1 + 1) else 0) - L K * Rm I) *
        ((if J = L' then (1 + 1) else 0) - L L' * Rm J) =
      (if I = K then (if J = L' then (1 + 1 + 1 + 1 : Matrix (Fin d) (Fin d) R) else 0) else 0) -
      (if I = K then L L' * Rm J + L L' * Rm J else 0) -
      (if J = L' then L K * Rm I + L K * Rm I else 0) + L K * (Rm I * L L') * Rm J by
      by_cases hik : I = K <;> by_cases hjl : J = L' <;>
        simp only [hik, hjl, ↓reduceIte] <;> noncomm_ring,
    garden_lr_swap hG.symm I L',
    show L K * ((if I = L' then (1 + 1) else 0) - Rm L' * L I) * Rm J =
      (if I = L' then L K * Rm J + L K * Rm J else 0) - (L K * Rm L') * (L I * Rm J) by
      split_ifs <;> noncomm_ring]
  abel
/-- Universal `bosonicHoloraumy` commutator for any Garden algebra (repaired factor `4`). -/
theorem bosonicHoloraumy_comm {d N : ℕ} {R : Type*} [Ring R]
    {L Rm : Fin N → Matrix (Fin d) (Fin d) R} (hG : IsGardenAlgebra L Rm) (I J K L' : Fin N) :
    matrixComm (bosonicHoloraumy L Rm I J) (bosonicHoloraumy L Rm K L') =
      (if I = L' then (4 : R) else 0) • bosonicHoloraumy L Rm J K -
      (if I = K then (4 : R) else 0) • bosonicHoloraumy L Rm J L' +
      (if J = K then (4 : R) else 0) • bosonicHoloraumy L Rm I L' -
      (if J = L' then (4 : R) else 0) • bosonicHoloraumy L Rm I K := by
  have hB : ∀ A B : Fin N, bosonicHoloraumy L Rm A B =
      (L A * Rm B + L A * Rm B) - (if A = B then (1 + 1) else 0) := fun A B ↦ by
    rw [bosonicHoloraumy_apply_eq, garden_lr_swap hG B A]
    by_cases hAB : A = B <;> simp only [hAB, eq_comm (a := B), ↓reduceIte] <;> abel
  have hfour (P : Prop) [Decidable P] (X : Matrix (Fin d) (Fin d) R) :
      (if P then (4 : R) else 0) • X = if P then X + X + X + X else 0 := by
    split_ifs <;>
      [rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]; simp]
  rw [matrixComm_apply_eq, hB I J, hB K L',
    show ((L I * Rm J + L I * Rm J - if I = J then 1 + 1 else 0) *
        (L K * Rm L' + L K * Rm L' - if K = L' then 1 + 1 else 0)) -
      ((L K * Rm L' + L K * Rm L' - if K = L' then 1 + 1 else 0) *
        (L I * Rm J + L I * Rm J - if I = J then 1 + 1 else 0)) =
      (4 : ℕ) • ((L I * Rm J) * (L K * Rm L') - (L K * Rm L') * (L I * Rm J)) by
      by_cases hij : I = J <;> by_cases hkl : K = L' <;>
        simp only [hij, hkl, ↓reduceIte] <;> noncomm_ring,
    lr_comm_identity hG I J K L', hfour, hfour, hfour, hfour, hB J K, hB J L', hB I L', hB I K]
  have hswap : ∀ A B : Fin N, L B * Rm A + L B * Rm A =
      (if A = B then (1 + 1 + 1 + 1 : Matrix (Fin d) (Fin d) R) else 0) -
        (L A * Rm B + L A * Rm B) := fun A B ↦ by
    rw [garden_lr_swap hG B A]
    by_cases hAB : A = B <;> simp only [hAB, eq_comm (a := B), ↓reduceIte] <;> abel
  rw [hswap J K, hswap J L', hswap I K]; split_ifs <;> subst_vars <;> abel
/-- Universal `fermionicHoloraumy` commutator for any Garden algebra (repaired factor `4`). -/
theorem fermionicHoloraumy_comm {d N : ℕ} {R : Type*} [Ring R]
    {L Rm : Fin N → Matrix (Fin d) (Fin d) R} (hG : IsGardenAlgebra L Rm) (I J K L' : Fin N) :
    matrixComm (fermionicHoloraumy L Rm I J) (fermionicHoloraumy L Rm K L') =
      (if I = L' then (4 : R) else 0) • fermionicHoloraumy L Rm J K -
      (if I = K then (4 : R) else 0) • fermionicHoloraumy L Rm J L' +
      (if J = K then (4 : R) else 0) • fermionicHoloraumy L Rm I L' -
      (if J = L' then (4 : R) else 0) • fermionicHoloraumy L Rm I K := by
  have hf : ∀ A B, fermionicHoloraumy L Rm A B = bosonicHoloraumy Rm L A B := fun _ _ ↦ by simp
  simpa only [hf] using bosonicHoloraumy_comm hG.symm I J K L'
private lemma map_signedPermMatrix {d : ℕ} {R : Type*} [Ring R] (w : SignedPerm d) :
    (Int.castRingHom R).mapMatrix (signedPermMatrix ℤ w) = signedPermMatrix R w := by
  ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, signedPermMatrix_apply]
  split_ifs <;> simp
private lemma map_signedPermMatrix_transpose {d : ℕ} {R : Type*} [Ring R] (w : SignedPerm d) :
    (Int.castRingHom R).mapMatrix (signedPermMatrix ℤ w)ᵀ = (signedPermMatrix R w)ᵀ := by
  ext i j; simp [← map_signedPermMatrix (R := R) w]
private lemma ne_of_mapMatrix_int {R : Type*} [Ring R] [CharZero R]
    (X Y : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) (hij : X i j ≠ Y i j)
    (h : (Int.castRingHom R).mapMatrix X = (Int.castRingHom R).mapMatrix Y) : False :=
  hij <| Int.cast_injective <| by
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] using
      congrArg (fun M ↦ M i j) h
/-- `cmQuartet` with $R_I = L_I^T$ satisfies `IsGardenAlgebra` over every ring `R`. -/
theorem cmQuartet_isGardenAlgebra (R : Type*) [Ring R] :
    IsGardenAlgebra (fun I ↦ signedPermMatrix R (cmQuartet I))
      (fun I ↦ (signedPermMatrix R (cmQuartet I))ᵀ) := by
  have hint : IsGardenAlgebra (fun I ↦ signedPermMatrix ℤ (cmQuartet I))
      (fun I ↦ (signedPermMatrix ℤ (cmQuartet I))ᵀ) := by
    rw [isGardenAlgebra_iff]; intro I J; constructor <;> ext i j <;>
      fin_cases I <;> fin_cases J <;> fin_cases i <;> fin_cases j <;> decide
  rw [isGardenAlgebra_iff] at hint ⊢; intro I J; obtain ⟨h1, h2⟩ := hint I J
  rw [garden_two_one] at h1 h2
  let hm : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) R := (Int.castRingHom R).mapMatrix
  refine ⟨?_, ?_⟩ <;> [have h' := congrArg hm h1; have h' := congrArg hm h2] <;>
    (rw [map_add, map_mul, map_mul, map_signedPermMatrix, map_signedPermMatrix,
      map_signedPermMatrix_transpose, map_signedPermMatrix_transpose] at h'
     rw [garden_two_one]; split_ifs at h' ⊢ <;> simpa [map_add, map_one] using h')
/-- Counterexample on `cmQuartet` over any `CharZero` ring disproving holoraumy coefficient `2`. -/
theorem holoraumy_comm_ne_two_smul (R : Type*) [Ring R] [CharZero R] :
    let L := fun I ↦ signedPermMatrix R (cmQuartet I); let Rm := fun I ↦ (L I)ᵀ
    matrixComm (bosonicHoloraumy L Rm 0 1) (bosonicHoloraumy L Rm 1 2) ≠
      (2 : R) • bosonicHoloraumy L Rm 0 2 ∧
    matrixComm (fermionicHoloraumy L Rm 0 1) (fermionicHoloraumy L Rm 1 2) ≠
      (2 : R) • fermionicHoloraumy L Rm 0 2 := by
  intro L Rm
  let Lz := fun I ↦ signedPermMatrix ℤ (cmQuartet I); let Rmz := fun I ↦ (Lz I)ᵀ
  let hm : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) R := (Int.castRingHom R).mapMatrix
  have hB (A B) : hm (bosonicHoloraumy Lz Rmz A B) = bosonicHoloraumy L Rm A B := by
    rw [bosonicHoloraumy_apply_eq, bosonicHoloraumy_apply_eq, map_sub, map_mul, map_mul,
      map_signedPermMatrix, map_signedPermMatrix, map_signedPermMatrix_transpose,
      map_signedPermMatrix_transpose]
  have hF (A B) : hm (fermionicHoloraumy Lz Rmz A B) = fermionicHoloraumy L Rm A B := by
    rw [fermionicHoloraumy_apply_eq, fermionicHoloraumy_apply_eq, map_sub, map_mul, map_mul,
      map_signedPermMatrix, map_signedPermMatrix, map_signedPermMatrix_transpose,
      map_signedPermMatrix_transpose]
  refine ⟨fun h ↦ ne_of_mapMatrix_int (R := R)
      (matrixComm (bosonicHoloraumy Lz Rmz 0 1) (bosonicHoloraumy Lz Rmz 1 2))
      ((2 : ℤ) • bosonicHoloraumy Lz Rmz 0 2) 0 3 (by decide) ?_,
    fun h ↦ ne_of_mapMatrix_int (R := R)
      (matrixComm (fermionicHoloraumy Lz Rmz 0 1) (fermionicHoloraumy Lz Rmz 1 2))
      ((2 : ℤ) • fermionicHoloraumy Lz Rmz 0 2) 0 2 (by decide) ?_⟩
  · rw [matrixComm_apply_eq, map_sub, map_mul, map_mul, hB, hB, ← matrixComm_apply_eq, h,
      two_smul, two_smul, map_add, hB]
  · rw [matrixComm_apply_eq, map_sub, map_mul, map_mul, hF, hF, ← matrixComm_apply_eq, h,
      two_smul, two_smul, map_add, hF]
/-- Explicit `ℤ` and `ℂ` Garden-algebra witnesses disproving coefficient `2` for holoraumy. -/
theorem holoraumy_comm_ne_two_smul_int_and_complex :
    (∃ L Rm : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ, IsGardenAlgebra L Rm ∧
      matrixComm (bosonicHoloraumy L Rm 0 1) (bosonicHoloraumy L Rm 1 2) ≠
        (2 : ℤ) • bosonicHoloraumy L Rm 0 2 ∧
      matrixComm (fermionicHoloraumy L Rm 0 1) (fermionicHoloraumy L Rm 1 2) ≠
        (2 : ℤ) • fermionicHoloraumy L Rm 0 2) ∧
    (∃ L Rm : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, IsGardenAlgebra L Rm ∧
      matrixComm (bosonicHoloraumy L Rm 0 1) (bosonicHoloraumy L Rm 1 2) ≠
        (2 : ℂ) • bosonicHoloraumy L Rm 0 2 ∧
      matrixComm (fermionicHoloraumy L Rm 0 1) (fermionicHoloraumy L Rm 1 2) ≠
        (2 : ℂ) • fermionicHoloraumy L Rm 0 2) :=
  ⟨⟨_, _, cmQuartet_isGardenAlgebra ℤ, holoraumy_comm_ne_two_smul ℤ⟩,
   ⟨_, _, cmQuartet_isGardenAlgebra ℂ, holoraumy_comm_ne_two_smul ℂ⟩⟩

/-! ### 3. Rana Subgroup Structure, Coset Partitions, and the $\mathcal{R}_{16}$ No-Go Theorem -/

/-- Bitwise XOR translation `xorPerm` on `Fin (2 ^ n)` is injective. -/
theorem xorPerm_injective (n : ℕ) : Function.Injective (xorPerm (n := n)) := fun u v huv ↦ by
  have h0 := congrArg (fun σ : Equiv.Perm (Fin (2 ^ n)) ↦ (σ ⟨0, Nat.two_pow_pos n⟩).val) huv
  simp only [xorPerm_apply_val, Nat.zero_xor] at h0; exact Fin.ext h0
/-- The Rana subgroup `ranaSubgroup n` has cardinality `2 ^ n`. -/
theorem ranaSubgroup_card (n : ℕ) : Fintype.card (ranaSubgroup n) = 2 ^ n := by
  rw [Fintype.card_of_subtype (Finset.univ.image (xorPerm (n := n)))
    fun σ ↦ by simp [mem_ranaSubgroup_iff],
    Finset.card_image_of_injective _ (xorPerm_injective n), Finset.card_fin]
/-- Every element of `ranaSubgroup n` squares to the identity. -/
theorem ranaSubgroup_mul_self {n : ℕ} {g : Equiv.Perm (Fin (2 ^ n))}
    (hg : g ∈ ranaSubgroup n) : g * g = 1 := by
  obtain ⟨v, rfl⟩ := (mem_ranaSubgroup_iff g).mp hg; exact xorPerm_self_mul v
private def ranaToZModHom (n : ℕ) : ranaSubgroup n →* (Fin n → Multiplicative (ZMod 2)) where
  toFun g k :=
    Multiplicative.ofAdd (if (g.1 ⟨0, Nat.two_pow_pos n⟩).val.testBit k.val then 1 else 0)
  map_one' := by ext k; simp
  map_mul' g h := by
    obtain ⟨u, hu⟩ := (mem_ranaSubgroup_iff g.1).mp g.2
    obtain ⟨v, hv⟩ := (mem_ranaSubgroup_iff h.1).mp h.2; ext k
    have hg0 : (g.1 ⟨0, Nat.two_pow_pos n⟩).val = u.val := by rw [← hu]; simp
    have hh0 : (h.1 ⟨0, Nat.two_pow_pos n⟩).val = v.val := by rw [← hv]; simp
    have hgh0 : ((g * h).1 ⟨0, Nat.two_pow_pos n⟩).val = v.val ^^^ u.val := by
      change ((g.1 * h.1) ⟨0, Nat.two_pow_pos n⟩).val = _; rw [← hu, ← hv, xorPerm_mul]; simp
    simp only [Pi.mul_apply, hg0, hh0, hgh0, Nat.testBit_xor, ← ofAdd_add]
    congr 1; cases u.val.testBit k.val <;> cases v.val.testBit k.val <;> decide
private lemma ranaToZModHom_bijective (n : ℕ) : Function.Bijective (ranaToZModHom n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun g h heq ↦ ?_, by rw [ranaSubgroup_card]; simp [ZMod.card]⟩
  obtain ⟨u, hu⟩ := (mem_ranaSubgroup_iff g.1).mp g.2
  obtain ⟨v, hv⟩ := (mem_ranaSubgroup_iff h.1).mp h.2
  have huv : u = v := Fin.ext <| Nat.eq_of_testBit_eq fun i ↦ by
    by_cases hi : i < n
    · have hik := congrFun heq ⟨i, hi⟩
      simp only [ranaToZModHom, MonoidHom.coe_mk, OneHom.coe_mk, ← hu, ← hv,
        xorPerm_apply_val, Nat.zero_xor, EmbeddingLike.apply_eq_iff_eq] at hik
      cases hu_b : u.val.testBit i <;> cases hv_b : v.val.testBit i <;> simp [hu_b, hv_b] at hik ⊢
    · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le u.isLt hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt hle)]
  ext i; rw [← hu, ← hv, huv]
/-- Canonical group isomorphism `(Fin n → Multiplicative (ZMod 2)) ≃* ranaSubgroup n`. -/
noncomputable def ranaSubgroupMulEquiv (n : ℕ) :
    (Fin n → Multiplicative (ZMod 2)) ≃* ranaSubgroup n :=
  (MulEquiv.ofBijective (ranaToZModHom n) (ranaToZModHom_bijective n)).symm
/-- Klein four-group instance on the Vierergruppe `ranaSubgroup 2`. -/
instance instIsKleinFourRanaSubgroupTwo : IsKleinFour (ranaSubgroup 2) where
  card_four := by rw [Nat.card_eq_fintype_card, ranaSubgroup_card]; norm_num
  exponent_two := by
    have hnt : Nontrivial (ranaSubgroup 2) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [ranaSubgroup_card]; omega)
    rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
    exact fun g hg ↦
      orderOf_eq_prime ((pow_two g).trans (Subtype.ext (ranaSubgroup_mul_self g.2))) hg
/-- Klein's Vierergruppe `ranaSubgroup 2` is a normal subgroup of `Equiv.Perm (Fin 4)`. -/
theorem ranaSubgroup_two_normal : (ranaSubgroup 2).Normal := ⟨fun x hx g ↦ by
  obtain ⟨v, rfl⟩ := (mem_ranaSubgroup_iff x).mp hx; clear hx; rw [mem_ranaSubgroup_iff]
  let idx : Fin 4 := ⟨(g⁻¹ 0).val ^^^ v.val, Nat.xor_lt_two_pow (g⁻¹ 0).isLt v.isLt⟩
  refine ⟨g idx, perm_eq_of_val fun k ↦ ?_⟩
  have hvk : xorPerm (n := 2) v (g⁻¹ k) =
      ⟨(g⁻¹ k).val ^^^ v.val, Nat.xor_lt_two_pow (g⁻¹ k).isLt v.isLt⟩ :=
    Fin.ext (xorPerm_apply_val v (g⁻¹ k))
  simp only [Equiv.Perm.mul_apply, xorPerm_apply_val, hvk, idx]
  clear hvk idx; revert v g k; decide⟩
private lemma bitPauli_apply {R : Type*} [Ring R] (b : Bool) (a c : Fin 2) :
    (if b then realPauli1 R else 1) a c =
      if ((c.val == 1) == xor (a.val == 1) b) then 1 else 0 := by
  cases b <;> fin_cases a <;> fin_cases c <;> simp [realPauli1_apply]
/-- Each permutation matrix `(xorPerm v).permMatrix R` in `ranaSubgroup 3` (`v : Fin 8`) is the
flattened 3-fold Kronecker product of `realPauli1 R` and `1` dictated by the bits of `v`. -/
theorem xorPerm_three_permMatrix_eq_kronFlatten (R : Type*) [Ring R] (v : Fin 8) :
    (xorPerm (n := 3) v).permMatrix R =
      kronFlatten (if v.val.testBit 2 then realPauli1 R else 1)
        (kronFlatten (if v.val.testBit 1 then realPauli1 R else 1)
          (if v.val.testBit 0 then realPauli1 R else 1)) := by
  ext i j
  obtain ⟨⟨i₂, i'⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 4)).surjective i
  obtain ⟨⟨i₁, i₀⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective i'
  obtain ⟨⟨j₂, j'⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 4)).surjective j
  obtain ⟨⟨j₁, j₀⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective j'
  simp only [kronFlatten_apply, bitPauli_apply]
  change (xorPerm (n := 3) v).toPEquiv.toMatrix _ _ = _
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj,
    Fin.ext_iff, xorPerm_apply_val]
  have hmul : ∀ b₂ b₁ b₀ : Bool, (if b₂ then (1 : R) else 0) *
      ((if b₁ then (1 : R) else 0) * (if b₀ then (1 : R) else 0)) =
      if (b₂ && b₁ && b₀) then 1 else 0 := by intros; split_ifs <;> simp_all
  rw [hmul]; congr 1; exact propext (by revert v i₂ i₁ i₀ j₂ j₁ j₀; decide)
/-- Left-multiplying `(cmQuartet 0).perm` by `xorPerm v` (`v : Fin 4`) generates `cmQuartet`. -/
theorem xorPerm_mul_cmQuartet_zero (v : Fin 4) :
    xorPerm (n := 2) v * (cmQuartet 0).perm = (cmQuartet v).perm :=
  perm_eq_of_val fun k ↦ by
    simp only [Equiv.Perm.mul_apply, xorPerm_apply_val]; revert v k; decide
/-- Left-multiplying `(cvOctet 0).perm` by `xorPerm v` (`v : Fin 8`) generates `cvOctet`. -/
theorem xorPerm_mul_cvOctet_zero (v : Fin 8) :
    xorPerm (n := 3) v * (cvOctet 0).perm = (cvOctet v).perm :=
  perm_eq_of_val fun k ↦ by
    simp only [Equiv.Perm.mul_apply, xorPerm_apply_val]; revert v k; decide
/-- Equivalence between `IsNormalSubgroupPred X` and `Subgroup.Normal X`. -/
theorem isNormalSubgroupPred_iff_normal {G : Type*} [Group G] (X : Subgroup G) :
    IsNormalSubgroupPred X ↔ X.Normal := by
  rw [isNormalSubgroupPred_iff]
  exact ⟨fun h ↦ ⟨fun x hx g ↦ by simpa [mul_assoc] using h x hx g⁻¹⟩,
    fun h x hx g ↦ by simpa [mul_assoc] using h.conj_mem x hx g⁻¹⟩
/-- For any normal subgroup `X` of a finite group `G`, right and left cosets coincide. -/
theorem rightCosetSet_eq_leftCosetSet_of_normal {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (X : Subgroup G) [DecidablePred (· ∈ X)] (hX : X.Normal) (g : G) :
    rightCosetSet X g = leftCosetSet X g := by
  ext y; simp only [mem_rightCosetSet_iff, mem_leftCosetSet_iff]
  exact ⟨fun ⟨h, hh, hy⟩ ↦ ⟨g⁻¹ * h * g, by simpa [mul_assoc] using hX.conj_mem h hh g⁻¹,
    by subst hy; group⟩, fun ⟨h, hh, hy⟩ ↦ ⟨g * h * g⁻¹, hX.conj_mem h hh g, by subst hy; group⟩⟩
private lemma rightCosetSet_ranaSubgroup_eq_image {n : ℕ} (g : Equiv.Perm (Fin (2 ^ n))) :
    rightCosetSet (ranaSubgroup n) g = Finset.univ.image (xorPerm · * g) := by
  ext x; simp only [mem_rightCosetSet_iff, mem_ranaSubgroup_iff, Finset.mem_image, Finset.mem_univ,
    true_and]; exact ⟨fun ⟨_, ⟨v, rfl⟩, hx⟩ ↦ ⟨v, hx⟩, fun ⟨v, hx⟩ ↦ ⟨xorPerm v, ⟨v, rfl⟩, hx⟩⟩
private lemma leftCosetSet_ranaSubgroup_eq_image {n : ℕ} (g : Equiv.Perm (Fin (2 ^ n))) :
    leftCosetSet (ranaSubgroup n) g = Finset.univ.image (g * xorPerm ·) := by
  ext x; simp only [mem_leftCosetSet_iff, mem_ranaSubgroup_iff, Finset.mem_image, Finset.mem_univ,
    true_and]; exact ⟨fun ⟨_, ⟨v, rfl⟩, hx⟩ ↦ ⟨v, hx⟩, fun ⟨v, hx⟩ ↦ ⟨xorPerm v, ⟨v, rfl⟩, hx⟩⟩
private lemma image_eq_rightCosetSet_ranaSubgroup {n : ℕ}
    (f : Fin (2 ^ n) → Equiv.Perm (Fin (2 ^ n))) (g : Equiv.Perm (Fin (2 ^ n)))
    (heq : ∀ i k : Fin (2 ^ n),
      (f i k).val = (g k).val ^^^ (f i (g.symm ⟨0, Nat.two_pow_pos n⟩)).val)
    (hinj : Function.Injective (fun i ↦ f i (g.symm ⟨0, Nat.two_pow_pos n⟩))) :
    Finset.univ.image f = rightCosetSet (ranaSubgroup n) g := by
  rw [rightCosetSet_ranaSubgroup_eq_image]
  let idx := fun i : Fin (2 ^ n) ↦ f i (g.symm ⟨0, Nat.two_pow_pos n⟩)
  have hsurj : Function.Surjective idx := Finite.injective_iff_surjective.mp hinj
  have hmul : ∀ i, f i = xorPerm (idx i) * g := fun i ↦ perm_eq_of_val fun k ↦ by
    simp only [Equiv.Perm.mul_apply, xorPerm_apply_val, idx]; exact heq i k
  ext σ; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨idx i, (hmul i).symm.trans hi⟩,
    fun ⟨v, hv⟩ ↦ let ⟨i, hi⟩ := hsurj v; ⟨i, (hmul i).trans (hi ▸ hv)⟩⟩
/-- Right-coset realizations of all six unsigned $\mathcal{N}=1$ quartets in $S_4$. -/
theorem rana2_quartets_eq_rightCosets :
    (Finset.univ.image fun i : Fin 4 ↦ (vm3Quartet i).perm) = rightCosetSet (ranaSubgroup 2) 1 ∧
    (Finset.univ.image fun i : Fin 4 ↦ (vm2Quartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (Equiv.swap 0 1) ∧
    (Finset.univ.image fun i : Fin 4 ↦ (vm1Quartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (Equiv.swap 0 2) ∧
    (Finset.univ.image fun i : Fin 4 ↦ (vmQuartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (Equiv.swap 1 2) ∧
    (Finset.univ.image fun i : Fin 4 ↦ (cmQuartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (mkPerm4 ![1, 2, 0, 3] (by decide)) ∧
    (Finset.univ.image fun i : Fin 4 ↦ (tmQuartet i).perm) =
      rightCosetSet (ranaSubgroup 2) (mkPerm4 ![2, 0, 1, 3] (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact image_eq_rightCosetSet_ranaSubgroup (n := 2) _ _ (by decide) (by decide)
/-- Right-coset realizations of `origOctet`, `ccOctet`, `cvOctet`, and `ctOctet` in $S_8$. -/
theorem rana3_octets_eq_rightCosets :
    (Finset.univ.image fun i : Fin 8 ↦ (origOctet i).perm) = rightCosetSet (ranaSubgroup 3) 1 ∧
    (Finset.univ.image fun i : Fin 8 ↦ (ccOctet i).perm) =
      rightCosetSet (ranaSubgroup 3) (ccOctet 0).perm ∧
    (Finset.univ.image fun i : Fin 8 ↦ (cvOctet i).perm) =
      rightCosetSet (ranaSubgroup 3) (cvOctet 0).perm ∧
    (Finset.univ.image fun i : Fin 8 ↦ (ctOctet i).perm) =
      rightCosetSet (ranaSubgroup 3) (ctOctet 0).perm := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact image_eq_rightCosetSet_ranaSubgroup (n := 3) _ _ (by decide) (by decide)
/-- For every `n ≥ 3`, `ranaSubgroup n` is not a normal subgroup of `Equiv.Perm (Fin (2 ^ n))`. -/
theorem not_normal_ranaSubgroup_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ (ranaSubgroup n).Normal := fun hN ↦ by
  have h8 : 8 ≤ 2 ^ n := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) hn)
  let i0 : Fin (2 ^ n) := ⟨0, by omega⟩; let i1 : Fin (2 ^ n) := ⟨1, by omega⟩
  let i2 : Fin (2 ^ n) := ⟨2, by omega⟩; let i4 : Fin (2 ^ n) := ⟨4, by omega⟩
  let g : Equiv.Perm (Fin (2 ^ n)) := Equiv.swap i0 i1
  have hfix (k : Fin (2 ^ n)) (h0 : k.val ≠ 0) (h1 : k.val ≠ 1) : g k = k :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, i0, h0]) (by simp [Fin.ext_iff, i1, h1])
  obtain ⟨v, hv⟩ := (mem_ranaSubgroup_iff _).mp
    (hN.conj_mem (xorPerm i2) ((mem_ranaSubgroup_iff _).mpr ⟨i2, rfl⟩) g)
  have hv0 : v.val = 3 := by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (2 ^ n)) ↦ (σ i0).val) hv
    simp only [xorPerm_apply_val, i0, Nat.zero_xor, Equiv.Perm.mul_apply, Equiv.swap_inv, g] at h0
    have hx1 : xorPerm i2 i1 = ⟨3, by omega⟩ :=
      Fin.ext (by rw [xorPerm_apply_val]; dsimp only [i1, i2]; rfl)
    rwa [Equiv.swap_apply_left i0 i1, hx1, hfix ⟨3, by omega⟩ (by simp) (by simp)] at h0
  have hv4 : 4 ^^^ v.val = 6 := by
    have h4 := congrArg (fun σ : Equiv.Perm (Fin (2 ^ n)) ↦ (σ i4).val) hv
    simp only [xorPerm_apply_val, i4, Equiv.Perm.mul_apply, Equiv.swap_inv, g] at h4
    have hx4 : xorPerm i2 i4 = ⟨6, by omega⟩ :=
      Fin.ext (by rw [xorPerm_apply_val]; dsimp only [i4, i2]; rfl)
    rwa [hfix i4 (by simp [i4]) (by simp [i4]), hx4, hfix ⟨6, by omega⟩ (by simp) (by simp)] at h4
  rw [hv0] at hv4; exact absurd hv4 (by decide)
/-- Non-normality of both `ranaSubgroup 3` and `ranaSubgroup 4`. -/
theorem not_normal_ranaSubgroup_three_and_four :
    ¬ (ranaSubgroup 3).Normal ∧ ¬ (ranaSubgroup 4).Normal :=
  ⟨not_normal_ranaSubgroup_of_three_le (by omega), not_normal_ranaSubgroup_of_three_le (by omega)⟩
private lemma signedPermMatrix_transpose_eq_inv {d : ℕ} (R : Type*) [Ring R] (w : SignedPerm d) :
    (signedPermMatrix R w)ᵀ = signedPermMatrix R w⁻¹ := by
  ext i j; simp only [Matrix.transpose_apply, signedPermMatrix_apply, SignedPerm.inv_perm,
    SignedPerm.inv_sign]
  by_cases h : i = w.perm j
  · subst h; simp
  · simp [h, show j ≠ w.perm.symm i from fun hj ↦ h (by rw [hj, w.perm.apply_symm_apply])]
private lemma signedPermMatrix_mul_transpose {d : ℕ} (R : Type*) [Ring R] (w : SignedPerm d) :
    signedPermMatrix R w * (signedPermMatrix R w)ᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single (w.perm i)]
    · simp only [Matrix.transpose_apply, signedPermMatrix_apply, ↓reduceIte]
      cases w.sign i <;> simp
    · intro k _ hk; simp [Matrix.transpose_apply, signedPermMatrix_apply, hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = w.perm i <;> simp [Matrix.transpose_apply, signedPermMatrix_apply, hki, hij]
private lemma transpose_mul_signedPermMatrix {d : ℕ} (R : Type*) [Ring R] (w : SignedPerm d) :
    (signedPermMatrix R w)ᵀ * signedPermMatrix R w = 1 := by
  have h := signedPermMatrix_mul_transpose R w⁻¹
  rwa [← signedPermMatrix_transpose_eq_inv, Matrix.transpose_transpose] at h
/-- Left and right multiplication by signed permutations preserves `IsGardenAlgebra`. -/
theorem isGardenAlgebra_signedPerm_mul_left_right {d N : ℕ} (R : Type*) [Ring R]
    (a b : SignedPerm d) {w : Fin N → SignedPerm d}
    (hG : IsGardenAlgebra (fun I ↦ signedPermMatrix R (w I))
      (fun I ↦ (signedPermMatrix R (w I))ᵀ)) :
    IsGardenAlgebra (fun I ↦ signedPermMatrix R (b * w I * a))
      (fun I ↦ (signedPermMatrix R (b * w I * a))ᵀ) := by
  let A := signedPermMatrix R a
  let B := signedPermMatrix R b
  have hAA : A * Aᵀ = 1 := signedPermMatrix_mul_transpose R a
  have hBB : B * Bᵀ = 1 := signedPermMatrix_mul_transpose R b
  have hAtA : Aᵀ * A = 1 := transpose_mul_signedPermMatrix R a
  have hBtB : Bᵀ * B = 1 := transpose_mul_signedPermMatrix R b
  have hL (I : Fin N) :
      signedPermMatrix R (b * w I * a) = A * signedPermMatrix R (w I) * B := by
    rw [← signedPermMatrix_mul R a (b * w I), ← signedPermMatrix_mul R (w I) b, mul_assoc]
  have hR (I : Fin N) :
      (signedPermMatrix R (b * w I * a))ᵀ = Bᵀ * (signedPermMatrix R (w I))ᵀ * Aᵀ := by
    dsimp only [A, B]
    rw [signedPermMatrix_transpose_eq_inv, signedPermMatrix_transpose_eq_inv,
      signedPermMatrix_transpose_eq_inv, signedPermMatrix_transpose_eq_inv,
      signedPermMatrix_mul, signedPermMatrix_mul, mul_inv_rev, mul_inv_rev]
  rw [isGardenAlgebra_iff] at hG ⊢; intro I J
  obtain ⟨hIJL, hIJR⟩ := hG I J
  refine ⟨?_, ?_⟩
  · rw [hR J, hR I, hL I, hL J]
    calc A * signedPermMatrix R (w I) * B * (Bᵀ * (signedPermMatrix R (w J))ᵀ * Aᵀ) +
          A * signedPermMatrix R (w J) * B * (Bᵀ * (signedPermMatrix R (w I))ᵀ * Aᵀ)
        = A * (signedPermMatrix R (w I) * (B * Bᵀ) * (signedPermMatrix R (w J))ᵀ +
            signedPermMatrix R (w J) * (B * Bᵀ) * (signedPermMatrix R (w I))ᵀ) * Aᵀ := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = A * ((if I = J then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R)) * Aᵀ := by
          rw [hBB, mul_one, mul_one, hIJL]
      _ = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) := by
          by_cases hIJ : I = J
          · simp only [hIJ, ↓reduceIte, two_smul, mul_add, add_mul, mul_one, hAA]
          · simp only [hIJ, ↓reduceIte, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hR I, hR J, hL J, hL I]
    calc Bᵀ * (signedPermMatrix R (w I))ᵀ * Aᵀ * (A * signedPermMatrix R (w J) * B) +
          Bᵀ * (signedPermMatrix R (w J))ᵀ * Aᵀ * (A * signedPermMatrix R (w I) * B)
        = Bᵀ * ((signedPermMatrix R (w I))ᵀ * (Aᵀ * A) * signedPermMatrix R (w J) +
            (signedPermMatrix R (w J))ᵀ * (Aᵀ * A) * signedPermMatrix R (w I)) * B := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Bᵀ * ((if I = J then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R)) * B := by
          rw [hAtA, mul_one, mul_one, hIJR]
      _ = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) := by
          by_cases hIJ : I = J
          · simp only [hIJ, ↓reduceIte, two_smul, mul_add, add_mul, mul_one, hBtB]
          · simp only [hIJ, ↓reduceIte, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
private lemma rana_conj_coset_gardenAlgebra_aux.{u} {n : ℕ}
    (base : Fin (2 ^ n) → SignedPerm (2 ^ n))
    (hbase_perm : ∀ I, (base I).perm = xorPerm (n := n) I)
    (hbase_ga : ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (base I))
      (fun I ↦ (signedPermMatrix R (base I))ᵀ))
    (K : Subgroup (Equiv.Perm (Fin (2 ^ n)))) [DecidablePred (· ∈ K)]
    (hK : ∃ g : Equiv.Perm (Fin (2 ^ n)),
      K = (ranaSubgroup n).map (MulAut.conj g).toMonoidHom)
    (c : Equiv.Perm (Fin (2 ^ n))) :
    (∃ f : Fin (2 ^ n) → SignedPerm (2 ^ n),
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = Finset.univ.filter (· ∈ K) ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) ∧
    (∃ f : Fin (2 ^ n) → SignedPerm (2 ^ n),
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = rightCosetSet K c ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) ∧
    (∃ f : Fin (2 ^ n) → SignedPerm (2 ^ n),
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = leftCosetSet K c ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) := by
  rcases hK with ⟨g, rfl⟩
  let shift := fun (a b : Equiv.Perm (Fin (2 ^ n))) (I : Fin (2 ^ n)) ↦
    ⟨b, fun _ ↦ false⟩ * base I * ⟨a, fun _ ↦ false⟩
  have hperm (a b : Equiv.Perm (Fin (2 ^ n))) (I : Fin (2 ^ n)) :
      (shift a b I).perm = b * xorPerm (n := n) I * a := by
    simp only [shift, SignedPerm.mul_perm, hbase_perm]
  have hinj (a b : Equiv.Perm (Fin (2 ^ n))) :
      Function.Injective (fun I ↦ (shift a b I).perm) := fun I J hIJ ↦ by
    dsimp only at hIJ; rw [hperm, hperm] at hIJ
    exact xorPerm_injective n (mul_left_cancel (mul_right_cancel hIJ))
  have hga (a b : Equiv.Perm (Fin (2 ^ n))) (R : Type u) [Ring R] :
      IsGardenAlgebra (fun I ↦ signedPermMatrix R (shift a b I))
        (fun I ↦ (signedPermMatrix R (shift a b I))ᵀ) :=
    isGardenAlgebra_signedPerm_mul_left_right R ⟨a, fun _ ↦ false⟩ ⟨b, fun _ ↦ false⟩
      (hbase_ga R)
  refine ⟨⟨shift g⁻¹ g, hinj g⁻¹ g, ?_, hga g⁻¹ g⟩,
    ⟨shift (g⁻¹ * c) g, hinj (g⁻¹ * c) g, ?_, hga (g⁻¹ * c) g⟩,
    ⟨shift g⁻¹ (c * g), hinj g⁻¹ (c * g), ?_, hga g⁻¹ (c * g)⟩⟩
  · ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, hperm,
      Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_ranaSubgroup_iff]
    exact ⟨fun ⟨I, hI⟩ ↦ ⟨xorPerm (n := n) I, ⟨I, rfl⟩, hI⟩,
      fun ⟨_, ⟨I, rfl⟩, hσ⟩ ↦ ⟨I, hσ⟩⟩
  · ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_rightCosetSet_iff, hperm,
      Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_ranaSubgroup_iff]
    refine ⟨fun ⟨I, hI⟩ ↦ ⟨g * xorPerm (n := n) I * g⁻¹, ⟨xorPerm (n := n) I, ⟨I, rfl⟩, rfl⟩,
        by rwa [mul_assoc (g * xorPerm (n := n) I)]⟩,
      fun ⟨_, ⟨_, ⟨I, rfl⟩, rfl⟩, hσ⟩ ↦ ⟨I, by simpa only [mul_assoc] using hσ⟩⟩
  · ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_leftCosetSet_iff, hperm,
      Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mem_ranaSubgroup_iff]
    refine ⟨fun ⟨I, hI⟩ ↦ ⟨g * xorPerm (n := n) I * g⁻¹, ⟨xorPerm (n := n) I, ⟨I, rfl⟩, rfl⟩,
        by simpa only [mul_assoc] using hI⟩,
      fun ⟨_, ⟨_, ⟨I, rfl⟩, rfl⟩, hσ⟩ ↦ ⟨I, by simpa only [mul_assoc] using hσ⟩⟩
/-- The Vierergruppe `ranaSubgroup 2` and every right or left coset thereof admits uniform sign
prefactors in `SignedPerm 4` forming an off-shell `IsGardenAlgebra` over every ring `R`. -/
theorem rana2_cosets_gardenAlgebra.{u} (c : Equiv.Perm (Fin 4)) :
    (∃ f : Fin 4 → SignedPerm 4,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = Finset.univ.filter (· ∈ ranaSubgroup 2) ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) ∧
    (∃ f : Fin 4 → SignedPerm 4,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = rightCosetSet (ranaSubgroup 2) c ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) ∧
    (∃ f : Fin 4 → SignedPerm 4,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = leftCosetSet (ranaSubgroup 2) c ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) :=
  rana_conj_coset_gardenAlgebra_aux (n := 2) vm3Quartet
    (fun I ↦ perm_eq_of_val fun k ↦ by
      rw [xorPerm_apply_val]; revert I k; decide)
    (fun R _ ↦ (isGardenAlgebra_n1Quartets R).2 vm3Quartet (by simp))
    (ranaSubgroup 2) ⟨1, by ext x; simp⟩ c
/-- Every conjugate of $\mathcal{R}_8$ (`ranaSubgroup 3`), including $\mathcal{R}_8$ itself, and
every right or left coset thereof admits uniform sign prefactors in `SignedPerm 8` forming an
off-shell `IsGardenAlgebra` over every ring `R`. -/
theorem rana3_conjugates_and_cosets_gardenAlgebra.{u}
    (K : Subgroup (Equiv.Perm (Fin 8))) [DecidablePred (· ∈ K)]
    (hK : ∃ g : Equiv.Perm (Fin 8), K = (ranaSubgroup 3).map (MulAut.conj g).toMonoidHom)
    (c : Equiv.Perm (Fin 8)) :
    (∃ f : Fin 8 → SignedPerm 8,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = Finset.univ.filter (· ∈ K) ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) ∧
    (∃ f : Fin 8 → SignedPerm 8,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = rightCosetSet K c ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) ∧
    (∃ f : Fin 8 → SignedPerm 8,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = leftCosetSet K c ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) :=
  rana_conj_coset_gardenAlgebra_aux (n := 3) origOctet
    (fun I ↦ perm_eq_of_val fun k ↦ by
      rw [xorPerm_apply_val]; revert I k; decide)
    (fun R _ ↦ (isGardenAlgebra_offShell_and_onShell_octets R).1 origOctet (by simp))
    K hK c
/-- `ranaSubgroup 3` and every right or left coset of `ranaSubgroup 3` admits uniform sign
prefactors in `SignedPerm 8` forming an off-shell `IsGardenAlgebra` over every ring `R`. -/
theorem rana3_cosets_gardenAlgebra.{u} (c : Equiv.Perm (Fin 8)) :
    (∃ f : Fin 8 → SignedPerm 8,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = Finset.univ.filter (· ∈ ranaSubgroup 3) ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) ∧
    (∃ f : Fin 8 → SignedPerm 8,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = rightCosetSet (ranaSubgroup 3) c ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) ∧
    (∃ f : Fin 8 → SignedPerm 8,
      Function.Injective (fun I ↦ (f I).perm) ∧
      Finset.univ.image (fun I ↦ (f I).perm) = leftCosetSet (ranaSubgroup 3) c ∧
      ∀ (R : Type u) [Ring R], IsGardenAlgebra (fun I ↦ signedPermMatrix R (f I))
        (fun I ↦ (signedPermMatrix R (f I))ᵀ)) :=
  @rana3_conjugates_and_cosets_gardenAlgebra (ranaSubgroup 3)
    (instDecidablePredMemRanaSubgroup 3) ⟨1, by ext x; simp⟩ c
private def SupportedOnPerm {d : ℕ} {R : Type*} [Zero R] (σ : Equiv.Perm (Fin d))
    (M : Matrix (Fin d) (Fin d) R) : Prop := ∀ i j : Fin d, j ≠ σ i → M i j = 0
private lemma supportedOnPerm_mul {d : ℕ} {R : Type*} [Semiring R]
    {σ₁ σ₂ : Equiv.Perm (Fin d)} {M₁ M₂ : Matrix (Fin d) (Fin d) R}
    (h₁ : SupportedOnPerm σ₁ M₁) (h₂ : SupportedOnPerm σ₂ M₂) :
    SupportedOnPerm (σ₂ * σ₁) (M₁ * M₂) := fun i j hij ↦ by
  rw [Matrix.mul_apply, Finset.sum_eq_zero]; intro k _
  if hk : k = σ₁ i then rw [hk, h₂ _ j hij, mul_zero] else rw [h₁ i k hk, zero_mul]
private lemma comm_of_supportedOnPerm_one {d : ℕ} {R : Type*} [CommRing R]
    {M₁ M₂ : Matrix (Fin d) (Fin d) R}
    (h₁ : SupportedOnPerm 1 M₁) (h₂ : SupportedOnPerm 1 M₂) : M₁ * M₂ = M₂ * M₁ := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single i (fun k _ hk ↦ by rw [h₁ i k hk, zero_mul]) (by simp),
      Finset.sum_eq_single i (fun k _ hk ↦ by rw [h₂ i k hk, zero_mul]) (by simp), mul_comm]
  · have hji : j ≠ (1 : Equiv.Perm (Fin d)) i := Ne.symm hij
    rw [supportedOnPerm_mul h₁ h₂ i j hji, supportedOnPerm_mul h₂ h₁ i j hji]
private lemma mul_three_anticomm {M : Type*} [Ring M] {x y z b : M}
    (hx : x * b = -(b * x)) (hy : y * b = -(b * y)) (hz : z * b = -(b * z)) :
    (x * y * z) * b = -(b * (x * y * z)) := by
  rw [show (x * y * z) * b = x * y * (z * b) by simp only [mul_assoc], hz,
    show x * y * -(b * z) = -(x * (y * b) * z) by noncomm_ring, hy,
    show -(x * -(b * y) * z) = (x * b) * y * z by noncomm_ring, hx]; noncomm_ring
private lemma mul_three_sq_eq_one {M : Type*} [Ring M] {x y z : M}
    (hx : x * x = -1) (hy : y * y = -1) (hz : z * z = -1)
    (hxy : y * x = -(x * y)) (hxz : z * x = -(x * z)) (hyz : z * y = -(y * z)) :
    (x * y * z) * (x * y * z) = 1 := by
  rw [show (x * y * z) * (x * y * z) = x * y * (z * x) * y * z by simp only [mul_assoc], hxz,
    show x * y * -(x * z) * y * z = -(x * y * x * (z * y) * z) by noncomm_ring, hyz,
    show -(x * y * x * -(y * z) * z) = x * (y * x) * y * (z * z) by noncomm_ring, hxy,
    show x * -(x * y) * y * (z * z) = -((x * x) * (y * y) * (z * z)) by noncomm_ring,
    hx, hy, hz]; noncomm_ring
/-- Conceptual no-go theorem: no sign assignment on `ranaSubgroup 4` yields a Garden algebra. -/
theorem rana16_no_gardenAlgebra :
    ¬ ∃ (s : Fin 16 → Fin 16 → Bool) (Rm : Fin 16 → Matrix (Fin 16) (Fin 16) ℤ),
      IsGardenAlgebra (fun u ↦ signedPermMatrix ℤ ⟨xorPerm (n := 4) u, s u⟩) Rm := by
  rintro ⟨s, Rm, hG⟩
  let L : Fin 16 → Matrix (Fin 16) (Fin 16) ℤ :=
    fun u ↦ signedPermMatrix ℤ ⟨xorPerm (n := 4) u, s u⟩
  have hRm (u : Fin 16) : Rm u = (L u)ᵀ := by
    have hu := ((isGardenAlgebra_iff L Rm).mp hG u u).1
    have hLR : L u * Rm u = 1 := by
      ext i j; have hij := congrArg (fun M ↦ M i j) hu; simp at hij; omega
    rw [← one_mul (Rm u), ← transpose_mul_signedPermMatrix ℤ ⟨xorPerm (n := 4) u, s u⟩,
      mul_assoc, hLR, mul_one]
  let A : Fin 16 → Matrix (Fin 16) (Fin 16) ℤ := fun u ↦ L u * (L 0)ᵀ
  have hprod (x y : Fin 16) : A x * (A y)ᵀ = L x * (L y)ᵀ := by
    dsimp only [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      show L x * (L 0)ᵀ * (L 0 * (L y)ᵀ) = L x * ((L 0)ᵀ * L 0) * (L y)ᵀ by simp only [mul_assoc],
      transpose_mul_signedPermMatrix ℤ ⟨xorPerm (n := 4) 0, s 0⟩, mul_one]
  have hAt {u : Fin 16} (hu0 : u ≠ 0) : (A u)ᵀ = -A u := by
    have h0 := ((isGardenAlgebra_iff L Rm).mp hG u 0).1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0, zero_smul, hRm 0, hRm u] at h0
    dsimp only [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_right h0
  have hAsq {u : Fin 16} (hu0 : u ≠ 0) : A u * A u = -1 := by
    have hneg : A u = -(A u)ᵀ := by rw [hAt hu0, neg_neg]
    nth_rw 2 [hneg]; rw [mul_neg, hprod u u, signedPermMatrix_mul_transpose ℤ _]
  have hAanti {u v : Fin 16} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
      A u * A v = -(A v * A u) := by
    have h1 := ((isGardenAlgebra_iff L Rm).mp hG u v).1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, zero_smul, hRm v, hRm u] at h1
    have hv_neg : A v = -(A v)ᵀ := by rw [hAt hv0, neg_neg]
    have hu_neg : A u = -(A u)ᵀ := by rw [hAt hu0, neg_neg]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [show A u * A v + A v * A u = -(A u * (A v)ᵀ + A v * (A u)ᵀ) by
      nth_rw 1 [hv_neg]; nth_rw 2 [hu_neg]; noncomm_ring, hprod u v, hprod v u, h1, neg_zero]
  have hAsupp (u : Fin 16) : SupportedOnPerm (xorPerm (n := 4) u) (A u) := by
    simpa only [one_mul] using supportedOnPerm_mul (σ₁ := xorPerm (n := 4) u) (σ₂ := 1)
      (fun i j hij ↦ by simp [L, signedPermMatrix_apply, hij])
      (fun i j hij ↦ by
        simp [L, Matrix.transpose_apply, signedPermMatrix_apply, show i ≠ j from Ne.symm hij])
  let T₁ := A 1 * A 2 * A 3; let T₂ := A 4 * A 8 * A 12
  have hp1 : xorPerm (n := 4) 3 * (xorPerm (n := 4) 2 * xorPerm (n := 4) 1) = 1 :=
    perm_eq_of_val fun k ↦ by
      simp only [Equiv.Perm.mul_apply, xorPerm_apply_val]; revert k; decide
  have hp2 : xorPerm (n := 4) 12 * (xorPerm (n := 4) 8 * xorPerm (n := 4) 4) = 1 :=
    perm_eq_of_val fun k ↦ by
      simp only [Equiv.Perm.mul_apply, xorPerm_apply_val]; revert k; decide
  have hcomm : T₁ * T₂ = T₂ * T₁ := comm_of_supportedOnPerm_one
    (hp1 ▸ supportedOnPerm_mul (supportedOnPerm_mul (hAsupp 1) (hAsupp 2)) (hAsupp 3))
    (hp2 ▸ supportedOnPerm_mul (supportedOnPerm_mul (hAsupp 4) (hAsupp 8)) (hAsupp 12))
  have hT₁_anti {v : Fin 16} (hv0 : v ≠ 0) (h1v : 1 ≠ v) (h2v : 2 ≠ v) (h3v : 3 ≠ v) :
      A v * T₁ = -(T₁ * A v) := by
    have h := mul_three_anticomm (hAanti (by decide) hv0 h1v)
      (hAanti (by decide) hv0 h2v) (hAanti (by decide) hv0 h3v)
    dsimp only [T₁] at *; rw [h, neg_neg]
  have hanticomm : T₁ * T₂ = -(T₂ * T₁) := by
    have hrev := mul_three_anticomm (x := A 4) (y := A 8) (z := A 12) (b := T₁)
      (hT₁_anti (by decide) (by decide) (by decide) (by decide))
      (hT₁_anti (by decide) (by decide) (by decide) (by decide))
      (hT₁_anti (by decide) (by decide) (by decide) (by decide))
    dsimp only [T₂] at hrev ⊢; rw [hrev, neg_neg]
  have hT_sq {u v w : Fin 16} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
      (hvu : v ≠ u) (hwu : w ≠ u) (hwv : w ≠ v) :
      (A u * A v * A w) * (A u * A v * A w) = 1 :=
    mul_three_sq_eq_one (hAsq hu) (hAsq hv) (hAsq hw)
      (hAanti hv hu hvu) (hAanti hw hu hwu) (hAanti hw hv hwv)
  have hT₁_sq : T₁ * T₁ = 1 := hT_sq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hT₂_sq : T₂ * T₂ = 1 := hT_sq (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hprod_zero : T₁ * T₂ = 0 := by
    ext i j; have hij := congrArg (fun M ↦ M i j) (hanticomm.trans (congrArg Neg.neg hcomm.symm))
    simp only [Matrix.neg_apply] at hij; simp only [Matrix.zero_apply]; omega
  have hzero_eq_one : (0 : Matrix (Fin 16) (Fin 16) ℤ) = 1 := by
    rw [show (0 : Matrix (Fin 16) (Fin 16) ℤ) = (T₁ * T₂) * (T₂ * T₁) by rw [hprod_zero, zero_mul],
      show (T₁ * T₂) * (T₂ * T₁) = T₁ * (T₂ * T₂) * T₁ by simp only [mul_assoc],
      hT₂_sq, mul_one, hT₁_sq]
  exact zero_ne_one (congrArg (fun M ↦ M 0 0) hzero_eq_one)

/-! ### 4. Average Bruhat Distance, General Magic Number Theorem, and Hamming Erratum -/

private lemma two_mul_card_lt_pairs (D : ℕ) :
    2 * (Finset.univ.filter fun p : Fin D × Fin D ↦ p.1 < p.2).card = D * (D - 1) := by
  have hswap : (∑ p : Fin D × Fin D, if p.1 < p.2 then 1 else 0) =
      ∑ p : Fin D × Fin D, if p.2 < p.1 then 1 else 0 :=
    (Equiv.sum_comp (Equiv.prodComm (Fin D) (Fin D)) _).symm
  have hdiag : (∑ p : Fin D × Fin D, if p.1 = p.2 then 1 else 0) = D := by
    rw [Fintype.sum_prod_type]; simp
  have htot : (∑ p : Fin D × Fin D, ((if p.1 < p.2 then 1 else 0) +
      (if p.2 < p.1 then 1 else 0) + if p.1 = p.2 then 1 else 0)) = D * D := by
    trans ∑ _ : Fin D × Fin D, 1
    · refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
      rcases lt_trichotomy a b with h | rfl | h <;>
        [simp [h, not_lt_of_gt h, ne_of_lt h]; simp; simp [h, not_lt_of_gt h, ne_of_gt h]]
    · simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hswap, hdiag, ← two_mul,
    ← Finset.card_filter] at htot
  have hmul : D * (D - 1) + D = D * D := by rcases D with _ | m <;> [simp; (simp; ring)]
  exact Nat.add_right_cancel (htot.trans hmul.symm)
private lemma two_mul_sum_ite_lt_of_equiv {α β : Type*} [Fintype α] [LinearOrder β]
    (e : α ≃ α) (f g : α → β) (hne : ∀ x, f x ≠ g x)
    (hf : ∀ x, f (e x) = g x) (hg : ∀ x, g (e x) = f x) :
    2 * (∑ x : α, if f x < g x then 1 else 0) = Fintype.card α := by
  rw [two_mul]; nth_rw 2 [← Equiv.sum_comp e]; rw [← Finset.sum_add_distrib]
  trans ∑ _ : α, 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hf x, hg x]; rcases lt_trichotomy (f x) (g x) with h | h | h <;>
      [simp [h, not_lt_of_gt h]; exact absurd h (hne x); simp [h, not_lt_of_gt h]]
  · simp
/-- Left-multiplication invariance of weak Bruhat/inversion distance `permInvDist`. -/
@[simp] theorem permInvDist_mul_left {d : ℕ} (τ π σ : Equiv.Perm (Fin d)) :
    permInvDist (τ * π) (τ * σ) = permInvDist π σ := by
  rw [permInvDist_def, permInvDist_def]; congr 1; group
private lemma permInvDist_eq_sum_lt_pairs {d : ℕ} (π σ : Equiv.Perm (Fin d)) :
    permInvDist π σ = ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2),
      if (π⁻¹ * σ) p.2 < (π⁻¹ * σ) p.1 then 1 else 0 := by
  rw [permInvDist_def, Finset.inversions_univ, ← Finset.filter_filter, Finset.card_filter]
/-- Exact average Bruhat distance: `4 * ∑ σ, permInvDist π σ = D * (D - 1) * D!`. -/
theorem four_mul_sum_permInvDist (D : ℕ) (π : Equiv.Perm (Fin D)) :
    4 * ∑ σ : Equiv.Perm (Fin D), permInvDist π σ = D * (D - 1) * D.factorial := by
  have hleft : (∑ σ : Equiv.Perm (Fin D), permInvDist π σ) = ∑ τ, permInvDist 1 τ :=
    (Equiv.sum_comp (Equiv.mulLeft π) (permInvDist π)).symm.trans
      (Finset.sum_congr rfl fun τ _ ↦ by simpa using permInvDist_mul_left π 1 τ)
  let pairs := Finset.univ.filter fun p : Fin D × Fin D ↦ p.1 < p.2
  rw [hleft, show (∑ τ : Equiv.Perm (Fin D), permInvDist 1 τ) =
      ∑ p ∈ pairs, ∑ τ : Equiv.Perm (Fin D), if τ p.2 < τ p.1 then 1 else 0 by
    simp_rw [permInvDist_eq_sum_lt_pairs, inv_one, one_mul]; exact Finset.sum_comm]
  have hinner (p) (hp : p ∈ pairs) :
      2 * (∑ τ : Equiv.Perm (Fin D), if τ p.2 < τ p.1 then 1 else 0) = D.factorial := by
    have hne : p.2 ≠ p.1 := ne_of_gt (Finset.mem_filter.mp hp).2
    simpa [Fintype.card_perm] using two_mul_sum_ite_lt_of_equiv
      (Equiv.mulRight (Equiv.swap p.1 p.2)) (· p.2) (· p.1)
      (fun τ h ↦ hne (τ.injective h)) (fun τ ↦ by simp) (fun τ ↦ by simp)
  calc 4 * ∑ p ∈ pairs, ∑ τ : Equiv.Perm (Fin D), (if τ p.2 < τ p.1 then 1 else 0)
      = 2 * ∑ p ∈ pairs, 2 * ∑ τ : Equiv.Perm (Fin D), (if τ p.2 < τ p.1 then 1 else 0) := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, mul_assoc, Finset.mul_sum]
    _ = 2 * ∑ _ ∈ pairs, D.factorial := congrArg (2 * ·) (Finset.sum_congr rfl hinner)
    _ = D * (D - 1) * D.factorial := by
        rw [Finset.sum_const, smul_eq_mul, ← mul_assoc, two_mul_card_lt_pairs D]
private lemma xor_swap_left (a b v : ℕ) : a ^^^ (v ^^^ (a ^^^ b)) = b ^^^ v :=
  Nat.eq_of_testBit_eq fun k ↦ by
    simp only [Nat.testBit_xor]
    cases a.testBit k <;> cases b.testBit k <;> cases v.testBit k <;> rfl
private lemma xor_swap_right (a b v : ℕ) : b ^^^ (v ^^^ (a ^^^ b)) = a ^^^ v := by
  rw [Nat.xor_comm a b]; exact xor_swap_left b a v
/-- **General Magic Number Theorem (Right Cosets)**: Bruhat distance sum across any right
coset of `ranaSubgroup n` equals `2 ^ (2 * n - 2) * (2 ^ n - 1)`. -/
theorem sum_rightCosetSet_permInvDist (n : ℕ) (g π : Equiv.Perm (Fin (2 ^ n))) :
    (∑ β ∈ rightCosetSet (ranaSubgroup n) g, permInvDist π β) =
      2 ^ (2 * n - 2) * (2 ^ n - 1) := by
  rw [rightCosetSet_ranaSubgroup_eq_image,
    Finset.sum_image (fun u _ v _ h ↦ xorPerm_injective n (mul_right_cancel h))]
  simp_rw [permInvDist_eq_sum_lt_pairs]; rw [Finset.sum_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (Finset.univ.filter fun p : Fin (2 ^ 0) × Fin (2 ^ 0) ↦ p.1 < p.2) = ∅ by
      ext ⟨a, b⟩; simp [Fin.eq_zero a, Fin.eq_zero b]]; simp
  · let pairs := Finset.univ.filter fun p : Fin (2 ^ n) × Fin (2 ^ n) ↦ p.1 < p.2
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hinner (p) (hp : p ∈ pairs) : (∑ v : Fin (2 ^ n),
        if (π⁻¹ * (xorPerm v * g)) p.2 < (π⁻¹ * (xorPerm v * g)) p.1 then 1 else 0) =
        2 ^ (n - 1) := by
      let a := g p.1; let b := g p.2
      have hba : b ≠ a := fun h ↦ ne_of_gt (Finset.mem_filter.mp hp).2 (g.injective h)
      let u : Fin (2 ^ n) := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩
      have hdouble := two_mul_sum_ite_lt_of_equiv (xorPerm u)
        (fun v ↦ (π⁻¹ * (xorPerm v * g)) p.2) (fun v ↦ (π⁻¹ * (xorPerm v * g)) p.1)
        (fun v h ↦ hba ((xorPerm v).injective (π⁻¹.injective h)))
        (fun v ↦ congrArg π.symm <| Fin.ext <| by
          simpa only [xorPerm_apply_val, u, Equiv.Perm.mul_apply] using xor_swap_right _ _ _)
        (fun v ↦ congrArg π.symm <| Fin.ext <| by
          simpa only [xorPerm_apply_val, u, Equiv.Perm.mul_apply] using xor_swap_left _ _ _)
      rw [Fintype.card_fin] at hdouble; omega
    change (∑ p ∈ pairs, _) = _; rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hpairs : 2 * pairs.card = (2 * 2 ^ (n - 1)) * (2 ^ n - 1) :=
      (two_mul_card_lt_pairs (2 ^ n)).trans (by rw [← hpow])
    rw [show pairs.card = 2 ^ (n - 1) * (2 ^ n - 1) by
      rw [mul_assoc] at hpairs; exact Nat.eq_of_mul_eq_mul_left (by omega) hpairs]
    rw [show (2 ^ (n - 1) * (2 ^ n - 1)) * 2 ^ (n - 1) =
      (2 ^ (n - 1) * 2 ^ (n - 1)) * (2 ^ n - 1) by ring, ← pow_add,
      show (n - 1) + (n - 1) = 2 * n - 2 by omega]
/-- **General Magic Number Theorem (Left Cosets)**: Bruhat distance sum across any left
coset of `ranaSubgroup n` equals `2 ^ (2 * n - 2) * (2 ^ n - 1)`. -/
theorem sum_leftCosetSet_permInvDist (n : ℕ) (g π : Equiv.Perm (Fin (2 ^ n))) :
    (∑ β ∈ leftCosetSet (ranaSubgroup n) g, permInvDist π β) =
      2 ^ (2 * n - 2) * (2 ^ n - 1) := by
  rw [leftCosetSet_ranaSubgroup_eq_image,
    Finset.sum_image (fun u _ v _ h ↦ xorPerm_injective n (mul_left_cancel h)),
    show (∑ v : Fin (2 ^ n), permInvDist π (g * xorPerm v)) =
      ∑ v : Fin (2 ^ n), permInvDist (g⁻¹ * π) (xorPerm v * 1) from
      Finset.sum_congr rfl fun v _ ↦ by
        have hm := permInvDist_mul_left g (g⁻¹ * π) (xorPerm v * 1)
        rwa [mul_inv_cancel_left, mul_one] at hm,
    ← Finset.sum_image (fun u _ v _ h ↦ xorPerm_injective n (mul_right_cancel h)),
    ← rightCosetSet_ranaSubgroup_eq_image]
  exact sum_rightCosetSet_permInvDist n 1 (g⁻¹ * π)
/-- Universal magic-number equality of intra-tet and inter-tet correlators on right cosets. -/
theorem magic_number_intra_eq_inter_rightCoset (n : ℕ) (gA gB π σ : Equiv.Perm (Fin (2 ^ n))) :
    let A := rightCosetSet (ranaSubgroup n) gA; let B := rightCosetSet (ranaSubgroup n) gB
    intraCorrelator A π = 2 ^ (2 * n - 2) * (2 ^ n - 1) ∧
    intraCorrelator A π = intraCorrelator A σ ∧ intraCorrelator A π = interCorrelator B π ∧
    interCorrelator B π = interCorrelator B σ := by
  simp [intraCorrelator_def, interCorrelator_def, sum_rightCosetSet_permInvDist]
/-- Universal magic-number equality of intra-tet and inter-tet correlators on left cosets. -/
theorem magic_number_intra_eq_inter_leftCoset (n : ℕ) (gA gB π σ : Equiv.Perm (Fin (2 ^ n))) :
    let A := leftCosetSet (ranaSubgroup n) gA; let B := leftCosetSet (ranaSubgroup n) gB
    intraCorrelator A π = 2 ^ (2 * n - 2) * (2 ^ n - 1) ∧
    intraCorrelator A π = intraCorrelator A σ ∧ intraCorrelator A π = interCorrelator B π ∧
    interCorrelator B π = interCorrelator B σ := by
  simp [intraCorrelator_def, interCorrelator_def, sum_leftCosetSet_permInvDist]
/-- Average-distance product formula matching the magic number at `D = 2 ^ n` (`n ≥ 1`). -/
theorem avg_dist_mul_card_eq_magic_number {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ n - 1) * 2 ^ n * 2 ^ n = 4 * (2 ^ (2 * n - 2) * (2 ^ n - 1)) := by
  have hpow : 2 ^ n * 2 ^ n = 4 * 2 ^ (2 * n - 2) := by
    rw [← pow_add, show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  calc (2 ^ n - 1) * 2 ^ n * 2 ^ n = (2 ^ n * 2 ^ n) * (2 ^ n - 1) := by ring
    _ = 4 * (2 ^ (2 * n - 2) * (2 ^ n - 1)) := by rw [hpow, mul_assoc]
/-- Magic numbers `12` ($S_4$), `112` ($S_8$), and `960` ($S_{16}$) on right and left cosets. -/
theorem magic_numbers_s4_s8_s16 (g₄ π₄ : Equiv.Perm (Fin 4)) (g₈ π₈ : Equiv.Perm (Fin 8))
    (g₁₆ π₁₆ : Equiv.Perm (Fin 16)) :
    intraCorrelator (rightCosetSet (ranaSubgroup 2) g₄) π₄ = 12 ∧
    interCorrelator (leftCosetSet (ranaSubgroup 2) g₄) π₄ = 12 ∧
    intraCorrelator (rightCosetSet (ranaSubgroup 3) g₈) π₈ = 112 ∧
    interCorrelator (leftCosetSet (ranaSubgroup 3) g₈) π₈ = 112 ∧
    intraCorrelator (rightCosetSet (ranaSubgroup 4) g₁₆) π₁₆ = 960 ∧
    interCorrelator (leftCosetSet (ranaSubgroup 4) g₁₆) π₁₆ = 960 := by
  simp only [intraCorrelator_def, interCorrelator_def, sum_rightCosetSet_permInvDist,
    sum_leftCosetSet_permInvDist]; decide
/-- Hamming-distance sum `2 ^ n * (2 ^ n - 1)` across any right coset of `ranaSubgroup n`. -/
theorem sum_rightCosetSet_hammingDist (n : ℕ) (g π : Equiv.Perm (Fin (2 ^ n))) :
    (∑ β ∈ rightCosetSet (ranaSubgroup n) g, hammingDist (⇑π) (⇑β)) =
      2 ^ n * (2 ^ n - 1) := by
  rw [rightCosetSet_ranaSubgroup_eq_image,
    Finset.sum_image (fun u _ v _ h ↦ xorPerm_injective n (mul_right_cancel h))]
  simp_rw [hammingDist, Finset.card_filter]; rw [Finset.sum_comm]
  have hinner (i : Fin (2 ^ n)) :
      (∑ v : Fin (2 ^ n), if π i ≠ (xorPerm v * g) i then 1 else 0) = 2 ^ n - 1 := by
    let v₀ : Fin (2 ^ n) := ⟨(g i).val ^^^ (π i).val, Nat.xor_lt_two_pow (g i).isLt (π i).isLt⟩
    have hiff (v : Fin (2 ^ n)) : (π i ≠ (xorPerm v * g) i) ↔ v ≠ v₀ :=
      not_congr ⟨fun h ↦ Fin.ext <| Nat.eq_of_testBit_eq fun k ↦ by
        have hk := congrArg (·.testBit k) (Fin.ext_iff.mp h)
        simp only [Equiv.Perm.mul_apply, xorPerm_apply_val, Nat.testBit_xor] at hk
        simp only [v₀, Nat.testBit_xor, hk]
        cases (g i).val.testBit k <;> cases v.val.testBit k <;> rfl,
      fun h ↦ by
        subst h; refine Fin.ext (Nat.eq_of_testBit_eq fun k ↦ ?_)
        simp only [Equiv.Perm.mul_apply, xorPerm_apply_val, v₀, Nat.testBit_xor]
        cases (g i).val.testBit k <;> cases (π i).val.testBit k <;> rfl⟩
    simp_rw [hiff, ← Finset.card_filter]
    rw [show (Finset.univ.filter fun v : Fin (2 ^ n) ↦ v ≠ v₀) = Finset.univ.erase v₀ by ext; simp,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
  simp_rw [hinner]; rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
/-- Hamming coset sums `12` ($S_4$), `56 ≠ 112` ($S_8$), and `240` ($S_{16}$). -/
theorem hamming_ne_invDist_ranaSubgroup_three :
    (∑ β ∈ rightCosetSet (ranaSubgroup 2) 1,
      hammingDist (⇑(1 : Equiv.Perm (Fin 4))) (⇑β)) = 12 ∧
    (∑ β ∈ rightCosetSet (ranaSubgroup 3) 1,
      hammingDist (⇑(1 : Equiv.Perm (Fin 8))) (⇑β)) = 56 ∧
    (∑ β ∈ rightCosetSet (ranaSubgroup 4) 1,
      hammingDist (⇑(1 : Equiv.Perm (Fin 16))) (⇑β)) = 240 ∧
    (∑ β ∈ rightCosetSet (ranaSubgroup 3) 1,
      hammingDist (⇑(1 : Equiv.Perm (Fin 8))) (⇑β)) ≠
      (∑ β ∈ rightCosetSet (ranaSubgroup 3) 1, permInvDist 1 β) := by
  rw [sum_rightCosetSet_hammingDist 2 1 1, sum_rightCosetSet_hammingDist 3 1 1,
    sum_rightCosetSet_hammingDist 4 1 1, sum_rightCosetSet_permInvDist 3 1 1]; decide

end Papers.arxiv_2304_09830
