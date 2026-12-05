module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A, Naveen Palanivel, "A
   study on $A_\alpha$-spectrum and $A_\alpha$-energy of unitary addition Cayley graphs",
   arXiv:2304.02905, https://arxiv.org/abs/2304.02905. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02905.Defs
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import PaperLib.LinearAlgebra.Matrix.KoenigRados
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Combinatorics.SpectralGraph.SignedSpectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.Data.ZMod.LocalStructure
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.ZMod.FinEquiv

/-!
# Spectral and Matrix Preliminaries from Ilić, Weyl, Schur, Coronal, and Bapat

Formalizes Sections 1–2 preliminaries from `UACG.tex`:
- Theorems 2.4–2.5 (`unitaryCayleyGraph_energy_eq`, `unitaryCayleyGraph_compl_energy_eq`)
- Theorem 2.6 (`le_eigenvalues₀_of_add`, `eigenvalues₀_le_of_add`, `weyl_eigenvalues₀_fin`)
- Left-circulant, Schur, coronal, and Kronecker identities (`charpoly_leftCirculant_real`,
  `leftCirculant_spectrum_real_odd`, `det_fromBlocks_of_isUnit₁₁`, `det_fromBlocks_of_isUnit₂₂`,
  `coronal_const_rowSum`, `det_sub_smul_allOnes_of_isUnit`, `det_sub_smul_add_const_matrix`,
  `charpoly_kronecker_of_isSymm`; `UACG.tex:324` writes `X` for `M_4`, formalized with `M_4`).
-/

public section

open scoped BigOperators Matrix Polynomial Kronecker

namespace Papers.arxiv_2304_02905

/-! ### 1. Unitary Cayley Graph Spectrum and Energy -/

section UnitaryCayleyEnergy

/-- Under `ZMod.finEquiv n : Fin n ≃+* ZMod n`, the adjacency matrix of
`SimpleGraph.unitaryCayleyGraph n` (`2 ≤ n`) equals `Matrix.rowCirculant c` with
`c j = if IsUnit ((j : ℕ) : ZMod n) then 1 else 0`. -/
theorem unitaryCayleyGraph_adjMatrix_eq_rowCirculant {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (R : Type*) [Semiring R] :
    Matrix.reindex (ZMod.finEquiv n).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm
        ((SimpleGraph.unitaryCayleyGraph n).adjMatrix R) =
      Matrix.rowCirculant
        (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : R) else 0) := by
  ext i j
  have h : IsUnit ((ZMod.finEquiv n).toEquiv i - (ZMod.finEquiv n).toEquiv j) ↔
      IsUnit (((j - i : Fin n) : ℕ) : ZMod n) := by
    change IsUnit (ZMod.finEquiv n i - ZMod.finEquiv n j) ↔ _
    rw [← ZMod.finEquiv_apply, map_sub, ← neg_sub, IsUnit.neg_iff]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    SimpleGraph.adjMatrix_apply, Matrix.rowCirculant_apply,
    SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega : n ≠ 1), h]

/-- DFT eigenvalues of `c j = 1_{IsUnit (j : ZMod n)}` equal `ZMod.intRamanujanSum n (-r.val)`. -/
theorem unitaryCayleyGraph_eigenvalues_eq_ramanujanSum {n : ℕ} [NeZero n] (r : Fin n) :
    Matrix.dftCirculantEigenvalue
        (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℂ) else 0) r =
      (ZMod.intRamanujanSum n (-(r.val : ℤ)) : ℂ) := by
  have h1 : Matrix.dftCirculantEigenvalue
      (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℂ) else 0) r =
      ZMod.ramanujanSum n (-((r.val : ℕ) : ZMod n)) := by
    rw [Matrix.dftCirculantEigenvalue_def, ZMod.ramanujanSum_eq_sum_ite_isUnit]
    refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun j ↦ ?_
    change _ = if IsUnit (ZMod.finEquiv n j) then
      ZMod.stdAddChar (-((r.val : ℕ) : ZMod n) * ZMod.finEquiv n j) else 0
    rw [ZMod.finEquiv_apply]
    split_ifs with hj
    · have harg : ((-(↑(j : ℕ) * ↑(r.val : ℕ) : ℤ) : ℤ) : ZMod n) =
          -((r.val : ℕ) : ZMod n) * ((j : ℕ) : ZMod n) := by push_cast; ring
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      rw [one_mul, ← harg, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
    · simp
  rw [h1, ZMod.ramanujanSum_neg, ZMod.ramanujanSum_natCast_eq_intRamanujanSum,
    ZMod.intRamanujanSum_neg_right]

/-- Positive-argument variant of `unitaryCayleyGraph_eigenvalues_eq_ramanujanSum`. -/
theorem unitaryCayleyGraph_eigenvalues_eq_ramanujanSum_val {n : ℕ} [NeZero n] (r : Fin n) :
    Matrix.dftCirculantEigenvalue
        (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℂ) else 0) r =
      (ZMod.intRamanujanSum n (r.val : ℤ) : ℂ) := by
  rw [unitaryCayleyGraph_eigenvalues_eq_ramanujanSum, ZMod.intRamanujanSum_neg_right]

private lemma intRamanujanSum_val_chineseRemainder {m k : ℕ} [NeZero m] [NeZero k]
    (hcop : m.Coprime k) (a : ZMod (m * k)) :
    ZMod.intRamanujanSum (m * k) a.val =
      ZMod.intRamanujanSum m (ZMod.chineseRemainder hcop a).1.val *
        ZMod.intRamanujanSum k (ZMod.chineseRemainder hcop a).2.val := by
  have hmod {d : ℕ} [NeZero d] (b : ZMod d) (hb : ((a.val : ℕ) : ZMod d) = b) :
      ZMod.intRamanujanSum d (a.val : ℤ) = ZMod.intRamanujanSum d (b.val : ℤ) := by
    have h2 : (a.val : ℤ) % (d : ℤ) = (b.val : ℤ) % (d : ℤ) :=
      (ZMod.intCast_eq_intCast_iff' _ _ _).mp (by simpa [ZMod.natCast_zmod_val] using hb)
    rw [← ZMod.intRamanujanSum_emod d (a.val : ℤ), h2, ZMod.intRamanujanSum_emod]
  rw [ZMod.intRamanujanSum_mul_of_coprime hcop (a.val : ℤ),
    hmod (ZMod.chineseRemainder hcop a).1 (by simp [ZMod.chineseRemainder, ZMod.castHom_apply]),
    hmod (ZMod.chineseRemainder hcop a).2 (by simp [ZMod.chineseRemainder, ZMod.castHom_apply])]

private lemma sum_comp_intRamanujanSum_aux (g : ℤ → ℝ) (hg_mul : ∀ x y : ℤ, g (x * y) = g x * g y)
    (f : ℕ → ℝ) (hf_pp : ∀ p k : ℕ, p.Prime → 1 ≤ k → ∀ [NeZero (p ^ k)],
      ∑ a : ZMod (p ^ k), g (ZMod.intRamanujanSum (p ^ k) a.val) = f (p ^ k))
    (hf_mul : ∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → f (a * b) = f a * f b)
    (hf_one : f 1 = g 1) :
    ∀ n : ℕ, [NeZero n] → ∑ a : ZMod n, g (ZMod.intRamanujanSum n a.val) = f n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro _; rcases eq_or_ne n 1 with rfl | hn1
    · simp [hf_one]
    · obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨k, m, hp_ndvd, hnm⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (NeZero.pos n).ne' p hp.1.ne_one
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hp_ndvd (by simpa [hk0, hnm] using hp.2)
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hnm ▸ NeZero.pos n)
      have hcop : (p ^ k).Coprime m := (hp.1.coprime_iff_not_dvd.mpr hp_ndvd).pow_left k
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.1.ne_zero⟩; have : NeZero m := ⟨hm_pos.ne'⟩
      subst hnm
      rw [Fintype.sum_equiv (ZMod.chineseRemainder hcop).toEquiv _
          (fun bc ↦ g (ZMod.intRamanujanSum (p ^ k) bc.1.val) *
            g (ZMod.intRamanujanSum m bc.2.val)) fun a ↦ by
          dsimp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
          rw [intRamanujanSum_val_chineseRemainder hcop a, hg_mul], Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, hf_pp p k hp.1 hk_pos,
        ih m (by have := Nat.one_lt_pow hk_pos.ne' hp.1.one_lt; nlinarith),
        ← hf_mul (p ^ k) m hcop (pow_pos hp.1.pos k) hm_pos]

private lemma sum_intRamanujanSum_prime_pow_real {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime)
    (hk : 1 ≤ k) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod (p ^ k)), (ZMod.intRamanujanSum (p ^ k) a.val : ℝ) =
      -((p ^ k).totient : ℝ) := by
  have hsum0 : ∑ a : ZMod (p ^ k), (ZMod.intRamanujanSum (p ^ k) a.val : ℝ) = 0 := by
    apply Complex.ofReal_injective; push_cast
    rw [Finset.sum_congr rfl fun a _ ↦ (ZMod.ramanujanSum_eq_intRamanujanSum_val (p ^ k) a).symm,
      ZMod.sum_ramanujanSum, ite_eq_right_iff.mpr fun h ↦
        absurd h (Nat.one_lt_pow (by omega : k ≠ 0) hp.one_lt).ne']
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (p ^ k))),
    ZMod.val_zero, Nat.cast_zero, ZMod.intRamanujanSum_zero_right, Int.cast_natCast] at hsum0
  linarith

private lemma intRamanujanSum_prime_pow_cases {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime)
    (hk : 1 ≤ k) {a : ZMod (p ^ k)} (ha : a ≠ 0) :
    ZMod.intRamanujanSum (p ^ k) a.val = 0 ∨
      ZMod.intRamanujanSum (p ^ k) a.val = -((p ^ (k - 1) : ℕ) : ℤ) := by
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h ↦
    ha (ZMod.val_injective _ (h.trans ZMod.val_zero.symm))
  obtain ⟨r, hr_le, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right a.val (p ^ k))
  have hr_lt : r < k := by
    by_contra hge
    have hdvd := Nat.gcd_dvd_left a.val (p ^ k)
    rw [hgcd, show r = k by omega] at hdvd
    exact absurd (Nat.le_of_dvd ha_pos hdvd) (not_le.mpr (ZMod.val_lt a))
  have hh := ZMod.intRamanujanSum_eq_holder (N := p ^ k) (a.val : ℤ)
  rw [show p ^ k / Int.gcd (a.val : ℤ) ((p ^ k : ℕ) : ℤ) = p ^ (k - r) by
    rw [Int.gcd_natCast_natCast, hgcd, Nat.pow_div hr_le hp.pos]] at hh
  rcases Nat.lt_or_eq_of_le (show r ≤ k - 1 by omega) with hr1 | rfl
  · left; rw [hh, ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
      ite_eq_right_iff.mpr fun h ↦ by omega]; simp
  · right; rw [hh, show k - (k - 1) = 1 by omega, pow_one, ArithmeticFunction.moebius_apply_prime
      hp, Nat.totient_prime_pow hp hk, Nat.totient_prime hp,
      Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]; ring

private lemma sum_comp_intRamanujanSum_prime_pow_of_const {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 1 ≤ k) (g : ℤ → ℝ) (hg0 : g 0 = 0) (c : ℝ)
    (hgn : g (-((p ^ (k - 1) : ℕ) : ℤ)) = c) :
    ∑ a : ZMod (p ^ k), g (ZMod.intRamanujanSum (p ^ k) a.val) =
      g ((p ^ k).totient : ℤ) + c * ((p : ℝ) - 1) := by
  have hne0 : (p ^ (k - 1) : ℝ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have herase : ∑ a ∈ Finset.univ.erase (0 : ZMod (p ^ k)),
      g (ZMod.intRamanujanSum (p ^ k) a.val) = (-c / (p ^ (k - 1) : ℝ)) *
        ∑ a ∈ Finset.univ.erase (0 : ZMod (p ^ k)), (ZMod.intRamanujanSum (p ^ k) a.val : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rcases intRamanujanSum_prime_pow_cases hp hk (Finset.ne_of_mem_erase ha) with hz | hneg
    · rw [hz, hg0]; simp
    · rw [hneg, hgn]; push_cast; field_simp
  have hphi : ((p ^ k).totient : ℝ) = (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) := by
    rw [Nat.totient_prime_pow hp hk]; push_cast [hp.pos]; rfl
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (p ^ k))), ZMod.val_zero,
    Nat.cast_zero, ZMod.intRamanujanSum_zero_right, herase,
    sum_intRamanujanSum_prime_pow_real hp hk, hphi]; field_simp

/-- Total absolute Ramanujan sum over `ZMod n` (`[NeZero n]`):
`∑ a : ZMod n, |c(n, a)| = 2 ^ ω(n) * φ(n)`. -/
theorem sum_abs_intRamanujanSum_eq_two_pow_mul_totient {n : ℕ} [NeZero n] :
    ∑ a : ZMod n, |(ZMod.intRamanujanSum n a.val : ℝ)| =
      (2 : ℝ) ^ n.primeFactors.card * (n.totient : ℝ) :=
  sum_comp_intRamanujanSum_aux (fun z ↦ |(z : ℝ)|) (fun x y ↦ by push_cast; exact abs_mul _ _)
    (fun m ↦ (2 : ℝ) ^ m.primeFactors.card * (m.totient : ℝ))
    (fun p k hp hk _ ↦ by
      rw [sum_comp_intRamanujanSum_prime_pow_of_const hp hk (fun z ↦ |(z : ℝ)|) (by simp)
          ((p ^ (k - 1) : ℕ) : ℝ) (by push_cast; simp),
        Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors, Finset.card_singleton,
        pow_one, Nat.totient_prime_pow hp hk, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      push_cast [hp.pos]; ring)
    (fun a b hcop ha hb ↦ by
      rw [Nat.primeFactors_mul ha.ne' hb.ne',
        Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop),
        Nat.totient_mul hcop, pow_add, Nat.cast_mul]; ring) (by simp) n

private lemma energy_of_rowCirculant_zmod {n : ℕ} [NeZero n] (G : SimpleGraph (ZMod n))
    [DecidableRel G.Adj] (c : Fin n → ℝ) (f : ZMod n → ℝ)
    (hadj : Matrix.reindex (ZMod.finEquiv n).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm
      (G.adjMatrix ℝ) = Matrix.rowCirculant c)
    (hf : ∀ r : Fin n, Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ c) r =
        Complex.ofReal (f (ZMod.finEquiv n r))) :
    G.energy = ∑ a : ZMod n, |f a| := by
  have hrc : (Matrix.rowCirculant c).charpoly =
      ∏ r : Fin n, (Polynomial.X - Polynomial.C (f (ZMod.finEquiv n r))) := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [← Matrix.charpoly_map (Matrix.rowCirculant c) Complex.ofRealHom]
    change ((Matrix.rowCirculant c).map Complex.ofReal).charpoly = _
    rw [Matrix.rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mul,
      Matrix.charpoly_diagonal, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [hf r]
  rw [SimpleGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def,
    show (G.adjMatrix ℝ).charpoly = ∏ r : Fin n,
        (Polynomial.X - Polynomial.C (f (ZMod.finEquiv n r))) by
      rw [← Matrix.charpoly_reindex (ZMod.finEquiv n).toEquiv.symm, hadj, hrc],
    Polynomial.roots_prod _ _ (Polynomial.monic_prod_of_monic Finset.univ _
      fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
    Function.comp_def, ← Finset.sum_eq_multiset_sum]
  exact Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun _ ↦ rfl

/-- Energy of `SimpleGraph.unitaryCayleyGraph n` for `2 ≤ n`:
`2 ^ n.primeFactors.card * n.totient` (Ilić 2009). -/
theorem unitaryCayleyGraph_energy_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n).energy =
      (2 : ℝ) ^ n.primeFactors.card * (n.totient : ℝ) := by
  rw [energy_of_rowCirculant_zmod _ _ (fun a : ZMod n ↦ (ZMod.intRamanujanSum n a.val : ℝ))
      (unitaryCayleyGraph_adjMatrix_eq_rowCirculant hn ℝ) fun r ↦ by
        rw [show Complex.ofReal ∘
              (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℝ) else 0) =
            fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℂ) else 0 by
            ext j; simp only [Function.comp_apply]; split_ifs <;> simp,
          unitaryCayleyGraph_eigenvalues_eq_ramanujanSum_val, ZMod.finEquiv_apply,
          ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]; rfl,
    sum_abs_intRamanujanSum_eq_two_pow_mul_totient]

end UnitaryCayleyEnergy

/-! ### 2. Energy of the Complement of the Unitary Cayley Graph -/

section UnitaryCayleyComplEnergy

private lemma abs_neg_one_sub_sub_abs (m : ℤ) :
    |(-1 : ℝ) - (m : ℝ)| - |(m : ℝ)| = if 0 ≤ m then (1 : ℝ) else -1 := by
  rcases le_or_gt (0 : ℤ) m with hm | hm
  · have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hmR, ite_eq_left_iff.mpr (by omega)]; ring
  · have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rw [ite_eq_right_iff.mpr (by omega), abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
    ring

private lemma sum_sign_intRamanujanSum_eq {n : ℕ} [NeZero n] :
    ∑ a : ZMod n, (if 0 ≤ ZMod.intRamanujanSum n a.val then (1 : ℝ) else -1) =
      (n : ℝ) - (∏ p ∈ n.primeFactors, (p : ℝ)) + ∏ p ∈ n.primeFactors, (2 - (p : ℝ)) := by
  have h1 (z : ℤ) : (if 0 ≤ z then (1 : ℝ) else -1) =
      1 - (if z = 0 then (0 : ℝ) else 1) + (z.sign : ℝ) := by
    rcases Int.lt_trichotomy z 0 with h | rfl | h
    · simp [not_le.mpr h, h.ne, Int.sign_eq_neg_one_of_neg h]
    · simp
    · simp [h.le, h.ne', Int.sign_eq_one_of_pos h]
  have hnz : ∑ a : ZMod n, (if ZMod.intRamanujanSum n a.val = 0 then (0 : ℝ) else 1) =
      ∏ p ∈ n.primeFactors, (p : ℝ) :=
    sum_comp_intRamanujanSum_aux (fun z ↦ if z = 0 then (0 : ℝ) else 1)
      (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy])
      (fun m ↦ ∏ p ∈ m.primeFactors, (p : ℝ)) (fun p k hp hk _ ↦ by
        have hne : -((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 :=
          Int.neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
        rw [sum_comp_intRamanujanSum_prime_pow_of_const hp hk
            (fun z ↦ if z = 0 then (0 : ℝ) else 1) (by simp) 1 (ite_eq_right_iff.mpr (by tauto)),
          ite_eq_right_iff.mpr fun h ↦ absurd h
            (Int.natCast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos k)).ne'),
          Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]; ring)
      (fun a b hcop ha hb ↦ by rw [Nat.primeFactors_mul ha.ne' hb.ne',
        Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]) (by simp) n
  have hsgn : ∑ a : ZMod n, ((ZMod.intRamanujanSum n a.val).sign : ℝ) =
      ∏ p ∈ n.primeFactors, (2 - (p : ℝ)) :=
    sum_comp_intRamanujanSum_aux (fun z ↦ (z.sign : ℝ)) (fun x y ↦ by
        rw [Int.sign_mul, Int.cast_mul]) (fun m ↦ ∏ p ∈ m.primeFactors, (2 - (p : ℝ)))
      (fun p k hp hk _ ↦ by
        rw [sum_comp_intRamanujanSum_prime_pow_of_const hp hk (fun z ↦ (z.sign : ℝ)) (by simp)
            (-1) (by rw [Int.sign_eq_neg_one_of_neg
              (Int.neg_neg_of_pos (Int.natCast_pos.mpr (pow_pos hp.pos _)))]; norm_num),
          Int.sign_eq_one_of_pos (Int.natCast_pos.mpr (Nat.totient_pos.mpr (pow_pos hp.pos k))),
          Int.cast_one, Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors,
          Finset.prod_singleton]; ring)
      (fun a b hcop ha hb ↦ by rw [Nat.primeFactors_mul ha.ne' hb.ne',
        Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]) (by simp) n
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, hnz, hsgn]

/-- Energy of the complement `(SimpleGraph.unitaryCayleyGraph n)ᶜ` for `2 ≤ n` (Ilić 2009). -/
theorem unitaryCayleyGraph_compl_energy_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n)ᶜ.energy =
      2 * ((n : ℝ) - 1) + ((2 : ℝ) ^ n.primeFactors.card - 2) * (n.totient : ℝ) -
        (∏ p ∈ n.primeFactors, (p : ℝ)) + ∏ p ∈ n.primeFactors, (2 - (p : ℝ)) := by
  let c₀ : Fin n → ℝ := fun j ↦ if IsUnit ((j : ℕ) : ZMod n) then 1 else 0
  let c₁ : Fin n → ℝ := fun j ↦ (if j = 0 then (0 : ℝ) else 1) - c₀ j
  have hadj : Matrix.reindex (ZMod.finEquiv n).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm
      ((SimpleGraph.unitaryCayleyGraph n)ᶜ.adjMatrix ℝ) = Matrix.rowCirculant c₁ := by
    ext i j
    have hne : (ZMod.finEquiv n).toEquiv i ≠ (ZMod.finEquiv n).toEquiv j ↔ j - i ≠ 0 := by
      change ZMod.finEquiv n i ≠ ZMod.finEquiv n j ↔ _
      rw [ne_eq, (ZMod.finEquiv n).injective.eq_iff, eq_comm, sub_ne_zero]
    have hu : IsUnit ((ZMod.finEquiv n).toEquiv i - (ZMod.finEquiv n).toEquiv j) ↔
        IsUnit (((j - i : Fin n) : ℕ) : ZMod n) := by
      change IsUnit (ZMod.finEquiv n i - ZMod.finEquiv n j) ↔ _
      rw [← ZMod.finEquiv_apply, map_sub, ← neg_sub, IsUnit.neg_iff]
    have : Nontrivial (ZMod n) := ZMod.nontrivial_of_two_le hn
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      SimpleGraph.adjMatrix_apply, Matrix.rowCirculant_apply, SimpleGraph.compl_adj,
      SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega : n ≠ 1), c₁, c₀, hne, hu]
    by_cases hji : j - i = 0 <;> [simp [hji];
      (by_cases hunit : IsUnit (((j - i : Fin n) : ℕ) : ZMod n) <;> simp [hji, hunit])]
  let f (a : ZMod n) : ℝ := if a = 0 then (n : ℝ) - 1 - (ZMod.intRamanujanSum n a.val : ℝ)
    else -1 - (ZMod.intRamanujanSum n a.val : ℝ)
  have henergy : (SimpleGraph.unitaryCayleyGraph n)ᶜ.energy = ∑ a : ZMod n, |f a| := by
    refine energy_of_rowCirculant_zmod _ c₁ f hadj fun r ↦ ?_
    rw [show Complex.ofReal ∘ c₁ = (fun j : Fin n ↦ if j = 0 then (0 : ℂ) else 1) -
          (fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℂ) else 0) by
        ext j; simp only [Function.comp_apply, Pi.sub_apply, c₁, c₀]; split_ifs <;> simp,
      Matrix.dftCirculantEigenvalue_sub, Matrix.dftCirculantEigenvalue_const_one_off_diag,
      unitaryCayleyGraph_eigenvalues_eq_ramanujanSum_val]
    dsimp only [f]
    simp only [show ZMod.finEquiv n r = 0 ↔ r = 0 from by
        rw [← map_zero (ZMod.finEquiv n), (ZMod.finEquiv n).injective.eq_iff],
      show (ZMod.finEquiv n r).val = r.val from by
        rw [ZMod.finEquiv_apply, ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]]
    by_cases hr : r = 0 <;> simp [hr]
  have h0z : ZMod.intRamanujanSum n (0 : ZMod n).val = n.totient := by
    simp [ZMod.val_zero, ZMod.intRamanujanSum_zero_right]
  have h0_abs : |f 0| = (n : ℝ) - 1 - (n.totient : ℝ) := by
    have hle : (n.totient : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
      exact_mod_cast Nat.le_sub_one_of_lt (Nat.totient_lt n (by omega))
    dsimp only [f]; rw [ite_eq_left_iff.mpr (by tauto), h0z, Int.cast_natCast,
      abs_of_nonneg (by linarith)]
  have herase : ∑ a ∈ Finset.univ.erase (0 : ZMod n), |f a| =
      ∑ a ∈ Finset.univ.erase (0 : ZMod n), (|(ZMod.intRamanujanSum n a.val : ℝ)| +
        if 0 ≤ ZMod.intRamanujanSum n a.val then (1 : ℝ) else -1) :=
    Finset.sum_congr rfl fun a ha ↦ by
      dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase ha)]
      linarith [abs_neg_one_sub_sub_abs (ZMod.intRamanujanSum n a.val)]
  have hsum_abs : ∑ a ∈ Finset.univ.erase (0 : ZMod n), |(ZMod.intRamanujanSum n a.val : ℝ)| =
      (2 : ℝ) ^ n.primeFactors.card * (n.totient : ℝ) - (n.totient : ℝ) := by
    have hs := sum_abs_intRamanujanSum_eq_two_pow_mul_totient (n := n)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)), h0z,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at hs; linarith
  have hsum_sign : ∑ a ∈ Finset.univ.erase (0 : ZMod n),
      (if 0 ≤ ZMod.intRamanujanSum n a.val then (1 : ℝ) else -1) =
      (n : ℝ) - (∏ p ∈ n.primeFactors, (p : ℝ)) + ∏ p ∈ n.primeFactors, (2 - (p : ℝ)) - 1 := by
    have hs := sum_sign_intRamanujanSum_eq (n := n)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)), h0z,
      ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg n.totient) h] at hs; linarith
  rw [henergy, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)), h0_abs,
    herase, Finset.sum_add_distrib, hsum_abs, hsum_sign]; ring

end UnitaryCayleyComplEnergy

/-! ### 3. Descending Weyl Inequalities -/

section WeylInequalities

/-- Lower descending Weyl inequality for `eigenvalues₀` of Hermitian `M = M₁ + M₂`
(Favaron–Mahéo–Saclé 1993). -/
theorem le_eigenvalues₀_of_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M M₁ M₂ : Matrix ι ι ℝ} (hM_eq : M = M₁ + M₂) (hM : M.IsHermitian)
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (i : Fin (Fintype.card ι)) {j : ℕ} (hij : i.val + j < Fintype.card ι) :
    hM₁.eigenvalues₀ ⟨i.val + j, hij⟩ +
        hM₂.eigenvalues₀ ⟨Fintype.card ι - 1 - j, by omega⟩ ≤
      hM.eigenvalues₀ i := by
  subst hM_eq; rw [← hM₁.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨i.val + j, hij⟩,
    ← hM₂.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨Fintype.card ι - 1 - j, by omega⟩,
    ← hM.eigenvaluesInc_rev_eq_eigenvalues₀ i]
  have hle := hM₁.le_eigenvaluesInc_add hM₂ hM i.rev ⟨j, by omega⟩
    (by simp only [Fin.le_def, Fin.val_rev]; omega)
  rwa [show (⟨i.rev.val - (⟨j, by omega⟩ : Fin (Fintype.card ι)).val, by have := i.rev.2; omega⟩ :
      Fin (Fintype.card ι)) = (⟨i.val + j, hij⟩ : Fin (Fintype.card ι)).rev from
      Fin.ext (by simp [Fin.val_rev]; omega),
    show (⟨j, by omega⟩ : Fin (Fintype.card ι)) = (⟨Fintype.card ι - 1 - j, by omega⟩ :
      Fin (Fintype.card ι)).rev from Fin.ext (by simp [Fin.val_rev]; omega)] at hle

/-- Upper descending Weyl inequality for `eigenvalues₀` of Hermitian `M = M₁ + M₂`
(Favaron–Mahéo–Saclé 1993). -/
theorem eigenvalues₀_le_of_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M M₁ M₂ : Matrix ι ι ℝ} (hM_eq : M = M₁ + M₂) (hM : M.IsHermitian)
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (i : Fin (Fintype.card ι)) {j : ℕ} (hji : j ≤ i.val) :
    hM.eigenvalues₀ i ≤
      hM₁.eigenvalues₀ ⟨i.val - j, by have := i.2; omega⟩ +
        hM₂.eigenvalues₀ ⟨j, by have := i.2; omega⟩ := by
  subst hM_eq; rw [← hM.eigenvaluesInc_rev_eq_eigenvalues₀ i,
    ← hM₁.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨i.val - j, by have := i.2; omega⟩,
    ← hM₂.eigenvaluesInc_rev_eq_eigenvalues₀ ⟨j, by have := i.2; omega⟩]
  have hij : i.rev.val + j < Fintype.card ι := by simp only [Fin.val_rev]; omega
  have hle := hM₁.eigenvaluesInc_add_le hM₂ hM i.rev hij
  rwa [show (⟨i.rev.val + j, hij⟩ : Fin (Fintype.card ι)) = (⟨i.val - j, by have := i.2; omega⟩ :
      Fin (Fintype.card ι)).rev from Fin.ext (by simp [Fin.val_rev]; omega),
    show (⟨Fintype.card ι - 1 - j, by have := i.2; omega⟩ : Fin (Fintype.card ι)) =
      (⟨j, by have := i.2; omega⟩ : Fin (Fintype.card ι)).rev from
      Fin.ext (by simp [Fin.val_rev]; omega)] at hle

/-- Descending Weyl inequalities specialized to `Fin n` matrices. -/
theorem weyl_eigenvalues₀_fin {n : ℕ} {M M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM_eq : M = M₁ + M₂) (hM : M.IsHermitian) (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (i : Fin n) {j : ℕ} (hji : j ≤ i.val) (hij : i.val + j < n) :
    hM₁.eigenvalues₀ ⟨i.val + j, by simp [hij]⟩ +
        hM₂.eigenvalues₀ ⟨n - 1 - j, by simp; omega⟩ ≤
      hM.eigenvalues₀ ⟨i.val, by simp [i.isLt]⟩ ∧
    hM.eigenvalues₀ ⟨i.val, by simp [i.isLt]⟩ ≤
      hM₁.eigenvalues₀ ⟨i.val - j, by simp; omega⟩ + hM₂.eigenvalues₀ ⟨j, by simp; omega⟩ := by
  refine ⟨?_, ?_⟩
  · simpa using le_eigenvalues₀_of_add hM_eq hM hM₁ hM₂ ⟨i.val, by simp [i.isLt]⟩ (by simp [hij])
  · simpa using eigenvalues₀_le_of_add hM_eq hM hM₁ hM₂ ⟨i.val, by simp [i.isLt]⟩ hji

end WeylInequalities

/-! ### 4. Left-Circulant Eigenvalues -/

section LeftCirculantSpectrum

private def negPermMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  (1 : Matrix (Fin n) (Fin n) R).submatrix (- ·) id

private lemma negPermMatrix_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) :
    negPermMatrix n R i j = if -i = j then 1 else 0 := by simp [negPermMatrix, Matrix.one_apply]

private lemma negPermMatrix_mul_dftMatrix (n : ℕ) [NeZero n] :
    negPermMatrix n ℂ * Matrix.dftMatrix n = Matrix.dftMatrix n * negPermMatrix n ℂ := by
  ext i k
  have harg (a b : Fin n) :
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (n : ℂ)) =
        ZMod.stdAddChar (-(((a : ℕ) : ZMod n) * ((b : ℕ) : ZMod n))) := by
    rw [show -(((a : ℕ) : ZMod n) * ((b : ℕ) : ZMod n)) =
        (((-(↑(a : ℕ) * ↑(b : ℕ) : ℤ) : ℤ) : ZMod n)) by push_cast; rfl, ZMod.stdAddChar_coe]
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    congr 1; push_cast; ring
  rw [show (negPermMatrix n ℂ * Matrix.dftMatrix n) i k = Matrix.dftMatrix n (-i) k by
      simp [Matrix.mul_apply, negPermMatrix_apply],
    show (Matrix.dftMatrix n * negPermMatrix n ℂ) i k = Matrix.dftMatrix n i (-k) by
      rw [Matrix.mul_apply, show (∑ j : Fin n, Matrix.dftMatrix n i j * negPermMatrix n ℂ j k) =
          ∑ j : Fin n, if j = -k then Matrix.dftMatrix n i j else 0 from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [negPermMatrix_apply]; by_cases h : j = -k
          · simp [h]
          · simp [h, show -j ≠ k from fun h0 ↦ h (neg_eq_iff_eq_neg.mp h0)],
        Finset.sum_ite_eq']; simp,
    Matrix.dftMatrix_apply, Matrix.dftMatrix_apply, harg (-i) k, harg i (-k)]
  congr 2; simp only [← ZMod.finEquiv_apply, map_neg, neg_mul, mul_neg, neg_neg]

private lemma dftMatrix_conjTranspose_mul_leftCirculant_mul_dftMatrix {n : ℕ} [NeZero n]
    (s : Fin n → ℝ) :
    (Matrix.dftMatrix n)ᴴ * (Matrix.leftCirculant s).map Complex.ofReal * Matrix.dftMatrix n =
      negPermMatrix n ℂ *
        Matrix.diagonal (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)) := by
  rw [show (Matrix.leftCirculant s).map Complex.ofReal =
      negPermMatrix n ℂ * Matrix.rowCirculant (Complex.ofReal ∘ s) from by
      ext i j; simp [Matrix.leftCirculant_apply, Matrix.mul_apply, negPermMatrix_apply,
        Matrix.rowCirculant_apply, sub_neg_eq_add, add_comm],
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.rowCirculant_mul_dftMatrix,
    ← Matrix.mul_assoc (negPermMatrix n ℂ), negPermMatrix_mul_dftMatrix,
    Matrix.mul_assoc (Matrix.dftMatrix n), ← Matrix.mul_assoc (Matrix.dftMatrix n)ᴴ,
    Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mul]

private lemma val_neg_fin {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) : (-i).val = n - i.val := by
  rw [Fin.val_neg]; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simpa using h)) hi

private lemma neg_fin_eq_self_iff {n : ℕ} [NeZero n] (i : Fin n) :
    -i = i ↔ i.val = 0 ∨ (Even n ∧ i.val = n / 2) := by
  by_cases hi : i = 0
  · subst hi; simp
  · have : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext (by simpa using h))
    rw [Fin.ext_iff, val_neg_fin hi]
    exact ⟨fun h ↦ Or.inr ⟨⟨i.val, by omega⟩, by omega⟩,
      fun h ↦ by rcases h with h0 | ⟨⟨k, hk⟩, hik⟩ <;> omega⟩

private def leftCircEquiv (n : ℕ) [NeZero n] :
    {i : Fin n // -i = i} ⊕ (Fin 2 × {k : Fin n // 1 ≤ k.val ∧ 2 * k.val < n}) ≃ Fin n where
  toFun
    | Sum.inl a => a.1 | Sum.inr (0, k) => k.1 | Sum.inr (1, k) => -k.1
  invFun i :=
    if h : -i = i then Sum.inl ⟨i, h⟩
    else if h2 : 2 * i.val < n then Sum.inr (0, ⟨i, Nat.pos_of_ne_zero fun h0 ↦
      h (by have hi0 : i = 0 := Fin.ext (by simpa using h0); rw [hi0, neg_zero]), h2⟩)
    else Sum.inr (1, ⟨-i, by
      have hi0 : i ≠ 0 := fun h0 ↦ h (by rw [h0, neg_zero]); have hval := val_neg_fin hi0
      have : 2 * i.val ≠ n := fun h2n ↦ h (Fin.ext (by rw [hval]; omega))
      have := i.isLt; omega⟩)
  left_inv x := by
    rcases x with a | ⟨b, k⟩
    · simp [a.2]
    · have hk0 : k.1 ≠ 0 := fun h0 ↦ by have := k.2.1; simp [h0] at this
      have hne : -k.1 ≠ k.1 := fun h ↦ by
        have := congrArg Fin.val h; rw [val_neg_fin hk0] at this; omega
      fin_cases b
      · simp [hne, k.2.2]
      · have hnot : ¬ 2 * (-k.1).val < n := by rw [val_neg_fin hk0]; have := k.2.2; omega
        simp [hne.symm, hnot]
  right_inv i := by
    by_cases h : -i = i <;> [simp [h]; (by_cases h2 : 2 * i.val < n <;> simp [h, h2])]

private lemma dftCirculantEigenvalue_ofReal_conj {n : ℕ} (s : Fin n → ℝ) (k : Fin n) :
    star (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) k) =
      Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) (-k) := by
  rw [Matrix.star_dftCirculantEigenvalue, show star ∘ (Complex.ofReal ∘ s) = Complex.ofReal ∘ s by
    ext j; simp]

private lemma dftCirculantEigenvalue_ofReal_at_fixed {n : ℕ} (s : Fin n → ℝ) {a : Fin n}
    (ha : -a = a) :
    Complex.ofReal (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) a).re =
      Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) a := by
  have hstar : star (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) a) =
      Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) a := by
    rw [dftCirculantEigenvalue_ofReal_conj, ha]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hstar).symm

private lemma charpoly_leftCirculant_aux {n : ℕ} [NeZero n] (s : Fin n → ℝ) :
    ((Matrix.leftCirculant s).charpoly).map Complex.ofRealHom =
      (∏ a : {i : Fin n // -i = i},
          (Polynomial.X -
            Polynomial.C (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) a.1))) *
        ∏ k : {k : Fin n // 1 ≤ k.val ∧ 2 * k.val < n},
          ((Polynomial.X - Polynomial.C
              (‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) k.1‖ : ℂ)) *
            (Polynomial.X + Polynomial.C
              (‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) k.1‖ : ℂ))) := by
  let lam := Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
  let M : Matrix (Fin n) (Fin n) ℂ := negPermMatrix n ℂ * Matrix.diagonal lam
  have hmap : ((Matrix.leftCirculant s).charpoly).map Complex.ofRealHom = M.charpoly := by
    rw [← Matrix.charpoly_map _ Complex.ofRealHom]
    change ((Matrix.leftCirculant s).map Complex.ofReal).charpoly = M.charpoly
    rw [show M.charpoly = ((Matrix.dftMatrix n)ᴴ * (Matrix.leftCirculant s).map
        Complex.ofReal * Matrix.dftMatrix n).charpoly from by
        rw [dftMatrix_conjTranspose_mul_leftCirculant_mul_dftMatrix], Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, Matrix.dftMatrix_mul_conjTranspose_self, Matrix.one_mul]
  let D : Matrix {i : Fin n // -i = i} {i : Fin n // -i = i} ℂ[X] :=
    Matrix.diagonal fun a ↦ Polynomial.X - Polynomial.C (lam a.1)
  let B : {k : Fin n // 1 ≤ k.val ∧ 2 * k.val < n} → Matrix (Fin 2) (Fin 2) ℂ[X] :=
    fun k ↦ !![Polynomial.X, -Polynomial.C (lam (-k.1)); -Polynomial.C (lam k.1), Polynomial.X]
  let e := leftCircEquiv n
  have he_neg (b : Fin 2) (k : {k : Fin n // 1 ≤ k.val ∧ 2 * k.val < n}) :
      -(e (Sum.inr (b, k))) = e (Sum.inr (b + 1, k)) := by fin_cases b <;> simp [e, leftCircEquiv]
  have hsubmat : (M.charmatrix).submatrix e e =
      Matrix.fromBlocks D 0 0 (Matrix.blockDiagonal B) := by
    have hMcharm (i j : Fin n) : M.charmatrix i j =
        (if i = j then Polynomial.X else 0) - Polynomial.C (if -i = j then lam j else 0) := by
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.mul_apply, negPermMatrix_apply,
        eq_comm]; simp
    refine Matrix.ext fun x y ↦ ?_
    rcases x with a | ⟨b₁, k₁⟩ <;> rcases y with a' | ⟨b₂, k₂⟩
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, D, Matrix.diagonal_apply,
        hMcharm]
      change (if a.1 = a'.1 then Polynomial.X else 0) -
          Polynomial.C (if -a.1 = a'.1 then lam a'.1 else 0) = _
      by_cases haa' : a = a'
      · subst haa'; simp [a.2]
      · have hne : a.1 ≠ a'.1 := fun h ↦ haa' (Subtype.ext h); simp [haa', hne, a.2]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hMcharm]
      have h1 : e (Sum.inl a) ≠ e (Sum.inr (b₂, k₂)) := fun h ↦ by cases e.injective h
      simp [h1, show -(e (Sum.inl a)) ≠ e (Sum.inr (b₂, k₂)) by change -a.1 ≠ _; rwa [a.2]]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hMcharm]
      have h1 : e (Sum.inr (b₁, k₁)) ≠ e (Sum.inl a') := fun h ↦ by cases e.injective h
      simp [h1, show -(e (Sum.inr (b₁, k₁))) ≠ e (Sum.inl a') by
        rw [he_neg]; exact fun h ↦ by cases e.injective h]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal_apply,
        hMcharm]
      by_cases hk : k₁ = k₂
      · subst hk
        have hne : -k₁.1 ≠ k₁.1 := fun h ↦ by
          have hk0 : k₁.1 ≠ 0 := fun h0 ↦ by have := k₁.2.1; simp [h0] at this
          have := congrArg Fin.val h; rw [val_neg_fin hk0] at this; omega
        fin_cases b₁ <;> fin_cases b₂ <;> simp [B, e, leftCircEquiv, hne, hne.symm]
      · have hinj : ∀ b₁' b₂', e (Sum.inr (b₁', k₁)) ≠ e (Sum.inr (b₂', k₂)) := fun _ _ h ↦ by
          have := e.injective h; simp only [Sum.inr.injEq, Prod.mk.injEq] at this; exact hk this.2
        simp [hinj b₁ b₂, show -(e (Sum.inr (b₁, k₁))) ≠ e (Sum.inr (b₂, k₂)) by
          rw [he_neg]; exact hinj _ _, hk]
  rw [hmap, show M.charpoly = ((M.charmatrix).submatrix e e).det from by
      rw [Matrix.charpoly, Matrix.det_submatrix_equiv_self],
    hsubmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Matrix.det_blockDiagonal]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show (B k).det = Polynomial.X ^ 2 - Polynomial.C (lam k.1 * lam (-k.1)) by
      simp only [B, Matrix.det_fin_two_of, neg_mul, mul_neg, neg_neg, map_mul]; ring,
    show lam k.1 * lam (-k.1) = ((‖lam k.1‖ : ℂ) ^ 2) by
      dsimp only [lam]; rw [← dftCirculantEigenvalue_ofReal_conj, RCLike.star_def,
        Complex.mul_conj'], map_pow]; ring

/-- Characteristic polynomial factorization of a real left-circulant matrix
`Matrix.leftCirculant s` via DFT eigenvalues `λ k = dftCirculantEigenvalue (ofReal ∘ s) k`. -/
theorem charpoly_leftCirculant_real {n : ℕ} [NeZero n] (s : Fin n → ℝ) :
    (Matrix.leftCirculant s).charpoly =
      if Even n then
        (Polynomial.X - Polynomial.C (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) 0).re) *
          (Polynomial.X - Polynomial.C
            (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
              ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩).re) *
          ∏ k ∈ Finset.Ico 1 (n / 2),
            ((Polynomial.X - Polynomial.C ‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
                ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩‖) *
              (Polynomial.X + Polynomial.C ‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
                ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩‖))
      else
        (Polynomial.X - Polynomial.C (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) 0).re) *
          ∏ k ∈ Finset.Ico 1 ((n + 1) / 2),
            ((Polynomial.X - Polynomial.C ‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
                ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩‖) *
              (Polynomial.X + Polynomial.C ‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
                ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩‖)) := by
  let lam := Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [charpoly_leftCirculant_aux]
  have hpair (m : ℕ) (hmn : m ≤ n) (hiff : ∀ k : ℕ, 1 ≤ k ∧ 2 * k < n ↔ 1 ≤ k ∧ k < m) :
      (∏ k : {k : Fin n // 1 ≤ k.val ∧ 2 * k.val < n},
          ((Polynomial.X - Polynomial.C (‖lam k.1‖ : ℂ)) *
            (Polynomial.X + Polynomial.C (‖lam k.1‖ : ℂ)))) =
        ∏ k ∈ Finset.Ico 1 m,
          ((Polynomial.X - Polynomial.C (‖lam ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩‖ : ℂ)) *
            (Polynomial.X + Polynomial.C (‖lam ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩‖ : ℂ))) := by
    rw [← Finset.prod_coe_sort (Finset.Ico 1 m)]
    refine Fintype.prod_equiv
      { toFun := fun k ↦ ⟨k.1.val, Finset.mem_Ico.mpr ((hiff k.1.val).mp k.2)⟩
        invFun := fun k ↦ ⟨⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hmn⟩,
          (hiff k.1).mpr (Finset.mem_Ico.mp k.2)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun k ↦ by
      dsimp only [Equiv.coe_fn_mk]
      rw [show (⟨k.1.val % n, Nat.mod_lt k.1.val (NeZero.pos n)⟩ : Fin n) = k.1 from
        Fin.ext (Nat.mod_eq_of_lt k.1.isLt)]
  by_cases heven : Even n
  · have : n % 2 = 0 := Nat.even_iff.mp heven
    let h₂ : Fin n := ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩
    have hh₂_neg : -h₂ = h₂ := (neg_fin_eq_self_iff h₂).mpr (Or.inr ⟨heven, rfl⟩)
    simp only [heven, ↓reduceIte]
    rw [show (∏ a : {i : Fin n // -i = i}, (Polynomial.X - Polynomial.C (lam a.1))) =
          (Polynomial.X - Polynomial.C ((lam 0).re : ℂ)) *
            (Polynomial.X - Polynomial.C ((lam h₂).re : ℂ)) by
        rw [← Fintype.prod_equiv
            { toFun := fun b : Bool ↦ if b then ⟨h₂, hh₂_neg⟩ else ⟨0, neg_zero⟩
              invFun := fun a ↦ decide (a.1.val ≠ 0)
              left_inv := fun b ↦ by
                cases b <;> [simp; exact decide_eq_true_eq.mpr (by dsimp [h₂]; omega)]
              right_inv := fun a ↦ by
                rcases (neg_fin_eq_self_iff a.1).mp a.2 with h0 | ⟨_, hh⟩
                · simpa [h0] using Subtype.ext (Fin.ext h0.symm)
                · simpa [show a.1.val ≠ 0 by omega] using Subtype.ext (Fin.ext hh.symm) }
            _ _ fun _ ↦ rfl, Fintype.prod_bool]
        simp only [Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false, lam,
          dftCirculantEigenvalue_ofReal_at_fixed s hh₂_neg,
          dftCirculantEigenvalue_ofReal_at_fixed s (neg_zero : -(0 : Fin n) = 0)]; ring,
      hpair (n / 2) (Nat.div_le_self n 2) (fun k ↦ by omega)]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_prod]; rfl
  · have : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp heven)
    simp only [heven, ↓reduceIte]
    rw [show (∏ a : {i : Fin n // -i = i}, (Polynomial.X - Polynomial.C (lam a.1))) =
          Polynomial.X - Polynomial.C ((lam 0).re : ℂ) by
        rw [← Fintype.prod_equiv
            { toFun := fun _ : Unit ↦ (⟨0, neg_zero⟩ : {i : Fin n // -i = i})
              invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl
              right_inv := fun a ↦ by
                rcases (neg_fin_eq_self_iff a.1).mp a.2 with h0 | ⟨he, _⟩
                · exact Subtype.ext (Fin.ext h0.symm)
                · exact absurd he heven } _ _ fun _ ↦ rfl, Fintype.prod_unique]
        exact congrArg (Polynomial.X - Polynomial.C ·)
          (dftCirculantEigenvalue_ofReal_at_fixed s (neg_zero : -(0 : Fin n) = 0)).symm,
      hpair ((n + 1) / 2) (by omega) (fun k ↦ by omega)]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_prod]; rfl

/-- For odd `n`, the eigenvalue multiset of `Matrix.leftCirculant s` consists of `(λ₀).re`
together with `±‖λ_k‖` for `1 ≤ k ≤ (n - 1) / 2`. -/
theorem leftCirculant_spectrum_real_odd {n : ℕ} (hn : Odd n) (s : Fin n → ℝ) :
    (Matrix.leftCirculant s).charpoly.roots =
      {(Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) ⟨0, hn.pos⟩).re} +
        ∑ k ∈ Finset.Ico 1 ((n + 1) / 2),
          ({‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
              ⟨k % n, Nat.mod_lt k hn.pos⟩‖,
            -‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s)
              ⟨k % n, Nat.mod_lt k hn.pos⟩‖} : Multiset ℝ) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcp := charpoly_leftCirculant_real s
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn))] at hcp
  let f (k : ℕ) : ℝ :=
    ‖Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ s) ⟨k % n, Nat.mod_lt k hn.pos⟩‖
  have hpS (S : Finset ℕ) :
      ∏ k ∈ S, ((Polynomial.X - Polynomial.C (f k)) * (Polynomial.X + Polynomial.C (f k))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun k _ ↦
      (Polynomial.monic_X_sub_C (f k)).mul (Polynomial.monic_X_add_C (f k))).ne_zero
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (hpS _)),
    Polynomial.roots_X_sub_C]
  congr 1; induction Finset.Ico 1 ((n + 1) / 2) using Finset.induction_on with
  | empty => simp
  | insert k S hkS ih =>
    have hfac := ((Polynomial.monic_X_sub_C (f k)).mul (Polynomial.monic_X_add_C (f k))).ne_zero
    rw [Finset.prod_insert hkS, Finset.sum_insert hkS,
      Polynomial.roots_mul (mul_ne_zero hfac (hpS S)), ih, Polynomial.roots_mul hfac,
      Polynomial.roots_X_sub_C, ← sub_neg_eq_add, ← map_neg Polynomial.C,
      Polynomial.roots_X_sub_C]; rfl

end LeftCirculantSpectrum

/-! ### 5. Schur Complement, Coronal, and Kronecker Identities -/

section SchurCoronalKronecker

/-- Schur complement determinant formula with upper-left unit block `A`. -/
theorem det_fromBlocks_of_isUnit₁₁ {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) (hA : IsUnit A) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  obtain ⟨_⟩ := hA.nonempty_invertible; rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Schur complement determinant formula with lower-right unit block `D`. -/
theorem det_fromBlocks_of_isUnit₂₂ {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) (hD : IsUnit D) :
    (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  obtain ⟨_⟩ := hD.nonempty_invertible; rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- Constant-row-sum coronal: if `M *ᵥ 1 = t • 1`, then
`M.coronal 1 = RatFunc.C n / (RatFunc.X - RatFunc.C t)`. -/
theorem coronal_const_rowSum {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} {t : F} (hM : M *ᵥ (1 : Fin n → F) = t • 1) :
    M.coronal (1 : Fin n → F) = RatFunc.C (n : F) / (RatFunc.X - RatFunc.C t) := by
  rw [Matrix.coronal_eq_div_of_mulVec hM]; simp [dotProduct]

/-- Coronal rank-one all-ones update identity over a field `K`:
if `IsUnit M`, then `det (M - c • J) = (1 - c * (1 ⬝ᵥ (M⁻¹ *ᵥ 1))) * det M`. -/
theorem det_sub_smul_allOnes_of_isUnit {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {M : Matrix V V K} (hM : IsUnit M) (c : K) :
    (M - c • Matrix.of (fun _ _ : V ↦ (1 : K))).det =
      (1 - c * ((1 : V → K) ⬝ᵥ (M⁻¹ *ᵥ (1 : V → K)))) * M.det := by
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [← Matrix.mul_one M.adjugate, ← Matrix.mul_nonsing_inv M
      ((Matrix.isUnit_iff_isUnit_det M).mp hM), ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul]
  rw [show c • Matrix.of (fun _ _ : V ↦ (1 : K)) = Matrix.vecMulVec (fun _ ↦ c) (fun _ ↦ 1) by
      ext i j; simp [Matrix.vecMulVec_apply],
    Matrix.det_sub_vecMulVec_adjugate, hadj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    show (M⁻¹ *ᵥ fun _ : V ↦ c) = c • (M⁻¹ *ᵥ (1 : V → K)) by
      rw [show (fun _ : V ↦ c) = c • (1 : V → K) by ext; simp, Matrix.mulVec_smul],
    dotProduct_smul, smul_eq_mul]
  change M.det - M.det * (c * ((1 : V → K) ⬝ᵥ (M⁻¹ *ᵥ (1 : V → K)))) = _; ring

/-- Coronal determinant identity in `RatFunc F`: `det (X • 1 - A.map C - c • J)` equals
`(1 - c * A.coronal 1) * algebraMap F[X] (RatFunc F) A.charpoly`. -/
theorem det_sub_smul_add_const_matrix {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (A : Matrix V V F) (c : RatFunc F) :
    ((RatFunc.X : RatFunc F) • (1 : Matrix V V (RatFunc F)) - A.map (RatFunc.C (K := F)) -
        c • Matrix.of (fun _ _ : V ↦ (1 : RatFunc F))).det =
      (1 - c * A.coronal 1) * algebraMap F[X] (RatFunc F) A.charpoly := by
  have h := det_sub_smul_allOnes_of_isUnit (Matrix.isUnit_X_smul_one_sub_ratFunc A) c
  rw [Matrix.det_X_smul_one_sub_ratFunc] at h
  rw [h, Matrix.coronal_def]; simp only [Pi.one_apply, map_one]; rfl

/-- Bapat's Kronecker characteristic polynomial formula:
for real Hermitian `A, B`, `(A ⊗ₖ B).charpoly = ∏ i, ∏ j, (X - C (λ_i(A) * λ_j(B)))`. -/
theorem charpoly_kronecker_of_isSymm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly = ∏ i : m, ∏ j : n,
        (Polynomial.X - Polynomial.C (hA.eigenvalues i * hB.eigenvalues j)) := by
  let U : Matrix m m ℝ := hA.eigenvectorUnitary; let V : Matrix n n ℝ := hB.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by simpa [U,
    Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Matrix.star_eq_conjTranspose]
    using hA.spectral_theorem
  have hB_spec : B = V * Matrix.diagonal hB.eigenvalues * Vᴴ := by simpa [V,
    Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Matrix.star_eq_conjTranspose]
    using hB.spectral_theorem
  have hUV : (Uᴴ ⊗ₖ Vᴴ) * (U ⊗ₖ V) = 1 := by rw [← Matrix.mul_kronecker_mul,
    show Uᴴ * U = 1 by simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary,
    show Vᴴ * V = 1 by simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary, Matrix.one_kronecker_one]
  rw [show A ⊗ₖ B = (U ⊗ₖ V) *
        Matrix.diagonal (fun p : m × n ↦ hA.eigenvalues p.1 * hB.eigenvalues p.2) * (Uᴴ ⊗ₖ Vᴴ) by
      rw [← Matrix.diagonal_kronecker_diagonal, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← hA_spec, ← hB_spec],
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUV, Matrix.one_mul, Matrix.charpoly_diagonal,
    Fintype.prod_prod_type]

end SchurCoronalKronecker

end Papers.arxiv_2304_02905
