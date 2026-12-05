module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bairrington, "Bonded Trajectories
   of the $3x+\gamma$ Problem", arXiv:2310.07071 (v1), https://arxiv.org/abs/2310.07071.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07071.CirculantPrelims
public import Papers.arxiv_2310_07071.Defs
public import Papers.arxiv_2310_07071.SeqProdMatrix

import Papers.arxiv_2310_07071.Trajectories

/-!
# Circulant Determinant Identity, Spectral Formula, and Central Divisibility Theorem

This module formalizes Section 3.3.2 (and the corresponding Chapter 1 overview results) of
`arXiv:2310.07071v1` under standard Lean axioms: the signed and absolute determinant identities
relating the sequential-product matrix $\mathcal{M}_n$ and the row-circulant matrix $\mathcal{R}_n$,
the complex root-of-unity product formula for $|\det \mathcal{M}_n|$, integer-weight bridges for
$z_i$ and $\mathcal{R}_n$, the Sburlati prime non-divisibility theorem for $\det \mathcal{M}_n$,
and concrete intended-domain loop verifications.

## Main declarations

- `Papers.arxiv_2310_07071.loopMatrixR_eq_sum_cyclicPermMatrix_pow`,
  `Papers.arxiv_2310_07071.det_loopMatrixM_eq_sign_mul_det_loopMatrixR`,
  `Papers.arxiv_2310_07071.abs_det_loopMatrixM_eq_abs_det_loopMatrixR_of_pos`,
  `Papers.arxiv_2310_07071.abs_det_loopMatrixM_eq_abs_det_loopMatrixR`: expansion of
  $\mathcal{R}_n$ in powers of $\mathcal{P}$ and signed/absolute determinant identities between
  $\mathcal{M}_n$ and $\mathcal{R}_n$.
- `Papers.arxiv_2310_07071.det_loopMatrixR_complex_eq_prod_primitiveRoot`,
  `Papers.arxiv_2310_07071.abs_det_loopMatrixM_eq_norm_prod_primitiveRoot`,
  `Papers.arxiv_2310_07071.abs_det_loopMatrixM_eq_norm_prod_exp`: spectral eigenvalue-product
  formulas for $\det \mathcal{R}_n$ and $|\det \mathcal{M}_n|$.
- `Papers.arxiv_2310_07071.loopWeightZ_eq_two_pow_of_dvd`,
  `Papers.arxiv_2310_07071.loopMatrixR_eq_map_rowCirculant_of_loopWeightZ_eq`,
  `Papers.arxiv_2310_07071.det_loopMatrixR_eq_intCast_of_loopWeightZ_eq`,
  `Papers.arxiv_2310_07071.natAbs_det_loopMatrixM_eq_of_loopWeightZ_eq`,
  `Papers.arxiv_2310_07071.dvd_det_loopMatrixM_iff_of_loopWeightZ_eq`: integer-entry bridges for
  `loopWeightZ`, `loopMatrixR`, and divisibility of $\det \mathcal{M}_n$.
- `Papers.arxiv_2310_07071.prime_not_dvd_det_loopMatrixM_iff_of_int_weights`,
  `Papers.arxiv_2310_07071.prime_not_dvd_det_loopMatrixM_iff`,
  `Papers.arxiv_2310_07071.not_two_pow_sub_three_pow_dvd_det_loopMatrixM`: prime
  non-divisibility criterion for $\det \mathcal{M}_n$ and non-divisibility by $2^\rho - 3^\nu$.
- `Papers.arxiv_2310_07071.central_theorem_example_19_485`,
  `Papers.arxiv_2310_07071.det_loopMatrix_example_19_101`,
  `Papers.arxiv_2310_07071.central_theorem_example_184337_1048333`: concrete verifications on
  $(\gamma, n, N) = (485, 19, 12)$, $(101, 19, 10)$, and $(1048333, 184337, 25)$.

## Source correspondence

- `Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`):
  - `\label{z_deff}` / `\label{r_nn}` (`L502-513`), `\label{z_i}` / `\label{z_def}` /
    `\label{r_n}` (`L2238-2250`): `loopMatrixR_eq_sum_cyclicPermMatrix_pow`,
    `loopWeightZ_eq_two_pow_of_dvd`, `loopMatrixR_eq_map_rowCirculant_of_loopWeightZ_eq`,
    `det_loopMatrixR_eq_intCast_of_loopWeightZ_eq`.
  - Unlabelled proposition (`L514-520`), `\label{dets_r_m}` (`L2448-2454`):
    `det_loopMatrixM_eq_sign_mul_det_loopMatrixR`,
    `abs_det_loopMatrixM_eq_abs_det_loopMatrixR_of_pos`,
    `abs_det_loopMatrixM_eq_abs_det_loopMatrixR`.
  - `\label{circ_det}` (`L2587-2593`): `det_loopMatrixR_complex_eq_prod_primitiveRoot`,
    `abs_det_loopMatrixM_eq_norm_prod_primitiveRoot`, `abs_det_loopMatrixM_eq_norm_prod_exp`.
  - `\label{central_theorem_XX}` (`L522-524`), `\label{central_theorem_X}` (`L2611-2613`):
    `natAbs_det_loopMatrixM_eq_of_loopWeightZ_eq`, `dvd_det_loopMatrixM_iff_of_loopWeightZ_eq`,
    `prime_not_dvd_det_loopMatrixM_iff_of_int_weights`, `prime_not_dvd_det_loopMatrixM_iff`,
    `not_two_pow_sub_three_pow_dvd_det_loopMatrixM`.
  - Worked examples (`L2252-2273`, `L2514-2544`, `L2619-2625`):
    `startsIntegralLoopOfLength_485_19_12`, `oneCount_485_19_12`, `zeroCount_485_19_12`,
    `loopGapVec_485_19_12`, `loopWeightZ_485_19_12`, `det_loopMatrixM_485_19_12`,
    `det_loopMatrixR_485_19_12`, `central_theorem_example_19_485`,
    `det_loopMatrix_example_19_101`, `central_theorem_example_184337_1048333`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07071

/-! ### Determinant Correspondence between $\mathcal{M}_n$ and $\mathcal{R}_n$ -/

/-- Expansion $\mathcal{R}_n = \sum_{j=0}^{\nu-1} z_j \mathcal{P}^j$ of the loop row-circulant
matrix in powers of `cyclicPermMatrix` along any integral loop of a positive integer $n$. -/
theorem loopMatrixR_eq_sum_cyclicPermMatrix_pow {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    loopMatrixR γ n N =
      ∑ j : Fin (oneCount γ n N),
        loopWeightZ γ n N j • (cyclicPermMatrix (oneCount γ n N) ℝ) ^ (j : ℕ) := by
  rw [loopMatrixR_def]
  exact rowCirculant_eq_sum_cyclicPermMatrix_pow
    (oneCount_pos_of_startsIntegralLoopOfLength hn hloop) (loopWeightZ γ n N)

private lemma det_loopMatrixM_eq_sign_mul_det_loopMatrixR_of_oneCount_pos {γ n N : ℕ}
    (hν : 0 < oneCount γ n N) :
    ((loopMatrixM γ n N).det : ℝ) =
      (Equiv.Perm.sign (revPerm (oneCount γ n N)) : ℤ) * (loopMatrixR γ n N).det := by
  have hcast : ((loopMatrixM γ n N).det : ℝ) = ((loopMatrixM γ n N).map (Int.castRingHom ℝ)).det :=
    (Int.castRingHom ℝ).map_det (loopMatrixM γ n N)
  rw [hcast, loopMatrixM_eq_seqProdMatrix, loopMatrixR_eq_rowCirculant_seqProdCirculantVec]
  exact det_seqProdMatrix_eq_sign_mul_det_rowCirculant hν
    (fun j ↦ (2 : ℝ) ^ loopGapVec γ n N j) (fun j ↦ by positivity)

/-- Signed determinant identity relating the sequential-product matrix $\mathcal{M}_n$ and the
row-circulant matrix $\mathcal{R}_n$ along an integral loop of a positive integer $n$:
$\det \mathcal{M}_n = \mathrm{sgn}(\theta_\nu) \det \mathcal{R}_n$. -/
theorem det_loopMatrixM_eq_sign_mul_det_loopMatrixR {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    ((loopMatrixM γ n N).det : ℝ) =
      (Equiv.Perm.sign (revPerm (oneCount γ n N)) : ℤ) * (loopMatrixR γ n N).det :=
  det_loopMatrixM_eq_sign_mul_det_loopMatrixR_of_oneCount_pos
    (oneCount_pos_of_startsIntegralLoopOfLength hn hloop)

private lemma abs_det_loopMatrixM_eq_abs_det_loopMatrixR_of_oneCount_pos {γ n N : ℕ}
    (hν : 0 < oneCount γ n N) :
    |((loopMatrixM γ n N).det : ℝ)| = |(loopMatrixR γ n N).det| := by
  rw [det_loopMatrixM_eq_sign_mul_det_loopMatrixR_of_oneCount_pos hν, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (revPerm (oneCount γ n N))) with h | h
  · rw [h, Units.val_one, Int.cast_one, abs_one, one_mul]
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul]

/-- Absolute determinant identity $|\det \mathcal{M}_n| = |\det \mathcal{R}_n|$ along any integral
loop starting at a positive integer $n$. -/
theorem abs_det_loopMatrixM_eq_abs_det_loopMatrixR_of_pos {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    |((loopMatrixM γ n N).det : ℝ)| = |(loopMatrixR γ n N).det| :=
  abs_det_loopMatrixM_eq_abs_det_loopMatrixR_of_oneCount_pos
    (oneCount_pos_of_startsIntegralLoopOfLength hn hloop)

/-- Absolute determinant identity $|\det \mathcal{M}_n| = |\det \mathcal{R}_n|$ for an odd starting
integer $n$ of an integral loop of length $N$. -/
theorem abs_det_loopMatrixM_eq_abs_det_loopMatrixR {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    |((loopMatrixM γ n N).det : ℝ)| = |(loopMatrixR γ n N).det| :=
  abs_det_loopMatrixM_eq_abs_det_loopMatrixR_of_pos hn.pos hloop

/-! ### Spectral Product Formulas for $\det \mathcal{R}_n$ and $|\det \mathcal{M}_n|$ -/

/-- Over $\mathbb{C}$, for any primitive $\nu$-th root of unity $\varepsilon$, the determinant of
$\mathcal{R}_n$ factors as $\prod_{k=0}^{\nu-1} \sum_{h=0}^{\nu-1} z_h \varepsilon^{k h}$. -/
theorem det_loopMatrixR_complex_eq_prod_primitiveRoot {γ n N : ℕ} {ε : ℂ}
    (hε : IsPrimitiveRoot ε (oneCount γ n N)) :
    ((loopMatrixR γ n N).det : ℂ) =
      ∏ k : Fin (oneCount γ n N), ∑ h : Fin (oneCount γ n N),
        (loopWeightZ γ n N h : ℂ) * ε ^ (k.val * h.val) := by
  have hcast : ((loopMatrixR γ n N).det : ℂ) =
      (Matrix.rowCirculant (fun h : Fin (oneCount γ n N) ↦ (loopWeightZ γ n N h : ℂ))).det := by
    simpa [loopMatrixR_def, Matrix.map_rowCirculant] using
      (algebraMap ℝ ℂ).map_det (loopMatrixR γ n N)
  rw [hcast, Matrix.det_rowCirculant_eq_prod_eval hε]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Matrix.eval_circulantPoly]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [← pow_mul]

/-- Spectral norm formula for $|\det \mathcal{M}_n|$ in terms of any complex primitive $\nu$-th
root of unity $\varepsilon$:
$|\det \mathcal{M}_n| =
  \left\|\prod_{k=0}^{\nu-1} \sum_{h=0}^{\nu-1} z_h \varepsilon^{k h}\right\|$. -/
theorem abs_det_loopMatrixM_eq_norm_prod_primitiveRoot {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) {ε : ℂ}
    (hε : IsPrimitiveRoot ε (oneCount γ n N)) :
    |((loopMatrixM γ n N).det : ℝ)| =
      ‖∏ k : Fin (oneCount γ n N), ∑ h : Fin (oneCount γ n N),
        (loopWeightZ γ n N h : ℂ) * ε ^ (k.val * h.val)‖ := by
  rw [abs_det_loopMatrixM_eq_abs_det_loopMatrixR_of_pos hn hloop, ← Real.norm_eq_abs,
    ← Complex.norm_real ((loopMatrixR γ n N).det),
    det_loopMatrixR_complex_eq_prod_primitiveRoot hε]

/-- Spectral norm formula for $|\det \mathcal{M}_n|$ evaluated at the canonical primitive $\nu$-th
root of unity $\varepsilon = \exp(2 \pi i / \nu)$. -/
theorem abs_det_loopMatrixM_eq_norm_prod_exp {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    |((loopMatrixM γ n N).det : ℝ)| =
      ‖∏ k : Fin (oneCount γ n N), ∑ h : Fin (oneCount γ n N),
        (loopWeightZ γ n N h : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (oneCount γ n N : ℂ)) ^
            (k.val * h.val)‖ := by
  have hν : 0 < oneCount γ n N := oneCount_pos_of_startsIntegralLoopOfLength hn hloop
  exact abs_det_loopMatrixM_eq_norm_prod_primitiveRoot hn hloop
    (Complex.isPrimitiveRoot_exp (oneCount γ n N) hν.ne')

/-! ### Integer-Weight Bridges for `loopWeightZ`, `loopMatrixR`, and $\det \mathcal{M}_n$ -/

/-- When $\nu$ divides the weighted gap sum $\sum_{k=1}^{\nu-1} k \, m_{|i + k - 1|_\nu + 1}$, the
real weight $z_i$ equals the integer power of two
$2^{(\sum_{k=1}^{\nu-1} k \, m_{|i + k - 1|_\nu + 1}) / \nu}$. -/
theorem loopWeightZ_eq_two_pow_of_dvd {γ n N : ℕ} (i : Fin (oneCount γ n N))
    (hdvd : oneCount γ n N ∣
      ∑ k ∈ Finset.Ico 1 (oneCount γ n N),
        k * loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩) :
    loopWeightZ γ n N i =
      (((2 : ℤ) ^
        ((∑ k ∈ Finset.Ico 1 (oneCount γ n N),
            k * loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N,
              Nat.mod_lt _ (Fin.pos i)⟩) /
          oneCount γ n N)) : ℝ) := by
  set S : ℕ := ∑ k ∈ Finset.Ico 1 (oneCount γ n N),
    k * loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩
  set q : ℕ := S / oneCount γ n N
  have hν_ne : (oneCount γ n N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hSq : S = q * oneCount γ n N := (Nat.div_mul_cancel hdvd).symm
  have hnum : (∑ k ∈ Finset.Ico 1 (oneCount γ n N),
        (k : ℝ) * (loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N,
          Nat.mod_lt _ (Fin.pos i)⟩ : ℝ)) = (S : ℝ) := by
    dsimp only [S]; push_cast; rfl
  rw [loopWeightZ_def, hnum, hSq, Nat.cast_mul, mul_div_cancel_right₀ (q : ℝ) hν_ne]
  change (2 : ℝ) ^ (q : ℝ) = (((2 : ℤ) ^ q) : ℝ)
  rw [Real.rpow_natCast]
  norm_cast

/-- When every weight $z_i$ is an integer, `loopMatrixR` is the real cast of the integer
row-circulant matrix `Matrix.rowCirculant z`. -/
theorem loopMatrixR_eq_map_rowCirculant_of_loopWeightZ_eq {γ n N : ℕ}
    (z : Fin (oneCount γ n N) → ℤ) (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ)) :
    loopMatrixR γ n N = (Matrix.rowCirculant z).map (Int.castRingHom ℝ) := by
  rw [loopMatrixR_def, Matrix.map_rowCirculant]
  congr 1; ext i; exact hz i

/-- When every weight $z_i$ is an integer, $\det \mathcal{R}_n$ coincides with the cast to
$\mathbb{R}$ of the integer circulant determinant $\det(\mathrm{rowCirculant}\, z)$. -/
theorem det_loopMatrixR_eq_intCast_of_loopWeightZ_eq {γ n N : ℕ}
    (z : Fin (oneCount γ n N) → ℤ) (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ)) :
    (loopMatrixR γ n N).det = ((Matrix.rowCirculant z).det : ℝ) := by
  rw [loopMatrixR_eq_map_rowCirculant_of_loopWeightZ_eq z hz]
  exact ((Int.castRingHom ℝ).map_det (Matrix.rowCirculant z)).symm

private lemma natAbs_det_loopMatrixM_eq_of_oneCount_pos {γ n N : ℕ}
    (hν : 0 < oneCount γ n N) (z : Fin (oneCount γ n N) → ℤ)
    (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ)) :
    (loopMatrixM γ n N).det.natAbs = (Matrix.rowCirculant z).det.natAbs := by
  have habs := abs_det_loopMatrixM_eq_abs_det_loopMatrixR_of_oneCount_pos hν
  rw [det_loopMatrixR_eq_intCast_of_loopWeightZ_eq z hz] at habs
  have hcast : ∀ m : ℤ, |(m : ℝ)| = (m.natAbs : ℝ) := fun m ↦ by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast, hcast] at habs
  exact Nat.cast_injective habs

private lemma dvd_det_loopMatrixM_iff_of_oneCount_pos {γ n N : ℕ}
    (hν : 0 < oneCount γ n N) (z : Fin (oneCount γ n N) → ℤ)
    (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ)) (d : ℤ) :
    d ∣ (loopMatrixM γ n N).det ↔ d ∣ (Matrix.rowCirculant z).det := by
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs,
    natAbs_det_loopMatrixM_eq_of_oneCount_pos hν z hz]

/-- Along an integral loop of a positive integer $n$ with integer weights $z$, the determinants of
$\mathcal{M}_n$ and `Matrix.rowCirculant z` have equal `natAbs`. -/
theorem natAbs_det_loopMatrixM_eq_of_loopWeightZ_eq {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) (z : Fin (oneCount γ n N) → ℤ)
    (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ)) :
    (loopMatrixM γ n N).det.natAbs = (Matrix.rowCirculant z).det.natAbs :=
  natAbs_det_loopMatrixM_eq_of_oneCount_pos
    (oneCount_pos_of_startsIntegralLoopOfLength hn hloop) z hz

/-- Along an integral loop of a positive integer $n$ with integer weights $z$, $\det \mathcal{M}_n$
and $\det(\mathrm{rowCirculant}\, z)$ have identical integer divisors. -/
theorem dvd_det_loopMatrixM_iff_of_loopWeightZ_eq {γ n N : ℕ} (hn : 0 < n)
    (hloop : StartsIntegralLoopOfLength γ n N) (z : Fin (oneCount γ n N) → ℤ)
    (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ)) (d : ℤ) :
    d ∣ (loopMatrixM γ n N).det ↔ d ∣ (Matrix.rowCirculant z).det :=
  dvd_det_loopMatrixM_iff_of_oneCount_pos
    (oneCount_pos_of_startsIntegralLoopOfLength hn hloop) z hz d

/-! ### Central Prime Non-Divisibility Theorem for $\det \mathcal{M}_n$ -/

private lemma exists_lt_not_modEq_iff {ν : ℕ} (z : Fin ν → ℤ) (p : ℕ) :
    (∃ i j : Fin ν, i < j ∧ ¬ z i ≡ z j [ZMOD p]) ↔
      ∃ i j : Fin ν, ¬ z i ≡ z j [ZMOD p] := by
  refine ⟨fun ⟨i, j, _, hne⟩ ↦ ⟨i, j, hne⟩, fun ⟨i, j, hne⟩ ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, j, hij, hne⟩
  · exact absurd Int.ModEq.rfl hne
  · exact ⟨j, i, hji, fun h ↦ hne h.symm⟩

/-- General prime non-divisibility criterion for $\det \mathcal{M}_n$: whenever $\nu$ is prime, the
loop weights $z_i$ are integers, and $p \ne \nu$ is a prime whose residue modulo $\nu$ generates
$(\mathbb{Z}/\nu\mathbb{Z})^\times$, $p \nmid \det \mathcal{M}_n$ if and only if
$p \nmid \sum_{i=0}^{\nu-1} z_i$ and there exist $0 \le i < j < \nu$ with
$z_i \not\equiv z_j \pmod p$. -/
theorem prime_not_dvd_det_loopMatrixM_iff_of_int_weights {γ n N p : ℕ}
    (hν_prime : (oneCount γ n N).Prime) (z : Fin (oneCount γ n N) → ℤ)
    (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ)) (hp : p.Prime)
    (hp_ne : p ≠ oneCount γ n N) (hgen : GeneratesUnitsMod p (oneCount γ n N)) :
    ¬ (p : ℤ) ∣ (loopMatrixM γ n N).det ↔
      ¬ ((p : ℤ) ∣ ∑ i : Fin (oneCount γ n N), z i) ∧
        ∃ i j : Fin (oneCount γ n N), i < j ∧ ¬ z i ≡ z j [ZMOD p] := by
  rw [dvd_det_loopMatrixM_iff_of_oneCount_pos hν_prime.pos z hz (p : ℤ),
    prime_not_dvd_det_rowCirculant_iff hν_prime hp hp_ne.symm hgen z,
    exists_lt_not_modEq_iff]

/-- **Central prime non-divisibility theorem** for integral loops: for an odd integer $n$ starting
an integral loop of length $N$ with prime $\nu$, integer weights $z_0, \dots, z_{\nu-1}$, and a
prime $p \ne \nu$ whose residue modulo $\nu$ generates $(\mathbb{Z}/\nu\mathbb{Z})^\times$,
$p \nmid \det \mathcal{M}_n$ if and only if $p \nmid \sum_{i=0}^{\nu-1} z_i$ and
$z_i \not\equiv z_j \pmod p$ for some $i < j$. -/
theorem prime_not_dvd_det_loopMatrixM_iff {γ n N p : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (hν_prime : (oneCount γ n N).Prime)
    (z : Fin (oneCount γ n N) → ℤ) (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ))
    (hp : p.Prime) (hp_ne : p ≠ oneCount γ n N)
    (hgen : GeneratesUnitsMod p (oneCount γ n N)) :
    ¬ (p : ℤ) ∣ (loopMatrixM γ n N).det ↔
      ¬ ((p : ℤ) ∣ ∑ i : Fin (oneCount γ n N), z i) ∧
        ∃ i j : Fin (oneCount γ n N), i < j ∧ ¬ z i ≡ z j [ZMOD p] := by
  rw [dvd_det_loopMatrixM_iff_of_loopWeightZ_eq hn.pos hloop z hz (p : ℤ),
    prime_not_dvd_det_rowCirculant_iff hν_prime hp hp_ne.symm hgen z,
    exists_lt_not_modEq_iff]

/-- Modulus non-divisibility corollary: if $p$ is a prime factor of $2^\rho - 3^\nu$ distinct from
prime $\nu$ such that $p \bmod \nu$ generates $(\mathbb{Z}/\nu\mathbb{Z})^\times$,
$p \nmid \sum_{i=0}^{\nu-1} z_i$, and $z_i \not\equiv z_j \pmod p$ for some $i < j$, then
$2^\rho - 3^\nu \nmid \det \mathcal{M}_n$. -/
theorem not_two_pow_sub_three_pow_dvd_det_loopMatrixM {γ n N p : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (hν_prime : (oneCount γ n N).Prime)
    (z : Fin (oneCount γ n N) → ℤ) (hz : ∀ i, loopWeightZ γ n N i = (z i : ℝ))
    (hp : p.Prime) (hp_dvd : (p : ℤ) ∣ ((2 : ℤ) ^ zeroCount γ n N - (3 : ℤ) ^ oneCount γ n N))
    (hp_ne : p ≠ oneCount γ n N) (hgen : GeneratesUnitsMod p (oneCount γ n N))
    (hsum : ¬ (p : ℤ) ∣ ∑ i : Fin (oneCount γ n N), z i)
    (hmod : ∃ i j : Fin (oneCount γ n N), i < j ∧ ¬ z i ≡ z j [ZMOD p]) :
    ¬ ((2 : ℤ) ^ zeroCount γ n N - (3 : ℤ) ^ oneCount γ n N) ∣ (loopMatrixM γ n N).det := by
  have hp_not_dvd : ¬ (p : ℤ) ∣ (loopMatrixM γ n N).det :=
    (prime_not_dvd_det_loopMatrixM_iff hn hloop hν_prime z hz hp hp_ne hgen).mpr ⟨hsum, hmod⟩
  exact fun hdvd ↦ hp_not_dvd (dvd_trans hp_dvd hdvd)

/-! ### Concrete Intended-Domain Verifications and Worked Examples -/

private lemma collatzGamma_eq_ite_mod (γ m : ℕ) :
    collatzGamma γ m = if m % 2 = 1 then 3 * m + γ else m / 2 := by
  rcases Nat.even_or_odd m with h | h
  · have hm0 : m % 2 = 0 := Nat.even_iff.mp h
    rw [collatzGamma_of_even γ h, ite_eq_right_iff.mpr fun h1 ↦ by omega]
  · have hm1 : m % 2 = 1 := Nat.odd_iff.mp h
    rw [collatzGamma_of_odd γ h, ite_eq_left_iff.mpr fun h1 ↦ absurd hm1 h1]

private lemma list_getD_eq_getElem {L : List ℕ} {k : ℕ} (hk : k < L.length) :
    L.getD k 0 = L[k] := by
  induction L generalizing k with
  | nil => exact absurd hk (by simp)
  | cons _ _ ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hk)

private lemma iterate_eq_getD_of_step_list {γ : ℕ} {L : List ℕ} (hL : 0 < L.length)
    (hstep : ∀ k < L.length,
      (if L.getD k 0 % 2 = 1 then 3 * L.getD k 0 + γ else L.getD k 0 / 2) =
        L.getD ((k + 1) % L.length) 0) :
    ∀ k ≤ L.length, (collatzGamma γ)^[k] (L.getD 0 0) = L.getD (k % L.length) 0 := by
  intro k hk
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hL]
  | succ k ih =>
    have hk_lt : k < L.length := by omega
    rw [Function.iterate_succ_apply', ih (by omega), Nat.mod_eq_of_lt hk_lt,
      collatzGamma_eq_ite_mod, hstep k hk_lt]

private lemma map_iterate_range_of_step_list {γ : ℕ} {L : List ℕ} (hL : 0 < L.length)
    (hstep : ∀ k < L.length,
      (if L.getD k 0 % 2 = 1 then 3 * L.getD k 0 + γ else L.getD k 0 / 2) =
        L.getD ((k + 1) % L.length) 0) :
    List.map (fun k ↦ (collatzGamma γ)^[k] (L.getD 0 0)) (List.range L.length) = L := by
  have hiter := iterate_eq_getD_of_step_list hL hstep
  refine List.ext_getElem (by simp) fun k _ hk2 ↦ ?_
  rw [List.getElem_map, List.getElem_range, hiter k (Nat.le_of_lt hk2),
    Nat.mod_eq_of_lt hk2, list_getD_eq_getElem hk2]

private lemma startsIntegralLoopOfLength_of_step_list {γ : ℕ} {L : List ℕ} (hL : 0 < L.length)
    (hstep : ∀ k < L.length,
      (if L.getD k 0 % 2 = 1 then 3 * L.getD k 0 + γ else L.getD k 0 / 2) =
        L.getD ((k + 1) % L.length) 0)
    (hmin : ∀ i < L.length, 0 < i → L.getD i 0 ≠ L.getD 0 0) :
    StartsIntegralLoopOfLength γ (L.getD 0 0) L.length := by
  have hiter := iterate_eq_getD_of_step_list hL hstep
  rw [startsIntegralLoopOfLength_iff]
  refine ⟨hL, ?_, fun i hi0 hilt ↦ ?_⟩
  · simpa using hiter L.length le_rfl
  · rw [hiter i (by omega), Nat.mod_eq_of_lt hilt]
    exact hmin i hilt hi0

private lemma oneIndicesFinset_of_step_list {γ : ℕ} {L : List ℕ} (hL : 0 < L.length)
    (hstep : ∀ k < L.length,
      (if L.getD k 0 % 2 = 1 then 3 * L.getD k 0 + γ else L.getD k 0 / 2) =
        L.getD ((k + 1) % L.length) 0) :
    oneIndicesFinset γ (L.getD 0 0) L.length =
      (Finset.range L.length).filter (fun i ↦ L.getD i 0 % 2 = 1) := by
  have hiter := iterate_eq_getD_of_step_list hL hstep
  rw [oneIndicesFinset_def]
  refine Finset.filter_congr fun i hi ↦ ?_
  have hilt : i < L.length := Finset.mem_range.mp hi
  rw [charTraj_def, hiter i (by omega), Nat.mod_eq_of_lt hilt]

private lemma oneCount_of_step_list {γ ν : ℕ} {L : List ℕ} (hL : 0 < L.length)
    (hstep : ∀ k < L.length,
      (if L.getD k 0 % 2 = 1 then 3 * L.getD k 0 + γ else L.getD k 0 / 2) =
        L.getD ((k + 1) % L.length) 0)
    (hcard : ((Finset.range L.length).filter (fun i ↦ L.getD i 0 % 2 = 1)).card = ν) :
    oneCount γ (L.getD 0 0) L.length = ν := by
  rw [oneCount_def, oneIndicesFinset_of_step_list hL hstep, hcard]

private lemma oddIndex_of_step_list {γ ν : ℕ} {L : List ℕ} (hL : 0 < L.length)
    (hstep : ∀ k < L.length,
      (if L.getD k 0 % 2 = 1 then 3 * L.getD k 0 + γ else L.getD k 0 / 2) =
        L.getD ((k + 1) % L.length) 0)
    (idx : Fin ν → ℕ)
    (hmem : ∀ j : Fin ν, idx j < L.length ∧ L.getD (idx j) 0 % 2 = 1)
    (hmono : ∀ a b : Fin ν, a < b → idx a < idx b)
    (hν : oneCount γ (L.getD 0 0) L.length = ν)
    (j : Fin (oneCount γ (L.getD 0 0) L.length)) :
    oddIndex γ (L.getD 0 0) L.length j = idx (j.cast hν) := by
  have hS := oneIndicesFinset_of_step_list hL hstep
  let g : Fin (oneCount γ (L.getD 0 0) L.length) → ℕ := fun r ↦ idx (r.cast hν)
  have hg_mem : ∀ r, g r ∈ oneIndicesFinset γ (L.getD 0 0) L.length := fun r ↦ by
    rw [hS, Finset.mem_filter, Finset.mem_range]; exact hmem (r.cast hν)
  have hg_mono : StrictMono g := fun a b hab ↦ hmono _ _ (by simpa using hab)
  have huniq := Finset.orderEmbOfFin_unique (oneCount_def γ (L.getD 0 0) L.length).symm
    hg_mem hg_mono
  rw [oddIndex_def]; exact (congrFun huniq j).symm

private lemma loopGapVec_eq_of_oddIndex {γ n N ν : ℕ} (hν : oneCount γ n N = ν)
    (idx gap : Fin ν → ℕ)
    (hodd : ∀ j : Fin (oneCount γ n N), oddIndex γ n N j = idx (j.cast hν))
    (hmid : ∀ r : Fin (ν - 1),
      gap ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le ν 1)⟩ =
        idx ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ -
          idx ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le ν 1)⟩ - 1)
    (hlast : ∀ hpos : 0 < ν,
      gap ⟨ν - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
        N - 1 - idx ⟨ν - 1, Nat.sub_lt hpos Nat.one_pos⟩)
    (j : Fin (oneCount γ n N)) :
    loopGapVec γ n N j = gap (j.cast hν) := by
  have hj_lt : j.val < ν := hν ▸ j.isLt
  by_cases hr : j.val + 1 < ν
  · have hr' : j.val + 1 < oneCount γ n N := hν.symm ▸ hr
    rw [loopGapVec_apply, zeroGap_eq_oddIndex_sub (by omega) hr', hodd, hodd]
    have hc1 : (⟨j.val + 1, hr'⟩ : Fin (oneCount γ n N)).cast hν = ⟨j.val + 1, hr⟩ := rfl
    have hc0 : (⟨j.val + 1 - 1, by omega⟩ : Fin (oneCount γ n N)).cast hν =
        ⟨j.val, hj_lt⟩ := by ext; simp
    have hcj : j.cast hν = ⟨j.val, hj_lt⟩ := rfl
    rw [hc1, hc0, hcj, hmid ⟨j.val, by omega⟩]
  · have hpos : 0 < ν := by omega
    have hj_eq : j.val + 1 = oneCount γ n N := by omega
    rw [loopGapVec_apply, hj_eq, zeroGap_oneCount_eq_sub (Fin.pos j), hodd]
    have hc_last : (⟨oneCount γ n N - 1, by omega⟩ : Fin (oneCount γ n N)).cast hν =
        ⟨ν - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by ext; change oneCount γ n N - 1 = ν - 1; omega
    have hcj : j.cast hν = ⟨ν - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
      ext; change j.val = ν - 1; omega
    rw [hc_last, hcj, hlast hpos]

private lemma loopWeightZ_eq_of_loopGapVec {γ n N ν : ℕ} (hν : oneCount γ n N = ν)
    (gap : Fin ν → ℕ) (wt : Fin ν → ℤ)
    (hgap : ∀ j : Fin (oneCount γ n N), loopGapVec γ n N j = gap (j.cast hν))
    (hwt : ∀ i' : Fin ν,
      ν ∣ ∑ k ∈ Finset.Ico 1 ν,
            k * gap ⟨(i'.val + k - 1) % ν, Nat.mod_lt _ (Fin.pos i')⟩ ∧
      (2 : ℤ) ^ ((∑ k ∈ Finset.Ico 1 ν,
          k * gap ⟨(i'.val + k - 1) % ν, Nat.mod_lt _ (Fin.pos i')⟩) / ν) = wt i')
    (i : Fin (oneCount γ n N)) :
    loopWeightZ γ n N i = (wt (i.cast hν) : ℝ) := by
  let i' : Fin ν := i.cast hν
  have hval : i.val = i'.val := rfl
  have hsum_eq : (∑ k ∈ Finset.Ico 1 (oneCount γ n N),
      k * loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩) =
      ∑ k ∈ Finset.Ico 1 ν,
        k * gap ⟨(i'.val + k - 1) % ν, Nat.mod_lt _ (Fin.pos i')⟩ := by
    have hIco : Finset.Ico 1 (oneCount γ n N) = Finset.Ico 1 ν := by rw [hν]
    rw [hIco]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hgap]; congr 2; apply Fin.ext
    change (i.val + k - 1) % oneCount γ n N = (i'.val + k - 1) % ν; rw [hval, hν]
  have hdvd : oneCount γ n N ∣
      ∑ k ∈ Finset.Ico 1 (oneCount γ n N),
        k * loopGapVec γ n N ⟨(i.val + k - 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩ := by
    rw [hsum_eq, hν]; exact (hwt i').1
  rw [loopWeightZ_eq_two_pow_of_dvd i hdvd, hsum_eq]
  change (((2 : ℤ) ^ ((∑ k ∈ Finset.Ico 1 ν,
      k * gap ⟨(i'.val + k - 1) % ν, Nat.mod_lt _ (Fin.pos i')⟩) /
        oneCount γ n N)) : ℝ) = (wt i' : ℝ)
  rw [hν]; exact_mod_cast (hwt i').2

private lemma det_eq_of_cast {R : Type*} [CommRing R] {m ν : ℕ} (hm : m = ν)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin ν) (Fin ν) R)
    (hAB : ∀ i k : Fin ν, A (i.cast hm.symm) (k.cast hm.symm) = B i k) :
    A.det = B.det := by
  subst hm; congr 1; ext i k; exact hAB i k

private lemma det_loopMatrixM_eq_of_loopGapVec {γ n N ν : ℕ} (hν : oneCount γ n N = ν)
    (hpos : 0 < ν) (gap : Fin ν → ℕ)
    (hgap : ∀ j : Fin (oneCount γ n N), loopGapVec γ n N j = gap (j.cast hν)) :
    (loopMatrixM γ n N).det =
      (Matrix.of fun i k : Fin ν ↦
        (2 : ℤ) ^ (∑ r ∈ Finset.range k.val,
          gap ⟨(i.val + r) % ν, Nat.mod_lt _ hpos⟩)).det := by
  refine det_eq_of_cast hν _ _ fun i k ↦ ?_
  rw [Matrix.of_apply, loopMatrixM_apply]
  have hi : (i.cast hν.symm).val = i.val := rfl
  have hk : (k.cast hν.symm).val = k.val := rfl
  rw [hk]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hgap]; congr 1; apply Fin.ext
  change ((i.cast hν.symm).val + r) % oneCount γ n N = (i.val + r) % ν; rw [hi, hν]

private lemma sign_revPerm_of_eq_three {m : ℕ} (hm : m = 3) :
    (Equiv.Perm.sign (revPerm m) : ℤ) = -1 := by
  subst hm; rw [revPerm_def]; decide

private lemma not_dvd_sub_pow_of_eq {z₀ z₁ o₀ o₁ : ℕ} {d : ℤ} (hz : z₀ = z₁) (ho : o₀ = o₁)
    (h : ¬ ((2 : ℤ) ^ z₀ - (3 : ℤ) ^ o₀) ∣ d) :
    ¬ ((2 : ℤ) ^ z₁ - (3 : ℤ) ^ o₁) ∣ d := by
  subst hz; subst ho; exact h

private lemma not_dvd_sum_of_cast {m ν p : ℕ} (hm : m = ν) (wt : Fin ν → ℤ)
    (h : ¬ (p : ℤ) ∣ ∑ j : Fin ν, wt j) :
    ¬ (p : ℤ) ∣ ∑ i : Fin m, wt (i.cast hm) := by
  subst hm; exact h

private lemma exists_lt_not_modEq_of_cast {m ν p : ℕ} (hm : m = ν) (wt : Fin ν → ℤ)
    (i₀ j₀ : Fin ν) (hlt : i₀ < j₀) (hne : ¬ wt i₀ ≡ wt j₀ [ZMOD p]) :
    ∃ i j : Fin m, i < j ∧ ¬ wt (i.cast hm) ≡ wt (j.cast hm) [ZMOD p] := by
  subst hm; exact ⟨i₀, j₀, hlt, hne⟩

private def loopList_485_19 : List ℕ :=
  [19, 542, 271, 1298, 649, 2432, 1216, 608, 304, 152, 76, 38]

private lemma loopList_485_19_step :
    ∀ k < loopList_485_19.length,
      (if loopList_485_19.getD k 0 % 2 = 1 then 3 * loopList_485_19.getD k 0 + 485
       else loopList_485_19.getD k 0 / 2) =
        loopList_485_19.getD ((k + 1) % loopList_485_19.length) 0 := by decide

/-- For $\gamma = 485$, $n = 19$ starts an integral loop of minimal length $12$. -/
theorem startsIntegralLoopOfLength_485_19_12 : StartsIntegralLoopOfLength 485 19 12 :=
  startsIntegralLoopOfLength_of_step_list (L := loopList_485_19) (by decide)
    loopList_485_19_step (by decide)

/-- The integral loop $(\gamma, n, N) = (485, 19, 12)$ has $\nu = 3$ odd iterates. -/
theorem oneCount_485_19_12 : oneCount 485 19 12 = 3 :=
  oneCount_of_step_list (L := loopList_485_19) (by decide) loopList_485_19_step (by decide)

/-- The integral loop $(\gamma, n, N) = (485, 19, 12)$ has $\rho = 9$ even iterates. -/
theorem zeroCount_485_19_12 : zeroCount 485 19 12 = 9 := by
  have hp := zeroCount_add_oneCount 485 19 12; have ho := oneCount_485_19_12; omega

/-- The zero-gap vector of $(\gamma, n, N) = (485, 19, 12)$ is $(m_1, m_2, m_3) = (1, 1, 7)$. -/
theorem loopGapVec_485_19_12 (j : Fin (oneCount 485 19 12)) :
    loopGapVec 485 19 12 j = (![1, 1, 7] : Fin 3 → ℕ) (j.cast oneCount_485_19_12) :=
  loopGapVec_eq_of_oddIndex oneCount_485_19_12 ![0, 2, 4] ![1, 1, 7]
    (oddIndex_of_step_list (L := loopList_485_19) (by decide) loopList_485_19_step
      ![0, 2, 4] (by decide) (by decide) oneCount_485_19_12)
    (by decide) (by decide) j

/-- The circulant weights of $(\gamma, n, N) = (485, 19, 12)$ are $(z_1, z_2, z_3) = (2, 32, 8)$. -/
theorem loopWeightZ_485_19_12 (i : Fin (oneCount 485 19 12)) :
    loopWeightZ 485 19 12 i = (((![2, 32, 8] : Fin 3 → ℤ) (i.cast oneCount_485_19_12)) : ℝ) :=
  loopWeightZ_eq_of_loopGapVec oneCount_485_19_12 ![1, 1, 7] ![2, 32, 8] loopGapVec_485_19_12
    (by decide) i

/-- For $(\gamma, n, N) = (485, 19, 12)$, $\det \mathcal{M}_{19} = -31752$. -/
theorem det_loopMatrixM_485_19_12 : (loopMatrixM 485 19 12).det = -31752 := by
  rw [det_loopMatrixM_eq_of_loopGapVec oneCount_485_19_12 (by decide) ![1, 1, 7]
    loopGapVec_485_19_12]; decide

/-- For $(\gamma, n, N) = (485, 19, 12)$, $\det \mathcal{R}_{19} = 31752$. -/
theorem det_loopMatrixR_485_19_12 : (loopMatrixR 485 19 12).det = 31752 := by
  have hdet := det_loopMatrixM_eq_sign_mul_det_loopMatrixR (by decide : 0 < 19)
    startsIntegralLoopOfLength_485_19_12
  rw [det_loopMatrixM_485_19_12, sign_revPerm_of_eq_three oneCount_485_19_12] at hdet
  norm_num at hdet; linarith

/-- Joint intended-domain verification for $(\gamma, n, N, p) = (485, 19, 12, 5)$ witnessing every
hypothesis and conclusion of the central Sburlati divisibility theorem and its $2^9 - 3^3$
corollary. -/
theorem central_theorem_example_19_485 :
    Odd 485 ∧
    Odd 19 ∧
    StartsIntegralLoopOfLength 485 19 12 ∧
    List.map (fun k ↦ (collatzGamma 485)^[k] 19) (List.range 12) =
      [19, 542, 271, 1298, 649, 2432, 1216, 608, 304, 152, 76, 38] ∧
    (oneCount 485 19 12).Prime ∧
    (∀ i : Fin (oneCount 485 19 12),
      loopWeightZ 485 19 12 i = (((![2, 32, 8] : Fin 3 → ℤ) (i.cast oneCount_485_19_12)) : ℝ)) ∧
    (5 : ℕ).Prime ∧
    (5 : ℤ) ∣ ((2 : ℤ) ^ zeroCount 485 19 12 - (3 : ℤ) ^ oneCount 485 19 12) ∧
    5 ≠ oneCount 485 19 12 ∧
    GeneratesUnitsMod 5 (oneCount 485 19 12) ∧
    (loopMatrixM 485 19 12).det = -31752 ∧
    (loopMatrixR 485 19 12).det = 31752 ∧
    ¬ (5 : ℤ) ∣ (loopMatrixM 485 19 12).det ∧
    ¬ ((2 : ℤ) ^ 9 - (3 : ℤ) ^ 3) ∣ (loopMatrixM 485 19 12).det := by
  have htraj := map_iterate_range_of_step_list (L := loopList_485_19) (by decide)
    loopList_485_19_step
  have hν_prime : (oneCount 485 19 12).Prime := by rw [oneCount_485_19_12]; decide
  have hgen : GeneratesUnitsMod 5 (oneCount 485 19 12) := by
    rw [oneCount_485_19_12]; exact sburlati_fin3_mod5_witness.1
  let z : Fin (oneCount 485 19 12) → ℤ := fun i ↦
    (![2, 32, 8] : Fin 3 → ℤ) (i.cast oneCount_485_19_12)
  have hsum : ¬ (5 : ℤ) ∣ ∑ i : Fin (oneCount 485 19 12), z i :=
    not_dvd_sum_of_cast oneCount_485_19_12 ![2, 32, 8] (by decide)
  have hmod : ∃ i j : Fin (oneCount 485 19 12), i < j ∧ ¬ z i ≡ z j [ZMOD 5] :=
    exists_lt_not_modEq_of_cast oneCount_485_19_12 ![2, 32, 8] 0 2 (by decide) (by decide)
  have hp_dvd : (5 : ℤ) ∣ ((2 : ℤ) ^ zeroCount 485 19 12 - (3 : ℤ) ^ oneCount 485 19 12) := by
    rw [zeroCount_485_19_12, oneCount_485_19_12]; decide
  have hp_ne : 5 ≠ oneCount 485 19 12 := by rw [oneCount_485_19_12]; decide
  have hnot5 : ¬ (5 : ℤ) ∣ (loopMatrixM 485 19 12).det :=
    (prime_not_dvd_det_loopMatrixM_iff (by decide) startsIntegralLoopOfLength_485_19_12
      hν_prime z loopWeightZ_485_19_12 (by decide) hp_ne hgen).mpr ⟨hsum, hmod⟩
  have hnot_mod : ¬ ((2 : ℤ) ^ 9 - (3 : ℤ) ^ 3) ∣ (loopMatrixM 485 19 12).det :=
    not_dvd_sub_pow_of_eq zeroCount_485_19_12 oneCount_485_19_12 <|
      not_two_pow_sub_three_pow_dvd_det_loopMatrixM (by decide)
        startsIntegralLoopOfLength_485_19_12 hν_prime z loopWeightZ_485_19_12 (by decide)
        hp_dvd hp_ne hgen hsum hmod
  exact ⟨by decide, by decide, startsIntegralLoopOfLength_485_19_12, htraj, hν_prime,
    loopWeightZ_485_19_12, by decide, hp_dvd, hp_ne, hgen, det_loopMatrixM_485_19_12,
    det_loopMatrixR_485_19_12, hnot5, hnot_mod⟩

private def loopList_101_19 : List ℕ := [19, 158, 79, 338, 169, 608, 304, 152, 76, 38]

private lemma loopList_101_19_step :
    ∀ k < loopList_101_19.length,
      (if loopList_101_19.getD k 0 % 2 = 1 then 3 * loopList_101_19.getD k 0 + 101
       else loopList_101_19.getD k 0 / 2) =
        loopList_101_19.getD ((k + 1) % loopList_101_19.length) 0 := by decide

/-- Worked example $(\gamma, n, N) = (101, 19, 10)$ with fractional-exponent weights
$(2, 2^{11/3}, 2^{7/3})$, verifying $\det \mathcal{M}_{19} = -1800$ and
$\det \mathcal{R}_{19} = 1800$. -/
theorem det_loopMatrix_example_19_101 :
    StartsIntegralLoopOfLength 101 19 10 ∧
    oneCount 101 19 10 = 3 ∧
    zeroCount 101 19 10 = 7 ∧
    (loopMatrixM 101 19 10).det = -1800 ∧
    (loopMatrixR 101 19 10).det = 1800 := by
  have hloop : StartsIntegralLoopOfLength 101 19 10 :=
    startsIntegralLoopOfLength_of_step_list (L := loopList_101_19) (by decide)
      loopList_101_19_step (by decide)
  have hone : oneCount 101 19 10 = 3 :=
    oneCount_of_step_list (L := loopList_101_19) (by decide) loopList_101_19_step (by decide)
  have hzero : zeroCount 101 19 10 = 7 := by
    have hp := zeroCount_add_oneCount 101 19 10; omega
  have hgap : ∀ j : Fin (oneCount 101 19 10),
      loopGapVec 101 19 10 j = (![1, 1, 5] : Fin 3 → ℕ) (j.cast hone) :=
    loopGapVec_eq_of_oddIndex hone ![0, 2, 4] ![1, 1, 5]
      (oddIndex_of_step_list (L := loopList_101_19) (by decide) loopList_101_19_step
        ![0, 2, 4] (by decide) (by decide) hone)
      (by decide) (by decide)
  have hdetM : (loopMatrixM 101 19 10).det = -1800 := by
    rw [det_loopMatrixM_eq_of_loopGapVec hone (by decide) ![1, 1, 5] hgap]; decide
  have hdetR : (loopMatrixR 101 19 10).det = 1800 := by
    have hdet := det_loopMatrixM_eq_sign_mul_det_loopMatrixR (by decide : 0 < 19) hloop
    rw [hdetM, sign_revPerm_of_eq_three hone] at hdet; norm_num at hdet; linarith
  exact ⟨hloop, hone, hzero, hdetM, hdetR⟩

private def loopList_1048333_184337 : List ℕ :=
  [184337, 1601344, 800672, 400336, 200168, 100084, 50042, 25021, 1123396, 561698,
   280849, 1890880, 945440, 472720, 236360, 118180, 59090, 29545, 1136968, 568484,
   284242, 142121, 1474696, 737348, 368674]

private lemma loopList_1048333_184337_step :
    ∀ k < loopList_1048333_184337.length,
      (if loopList_1048333_184337.getD k 0 % 2 = 1 then
        3 * loopList_1048333_184337.getD k 0 + 1048333
       else loopList_1048333_184337.getD k 0 / 2) =
        loopList_1048333_184337.getD ((k + 1) % loopList_1048333_184337.length) 0 := by decide

/-- Five-step prime-order worked example $(\gamma, n, N, p) = (1048333, 184337, 25, 13)$ with
$\nu = 5$, $\rho = 20$, $m = (6, 2, 6, 3, 3)$, and $z = (256, 128, 512, 128, 512)$, establishing
$13 \nmid \det \mathcal{M}_{184337}$ and $2^{20} - 3^5 \nmid \det \mathcal{M}_{184337}$ via the
central theorem without expanding the $5 \times 5$ determinant. -/
theorem central_theorem_example_184337_1048333 :
    StartsIntegralLoopOfLength 1048333 184337 25 ∧
    ∃ hν : oneCount 1048333 184337 25 = 5,
      zeroCount 1048333 184337 25 = 20 ∧
      (∀ i : Fin (oneCount 1048333 184337 25),
        loopWeightZ 1048333 184337 25 i =
          ((![256, 128, 512, 128, 512] (i.cast hν) : ℤ) : ℝ)) ∧
      GeneratesUnitsMod 13 5 ∧
      ¬ (13 : ℤ) ∣ (loopMatrixM 1048333 184337 25).det ∧
      ¬ ((2 : ℤ) ^ 20 - (3 : ℤ) ^ 5) ∣ (loopMatrixM 1048333 184337 25).det := by
  have hloop : StartsIntegralLoopOfLength 1048333 184337 25 :=
    startsIntegralLoopOfLength_of_step_list (L := loopList_1048333_184337) (by decide)
      loopList_1048333_184337_step (by decide)
  have hone : oneCount 1048333 184337 25 = 5 :=
    oneCount_of_step_list (L := loopList_1048333_184337) (by decide)
      loopList_1048333_184337_step (by decide)
  have hzero : zeroCount 1048333 184337 25 = 20 := by
    have hp := zeroCount_add_oneCount 1048333 184337 25; omega
  have hgap : ∀ j : Fin (oneCount 1048333 184337 25),
      loopGapVec 1048333 184337 25 j = (![6, 2, 6, 3, 3] : Fin 5 → ℕ) (j.cast hone) :=
    loopGapVec_eq_of_oddIndex hone ![0, 7, 10, 17, 21] ![6, 2, 6, 3, 3]
      (oddIndex_of_step_list (L := loopList_1048333_184337) (by decide)
        loopList_1048333_184337_step ![0, 7, 10, 17, 21] (by decide) (by decide) hone)
      (by decide) (by decide)
  have hz : ∀ i : Fin (oneCount 1048333 184337 25),
      loopWeightZ 1048333 184337 25 i =
        ((![256, 128, 512, 128, 512] (i.cast hone) : ℤ) : ℝ) :=
    loopWeightZ_eq_of_loopGapVec hone ![6, 2, 6, 3, 3] ![256, 128, 512, 128, 512] hgap
      (by decide)
  have hgen5 : GeneratesUnitsMod 13 5 := by
    rw [generatesUnitsMod_iff]
    let u : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
    refine ⟨u, by decide, ?_⟩
    rw [Subgroup.eq_top_iff']; intro v
    have hv : v = u ^ (0 : ℕ) ∨ v = u ^ (1 : ℕ) ∨ v = u ^ (2 : ℕ) ∨ v = u ^ (3 : ℕ) := by
      revert v; decide
    rcases hv with rfl | rfl | rfl | rfl <;> exact Subgroup.pow_mem _ (Subgroup.mem_zpowers u) _
  have hgen : GeneratesUnitsMod 13 (oneCount 1048333 184337 25) := by rwa [hone]
  have hν_prime : (oneCount 1048333 184337 25).Prime := by rw [hone]; decide
  let z : Fin (oneCount 1048333 184337 25) → ℤ := fun i ↦
    (![256, 128, 512, 128, 512] : Fin 5 → ℤ) (i.cast hone)
  have hsum : ¬ (13 : ℤ) ∣ ∑ i : Fin (oneCount 1048333 184337 25), z i :=
    not_dvd_sum_of_cast hone ![256, 128, 512, 128, 512] (by decide)
  have hmod : ∃ i j : Fin (oneCount 1048333 184337 25), i < j ∧ ¬ z i ≡ z j [ZMOD 13] :=
    exists_lt_not_modEq_of_cast hone ![256, 128, 512, 128, 512] 0 1 (by decide) (by decide)
  have hp_dvd : (13 : ℤ) ∣
      ((2 : ℤ) ^ zeroCount 1048333 184337 25 - (3 : ℤ) ^ oneCount 1048333 184337 25) := by
    rw [hzero, hone]; decide
  have hp_ne : 13 ≠ oneCount 1048333 184337 25 := by rw [hone]; decide
  have hnot13 : ¬ (13 : ℤ) ∣ (loopMatrixM 1048333 184337 25).det :=
    (prime_not_dvd_det_loopMatrixM_iff (by decide) hloop hν_prime z hz (by decide) hp_ne
      hgen).mpr ⟨hsum, hmod⟩
  have hnot_mod : ¬ ((2 : ℤ) ^ 20 - (3 : ℤ) ^ 5) ∣ (loopMatrixM 1048333 184337 25).det :=
    not_dvd_sub_pow_of_eq hzero hone <|
      not_two_pow_sub_three_pow_dvd_det_loopMatrixM (by decide) hloop hν_prime z hz (by decide)
        hp_dvd hp_ne hgen hsum hmod
  exact ⟨hloop, hone, hzero, hz, hgen5, hnot13, hnot_mod⟩

end Papers.arxiv_2310_07071
