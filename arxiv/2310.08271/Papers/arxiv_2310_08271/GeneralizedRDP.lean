module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v1), https://arxiv.org/abs/2310.08271v1, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08271.Defs
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Data.Int.GCD

/-!
# Classical BR / IP / Shortened IP Codes and Generalized RDP via V-ESIP

This module formalizes Section II and Section III of Yu, Han, Yuan, and Zhang
(`arXiv:2310.08271v1`):

* Invertibility of $x$ and $x^d - 1$ ($\gcd(d, p) = 1$, $p$ odd) in $\mathbb{R}_{p,1}$, the
  Blaum–Roth `(p, p - r)` MDS array theorem (`isMDSArrayCode_brCode`), and Remark 1
  (`etbrCode_eq_ringCheckedCode_brParityMatrix`).
* Explicit non-MDS witness for the Independent-Parity code `ipCode 7 4`
  (`not_isMDSArrayCode_ipCode_seven_four`).
* Remark 2 (`esipCode_eq_ringCheckedCode_shortenedIPParityMatrix`) and the binary MDS equivalence
  for shortened IP codes (`isMDSArrayCode_shortenedIPCode_iff`).
* Lemma 1: explicit block structure of
  $\mathcal{T}_{r,p+r-1,p}(H')$ for `grdpHMatrix p r`, parity-column shift equations, exact
  equality `vesipCode_grdp_eq_genRDPCode`, and column-reversal MDS equivalence
  `isMDSRingCode_esip_grdp_iff_shortenedIP` with `shortenedIPCode`.

## Main declarations

* `Papers.arxiv_2310_08271.isUnit_basePolyGen`,
  `Papers.arxiv_2310_08271.isUnit_basePolyGen_pow_sub_one_of_prime`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_brCode`,
  `Papers.arxiv_2310_08271.etbrCode_eq_ringCheckedCode_brParityMatrix`
* `Papers.arxiv_2310_08271.not_isMDSArrayCode_ipCode_seven_four`
* `Papers.arxiv_2310_08271.esipCode_eq_ringCheckedCode_shortenedIPParityMatrix`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_shortenedIPCode_iff`
* `Papers.arxiv_2310_08271.grdpHMatrix`,
  `Papers.arxiv_2310_08271.blockTruncCirculant_grdp_eq`,
  `Papers.arxiv_2310_08271.grdp_parity_col_eq`,
  `Papers.arxiv_2310_08271.vesipCode_grdp_eq_genRDPCode`,
  `Papers.arxiv_2310_08271.isMDSRingCode_esip_grdp_iff_shortenedIP`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v1`, lines 238–350, 428–515):
  `\label{sec:2a}`, `\label{eq:101}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Polynomial
open scoped Matrix

/-! ### Units in $\mathbb{R}_{p,\tau}$, Blaum–Roth MDS Theorem, and Remark 1 -/

/-- The generator $x \in \mathbb{R}_{p,\tau}$ is a unit for all $p \ge 1$ and $\tau \ge 1$. -/
theorem isUnit_basePolyGen {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) : IsUnit (basePolyGen p τ) :=
  isUnit_iff_exists_inv.mpr ⟨basePolyGen p τ ^ (p * τ - 1), by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.mul_pos hp hτ), basePolyGen_pow_mul]⟩

/-- Every power $x^k \in \mathbb{R}_{p,\tau}$ is a unit for $p \ge 1$ and $\tau \ge 1$. -/
theorem isUnit_basePolyGen_pow {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ) (k : ℕ) :
    IsUnit (basePolyGen p τ ^ k) :=
  (isUnit_basePolyGen hp hτ).pow k

/-- For odd $p$ and $d$ coprime to $p$, $x^d - 1$ is a unit in $\mathbb{R}_{p,1}$. -/
theorem isUnit_basePolyGen_pow_sub_one_of_coprime {p d : ℕ} (hp : Odd p)
    (hcop : Nat.Coprime d p) : IsUnit (basePolyGen p 1 ^ d - 1) := by
  have hunit1 : IsUnit (basePolyGen p 1 - 1) := by
    have heq : basePolyGen p 1 - 1 = basePolyMk p 1 (X ^ 1 + 1) := by
      rw [sub_eq_add_neg, basePolyRing_neg_eq, basePolyGen_def, pow_one, map_add, map_one]
    rw [heq, isUnit_basePolyMk_iff_isCoprime]
    exact isCoprime_X_pow_add_one_allOneStepPoly hp 1
  rcases Nat.eq_or_lt_of_le hp.pos with hp1 | hp1
  · have h1p : p = 1 := hp1.symm
    subst h1p
    have hpow1 : basePolyGen 1 1 ^ 1 = 1 := by simpa [mul_one] using basePolyGen_pow_mul 1 1
    have hx1 : basePolyGen 1 1 = 1 := by simpa using hpow1
    simpa [hx1] using hunit1
  · obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp1
    have hdk : d * k = p * (d * k / p) + 1 := by
      have hdiv := (Nat.div_add_mod (d * k) p).symm
      rw [hk] at hdiv
      exact hdiv
    have hpow : (basePolyGen p 1 ^ d) ^ k = basePolyGen p 1 := by
      rw [← pow_mul, hdk, pow_add, pow_mul, pow_one]
      have hp_pow : basePolyGen p 1 ^ p = 1 := by simpa [mul_one] using basePolyGen_pow_mul p 1
      rw [hp_pow, one_pow, one_mul]
    have hdvd : basePolyGen p 1 ^ d - 1 ∣ (basePolyGen p 1 ^ d) ^ k - 1 ^ k :=
      sub_dvd_pow_sub_pow (basePolyGen p 1 ^ d) 1 k
    rw [hpow, one_pow] at hdvd
    exact isUnit_of_dvd_unit hdvd hunit1

/-- For any odd prime $p$ and $0 < d < p$, $x^d - 1$ is a unit in $\mathbb{R}_{p,1}$. -/
theorem isUnit_basePolyGen_pow_sub_one_of_prime {p d : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hd_pos : 0 < d) (hd_lt : d < p) : IsUnit (basePolyGen p 1 ^ d - 1) :=
  isUnit_basePolyGen_pow_sub_one_of_coprime (hp.odd_of_ne_two hp2.ne')
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm

/-- Every $r \times r$ column submatrix of $H_{BR}$ is the transpose of an $r \times r$
Vandermonde matrix over $\mathbb{R}_{p,1}$. -/
theorem brParityMatrix_submatrix_eq_vandermonde_transpose {p r : ℕ} (f : Fin r ↪ Fin p) :
    (brParityMatrix p r).submatrix id f =
      (Matrix.vandermonde fun j : Fin r ↦ basePolyGen p 1 ^ (f j).1)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, brParityMatrix_apply, Matrix.transpose_apply,
    Matrix.vandermonde_apply]
  rw [← pow_mul, mul_comm]

/-- For a prime $p$ and $r < p$, `ringCheckedCode (brParityMatrix p r)` is a $(p, p - r)$ MDS
code over $\mathbb{R}_{p,1}$. -/
theorem isMDSRingCode_brParityMatrix {p r : ℕ} (hp : Nat.Prime p) (hr : r < p) :
    IsMDSRingCode (ringCheckedCode (brParityMatrix p r)) (p - r) := by
  rw [isMDSRingCode_ringCheckedCode_iff_isUnit_det hp.pos Nat.one_pos hr.le]
  intro f
  rw [brParityMatrix_submatrix_eq_vandermonde_transpose f, Matrix.det_transpose,
    Matrix.det_vandermonde, IsUnit.prod_univ_iff]
  intro i
  rw [IsUnit.prod_iff]
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hp2 : 2 < p := by omega
  have hne : (f i).1 ≠ (f j).1 := fun h ↦ hij.ne (f.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfac : basePolyGen p 1 ^ (f j).1 - basePolyGen p 1 ^ (f i).1 =
        basePolyGen p 1 ^ (f i).1 * (basePolyGen p 1 ^ ((f j).1 - (f i).1) - 1) := by
      rw [mul_sub_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hfac]
    exact (isUnit_basePolyGen_pow hp.pos Nat.one_pos (f i).1).mul
      (isUnit_basePolyGen_pow_sub_one_of_prime hp hp2 (Nat.sub_pos_of_lt hlt) (by omega))
  · have hfac : basePolyGen p 1 ^ (f j).1 - basePolyGen p 1 ^ (f i).1 =
        -(basePolyGen p 1 ^ (f j).1 * (basePolyGen p 1 ^ ((f i).1 - (f j).1) - 1)) := by
      rw [mul_sub_one, ← pow_add, Nat.add_sub_cancel' hgt.le, neg_sub]
    rw [hfac]
    exact ((isUnit_basePolyGen_pow hp.pos Nat.one_pos (f j).1).mul
      (isUnit_basePolyGen_pow_sub_one_of_prime hp hp2 (Nat.sub_pos_of_lt hgt) (by omega))).neg

/-- Blaum–Roth MDS theorem: for any prime $p$ and $r < p$, $\mathrm{BR}(p, r)$
is a binary $(p, p - r)$ MDS array code. -/
theorem isMDSArrayCode_brCode {p r : ℕ} (hp : Nat.Prime p) (hr : r < p) :
    TauCeti.IsMDSArrayCode (brCode p r hp.pos) (p - r) := by
  rw [brCode_def, TauCeti.isMDSArrayCode_map_arrayEquiv, isMDSArrayCode_ringCodeToArrayCode_iff]
  exact isMDSRingCode_brParityMatrix hp hr

/-- Remark 1 (`\label{sec:3}`, line 429): evaluating `etbrCode` at the Vandermonde matrix
$H_{i,j} = x^{i j}$ over $\mathbb{R}$ ($\tau = 1$) yields the Blaum–Roth code over
$\mathbb{R}_{p,1}$. -/
theorem etbrCode_eq_ringCheckedCode_brParityMatrix (p r : ℕ) :
    etbrCode p 1 r p (Matrix.of fun i j ↦ TauCeti.binaryCyclicGen (p * 1) ^ (i.1 * j.1)) =
      ringCheckedCode (brParityMatrix p r) := by
  rw [etbrCode_def]
  congr 1
  ext i j
  simp [Matrix.map_apply, brParityMatrix_apply, modBaseRingHom_gen]

/-! ### Non-MDS witness for IP codes -/

private lemma allOneStepPoly_seven_one_factor :
    allOneStepPoly 7 1 =
      (X ^ 3 + X + 1 : (ZMod 2)[X]) * (X ^ 3 + X ^ 2 + 1) := by
  rw [allOneStepPoly_def]
  simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one]
  calc
    1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6
        = (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) + (X ^ 3 + X ^ 3 : (ZMod 2)[X]) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
    _ = (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) := by ring

/-- Negative witness (`\label{sec:2.b}`, lines 293–294): $\mathrm{IP}(7 + 4, 4)$ is not a binary
$(11, 7)$ MDS array code; columns `0, 1, 3, 9` form a singular $4 \times 4$ minor divisible by
$x^3 + x + 1 \mid f_{7,1}(x)$. -/
theorem not_isMDSArrayCode_ipCode_seven_four :
    ¬ TauCeti.IsMDSArrayCode (ipCode 7 4 (by decide)) 7 := by
  intro hmds
  rw [ipCode_def, TauCeti.isMDSArrayCode_map_arrayEquiv,
    isMDSArrayCode_ringCodeToArrayCode_iff,
    isMDSRingCode_ringCheckedCode_iff_isUnit_det (by decide) Nat.one_pos (by decide)] at hmds
  let f : Fin 4 ↪ Fin (7 + 4) := ⟨![0, 1, 3, 9], by decide⟩
  have hu : IsUnit ((ipParityMatrix 7 4).submatrix id f).det := hmds f
  let M : Matrix (Fin 4) (Fin 4) (BasePolyRing 7 1) := (ipParityMatrix 7 4).submatrix id f
  have hcol3 : ∀ i : Fin 4, M i 3 = if i.1 = 2 then 1 else 0 := fun i ↦ by
    simp [M, f, ipParityMatrix_apply_right]
  have hdet_exp : M.det =
      (-1) ^ (2 + 3 : ℕ) * M 2 3 *
        (M.submatrix (2 : Fin 4).succAbove (3 : Fin 4).succAbove).det := by
    rw [Matrix.det_succ_column M 3, Finset.sum_eq_single 2]
    · rfl
    · intro i _ hi2
      simp [hcol3 i, show i.1 ≠ 2 from fun h ↦ hi2 (Fin.ext h)]
    · intro hmem
      exact absurd (Finset.mem_univ (2 : Fin 4)) hmem
  have hM_left : ∀ i j : Fin 4, (f j).1 < 7 → M i j = basePolyGen 7 1 ^ (i.1 * (f j).1) :=
    fun i j hj ↦ by simp [M, ipParityMatrix_apply_left _ _ _ hj, brParityMatrix_apply]
  have h23 : M 2 3 = 1 := by rw [hcol3 2]; simp
  have hdet_eq : M.det =
      basePolyGen 7 1 ^ 6 + basePolyGen 7 1 ^ 3 + basePolyGen 7 1 ^ 2 + basePolyGen 7 1 := by
    rw [hdet_exp, h23]
    simp only [basePolyRing_neg_eq, Matrix.det_fin_three, Matrix.submatrix_apply]
    have h00 : M ((2 : Fin 4).succAbove 0) ((3 : Fin 4).succAbove 0) = 1 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 0).1 *
        (f ((3 : Fin 4).succAbove 0)).1 = 0 by decide, pow_zero]
    have h01 : M ((2 : Fin 4).succAbove 0) ((3 : Fin 4).succAbove 1) = 1 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 0).1 *
        (f ((3 : Fin 4).succAbove 1)).1 = 0 by decide, pow_zero]
    have h02 : M ((2 : Fin 4).succAbove 0) ((3 : Fin 4).succAbove 2) = 1 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 0).1 *
        (f ((3 : Fin 4).succAbove 2)).1 = 0 by decide, pow_zero]
    have h10 : M ((2 : Fin 4).succAbove 1) ((3 : Fin 4).succAbove 0) = 1 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 1).1 *
        (f ((3 : Fin 4).succAbove 0)).1 = 0 by decide, pow_zero]
    have h11 : M ((2 : Fin 4).succAbove 1) ((3 : Fin 4).succAbove 1) = basePolyGen 7 1 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 1).1 *
        (f ((3 : Fin 4).succAbove 1)).1 = 1 by decide, pow_one]
    have h12 : M ((2 : Fin 4).succAbove 1) ((3 : Fin 4).succAbove 2) = basePolyGen 7 1 ^ 3 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 1).1 *
        (f ((3 : Fin 4).succAbove 2)).1 = 3 by decide]
    have h20 : M ((2 : Fin 4).succAbove 2) ((3 : Fin 4).succAbove 0) = 1 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 2).1 *
        (f ((3 : Fin 4).succAbove 0)).1 = 0 by decide, pow_zero]
    have h21 : M ((2 : Fin 4).succAbove 2) ((3 : Fin 4).succAbove 1) = basePolyGen 7 1 ^ 3 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 2).1 *
        (f ((3 : Fin 4).succAbove 1)).1 = 3 by decide]
    have h22 : M ((2 : Fin 4).succAbove 2) ((3 : Fin 4).succAbove 2) = basePolyGen 7 1 ^ 2 := by
      rw [hM_left _ _ (by decide), show ((2 : Fin 4).succAbove 2).1 *
        (f ((3 : Fin 4).succAbove 2)).1 = 7 + 2 by decide, pow_add,
        show basePolyGen 7 1 ^ 7 = 1 by simpa [mul_one] using basePolyGen_pow_mul 7 1, one_mul]
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [sub_eq_add_neg, basePolyRing_neg_eq, one_pow, mul_one, one_mul]
    have ha : basePolyGen 7 1 ^ 3 + basePolyGen 7 1 ^ 3 = 0 := basePolyRing_add_self _
    have hb : basePolyGen 7 1 ^ 3 * basePolyGen 7 1 ^ 3 = basePolyGen 7 1 ^ 6 := by ring
    calc
      basePolyGen 7 1 * basePolyGen 7 1 ^ 2 + basePolyGen 7 1 ^ 3 * basePolyGen 7 1 ^ 3 +
          basePolyGen 7 1 ^ 2 + basePolyGen 7 1 ^ 3 + basePolyGen 7 1 ^ 3 + basePolyGen 7 1
          = basePolyGen 7 1 ^ 6 + basePolyGen 7 1 ^ 3 + basePolyGen 7 1 ^ 2 +
              basePolyGen 7 1 + (basePolyGen 7 1 ^ 3 + basePolyGen 7 1 ^ 3) := by
            rw [hb]; ring
      _ = basePolyGen 7 1 ^ 6 + basePolyGen 7 1 ^ 3 + basePolyGen 7 1 ^ 2 + basePolyGen 7 1 := by
            rw [ha, add_zero]
  have hfac_det : M.det = basePolyMk 7 1 (X ^ 3 + X) * basePolyMk 7 1 (X ^ 3 + X + 1) := by
    rw [hdet_eq, ← map_mul]
    have hmul : (X ^ 3 + X : (ZMod 2)[X]) * (X ^ 3 + X + 1) =
        (X ^ 6 + X ^ 3 + X ^ 2 + X) + (X ^ 4 + X ^ 4) := by ring
    have heq := congrArg (basePolyMk 7 1) hmul
    simp only [map_add, map_pow, ← basePolyGen_def, basePolyRing_add_self, add_zero] at heq
    exact heq.symm
  have hkill : basePolyMk 7 1 (X ^ 3 + X + 1) * basePolyMk 7 1 (X ^ 3 + X ^ 2 + 1) = 0 := by
    rw [← map_mul, ← allOneStepPoly_seven_one_factor, basePolyMk_def]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
  have hzero : M.det * basePolyMk 7 1 (X ^ 3 + X ^ 2 + 1) = 0 := by
    rw [hfac_det, mul_assoc, hkill, mul_zero]
  obtain ⟨u, hu_eq⟩ := hu
  have hq0 : basePolyMk 7 1 (X ^ 3 + X ^ 2 + 1) = 0 := by
    calc
      basePolyMk 7 1 (X ^ 3 + X ^ 2 + 1)
          = (↑u⁻¹ * M.det) * basePolyMk 7 1 (X ^ 3 + X ^ 2 + 1) := by
            rw [← hu_eq, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (M.det * basePolyMk 7 1 (X ^ 3 + X ^ 2 + 1)) := mul_assoc _ _ _
      _ = 0 := by rw [hzero, mul_zero]
  rw [basePolyMk_def] at hq0
  have hdvd : allOneStepPoly 7 1 ∣ (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) :=
    Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hq0)
  have hne0 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ≠ 0 := fun hz ↦ by
    have hc := congrArg (fun q : (ZMod 2)[X] ↦ q.coeff 0) hz
    simp at hc
  have hle : (allOneStepPoly 7 1).natDegree ≤ (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree :=
    natDegree_le_of_dvd hdvd hne0
  have hd_left : (allOneStepPoly 7 1).natDegree = 6 := by
    rw [natDegree_allOneStepPoly (by decide)]
  have hd_right : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree ≤ 3 := by compute_degree!
  omega

/-! ### Remark 2 and Shortened IP ↔ ESIP MDS Bridge -/

/-- Remark 2 (`\label{sec:3}`, line 440): evaluating `esipCode` at the Blaum–Roth Vandermonde
matrix over $\mathbb{R}$ ($\tau = 1$) gives the shortened IP code over $\mathbb{R}_{p,1}$. -/
theorem esipCode_eq_ringCheckedCode_shortenedIPParityMatrix (p r : ℕ) :
    esipCode p 1 r p (Matrix.of fun i j ↦ TauCeti.binaryCyclicGen (p * 1) ^ (i.1 * j.1)) =
      ringCheckedCode (shortenedIPParityMatrix p r) := by
  rw [esipCode_def, map_modBaseRingHom_esipMatrix, shortenedIPParityMatrix_def]
  congr 2
  ext i j
  simp [Matrix.map_apply, brParityMatrix_apply, modBaseRingHom_gen]

/-- Binary MDS array equivalence for the shortened IP code $\mathrm{SIP}(p + r - 1, r)$:
`shortenedIPCode p r hp` is $(p + r - 1, p - 1)$
binary MDS iff `ringCheckedCode (shortenedIPParityMatrix p r)` is $(p + r - 1, p - 1)$
ring MDS. -/
theorem isMDSArrayCode_shortenedIPCode_iff {p r : ℕ} (hp : 0 < p) :
    TauCeti.IsMDSArrayCode (shortenedIPCode p r hp) (p - 1) ↔
      IsMDSRingCode (ringCheckedCode (shortenedIPParityMatrix p r)) (p - 1) := by
  rw [shortenedIPCode_def, TauCeti.isMDSArrayCode_map_arrayEquiv,
    isMDSArrayCode_ringCodeToArrayCode_iff]

/-! ### Lemma 1: Generalized RDP Codes as V-ESIP Codes -/

/-- The $r \times p$ Vandermonde-type parity-check matrix $H$ over $\mathbb{R} =
\mathbb{F}_2[x]/\langle x^p + 1\rangle$ realizing generalized RDP codes,
with $(i, j)$-entry $(x^{p - j})^i$. -/
noncomputable def grdpHMatrix (p r : ℕ) : Matrix (Fin r) (Fin p) (TauCeti.BinaryCyclicRing p) :=
  Matrix.of fun i j ↦ (TauCeti.binaryCyclicGen p ^ (p - j.1)) ^ i.1

/-- Defining formula for `grdpHMatrix`. -/
theorem grdpHMatrix_def (p r : ℕ) :
    grdpHMatrix p r = Matrix.of fun i j ↦ (TauCeti.binaryCyclicGen p ^ (p - j.1)) ^ i.1 := by rfl

/-- Entrywise evaluation of `grdpHMatrix`. -/
@[simp, grind =]
theorem grdpHMatrix_apply (p r : ℕ) (i : Fin r) (j : Fin p) :
    grdpHMatrix p r i j = (TauCeti.binaryCyclicGen p ^ (p - j.1)) ^ i.1 := by rfl

/-- Row `0` of `grdpHMatrix p r` consists of all ones. -/
theorem grdpHMatrix_zero_row (p r : ℕ) (hr : 0 < r) (j : Fin p) :
    grdpHMatrix p r ⟨0, hr⟩ j = 1 := by
  simp [grdpHMatrix_apply]

/-- Column `0` of `grdpHMatrix p r` consists of all ones ($p \ge 1$). -/
theorem grdpHMatrix_zero_col (p r : ℕ) (i : Fin r) (hp : 0 < p) :
    grdpHMatrix p r i ⟨0, hp⟩ = 1 := by
  simp [grdpHMatrix_apply, TauCeti.binaryCyclicGen_pow_self]

/-- Multiplicative row recurrence $h_{i+1, j} = h_{i, j} \cdot x^{p - j}$ for `grdpHMatrix`. -/
theorem grdpHMatrix_succ_row (p r : ℕ) {i : ℕ} (hi : i + 1 < r) (j : Fin p) :
    grdpHMatrix p r ⟨i + 1, hi⟩ j =
      grdpHMatrix p r ⟨i, Nat.lt_of_succ_lt hi⟩ j * TauCeti.binaryCyclicGen p ^ (p - j.1) := by
  simp [grdpHMatrix_apply, pow_succ]

/-- Explicit block structure of $\mathcal{T}_{r, p + r - 1, p}(H')$. -/
theorem blockTruncCirculant_grdp_eq (p r : ℕ) (i : Fin r) (u : Fin (p - 1))
    (j : Fin (p + r - 1)) (v : Fin (p - 1)) :
    blockTruncCirculant r (p + r - 1) p 1 (esipMatrix (grdpHMatrix p r)) (i, u) (j, v) =
      if j.1 < p then
        if i.1 = 0 ∨ j.1 = 0 then (if u = v then 1 else 0)
        else truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * i.1)) u v
      else
        if i.1 = j.1 - p + 1 then (if u = v then 1 else 0) else 0 := by
  rw [blockTruncCirculant_apply, esipMatrix_def]
  by_cases hj : j.1 < p
  · simp only [hj, ↓reduceIte, appendTailIdentity_apply_left, grdpHMatrix_apply]
    by_cases hij : i.1 = 0 ∨ j.1 = 0
    · simp only [hij, ↓reduceIte]
      rcases hij with hi0 | hj0
      · have h1 : (TauCeti.binaryCyclicGen p ^ (p - j.1)) ^ i.1 = 1 := by rw [hi0, pow_zero]
        rw [h1, truncCirculant_diag_one, Matrix.one_apply]
      · have h1 : (TauCeti.binaryCyclicGen p ^ (p - j.1)) ^ i.1 = 1 := by
          rw [hj0, Nat.sub_zero, TauCeti.binaryCyclicGen_pow_self, one_pow]
        rw [h1, truncCirculant_diag_one, Matrix.one_apply]
    · simp only [hij, ↓reduceIte, ← pow_mul]
  · simp only [hj, ↓reduceIte]
    rw [appendTailIdentity_apply_right _ i hj]
    by_cases hi : i.1 = j.1 - p + 1
    · simp only [hi, ↓reduceIte, truncCirculant_diag_one, Matrix.one_apply]
    · simp only [hi, ↓reduceIte, map_zero, Matrix.zero_apply]

/-- Appending an imaginary zero bit (`0` at row index `p - 1`) to a $(p - 1)$-bit column vector
(`main_arxiv.tex:310`). -/
def zeroPadVec {p : ℕ} (b : Fin (p - 1) → ZMod 2) : Fin p → ZMod 2 :=
  fun t ↦ zeroPadRowBit b t.1

/-- Defining formula for `zeroPadVec`. -/
theorem zeroPadVec_def {p : ℕ} (b : Fin (p - 1) → ZMod 2) :
    zeroPadVec b = fun t ↦ zeroPadRowBit b t.1 := by rfl

/-- Entrywise evaluation of `zeroPadVec`. -/
@[simp, grind =]
theorem zeroPadVec_apply {p : ℕ} (b : Fin (p - 1) → ZMod 2) (t : Fin p) :
    zeroPadVec b t = zeroPadRowBit b t.1 := by rfl

/-- Multiplying $\mathcal{A}_{1,1}(a)$ by $\mathbf{b}$ equals multiplying $\mathcal{A}_{1,0}(a)$
by $(\mathbf{b}, 0)$. -/
theorem truncCirculant_one_zero_mulVec_zeroPadVec {p : ℕ} (hp : 0 < p)
    (a : TauCeti.BinaryCyclicRing p) (b : Fin (p - 1) → ZMod 2) :
    truncCirculant p 1 1 a *ᵥ b = truncCirculant p 1 0 a *ᵥ zeroPadVec b := by
  ext u
  simp only [Matrix.mulVec, dotProduct]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  subst hq
  simp only [Nat.succ_sub_one, Nat.sub_zero]
  rw [Fin.sum_univ_castSucc]
  have hlast : truncCirculant (q + 1) 1 0 a u (Fin.last q) *
      zeroPadVec b (Fin.last q) = 0 := by
    simp [zeroPadVec_apply, zeroPadRowBit_of_ge]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmat : truncCirculant (q + 1) 1 1 a u v =
      truncCirculant (q + 1) 1 0 a u v.castSucc := by
    rw [truncCirculant_apply, truncCirculant_apply]
    rfl
  have hvec : b v = zeroPadVec b v.castSucc := by
    simp [zeroPadVec_apply]
  rw [hmat, hvec]

/-- $\mathcal{A}_{1,0}(a) \mathbf{v}$ is obtained by discarding the last entry of
$\mathcal{A}_{0,0}(a) \mathbf{v}$ (`main_arxiv.tex:499`). -/
theorem truncCirculant_one_zero_mulVec_eq_zero_zero {p : ℕ} (a : TauCeti.BinaryCyclicRing p)
    (v : Fin p → ZMod 2) (u : Fin (p - 1)) :
    (truncCirculant p 1 0 a *ᵥ v) u = (truncCirculant p 0 0 a *ᵥ v) ⟨u.1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, truncCirculant_apply]

/-- Multiplication by $\mathcal{A}_{0,0}(x^s)$ performs an up-cyclic shift by $s \bmod p$
(`main_arxiv.tex:500`). -/
theorem truncCirculant_zero_zero_gen_pow_mulVec {p : ℕ} (hp : 0 < p) (s : ℕ)
    (v : Fin p → ZMod 2) (t : Fin p) :
    (truncCirculant p 0 0 (TauCeti.binaryCyclicGen p ^ s) *ᵥ v) t =
      v ⟨(t.1 + s) % p, Nat.mod_lt _ hp⟩ := by
  have : NeZero p := ⟨hp.ne'⟩
  have hs_mod : TauCeti.binaryCyclicGen p ^ s = TauCeti.binaryCyclicGen p ^ (s % p) := by
    conv_lhs =>
      rw [← Nat.div_add_mod s p, pow_add, pow_mul, TauCeti.binaryCyclicGen_pow_self, one_pow]
    rw [one_mul]
  let c₀ : Fin p := ⟨(t.1 + s) % p, Nat.mod_lt _ hp⟩
  have hsum :
      (∑ c : Fin p, truncCirculant p 0 0 (TauCeti.binaryCyclicGen p ^ s) t c * v c) =
        ∑ c : Fin p,
          TauCeti.binaryCyclicRingEquivFin p (TauCeti.binaryCyclicGen p ^ (s % p))
            ⟨(p + c.1 - t.1) % p, Nat.mod_lt _ hp⟩ * v c := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hs_mod, truncCirculant_apply_coeff p 0 0]
  change (∑ c : Fin p, truncCirculant p 0 0 (TauCeti.binaryCyclicGen p ^ s) t c * v c) = _
  rw [hsum, Finset.sum_eq_single c₀]
  · rw [TauCeti.binaryCyclicRingEquivFin_gen_pow p ⟨s % p, Nat.mod_lt _ hp⟩]
    have hidx : (⟨(p + c₀.1 - t.1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
        ⟨s % p, Nat.mod_lt _ hp⟩ := by
      ext
      dsimp only [c₀]
      rw [← ZMod.natCast_eq_natCast_iff']
      have hle : t.1 ≤ p + (t.1 + s) % p := by omega
      simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add]
      ring
    rw [hidx, Pi.single_eq_same, one_mul]
  · intro c _ hc
    rw [TauCeti.binaryCyclicRingEquivFin_gen_pow p ⟨s % p, Nat.mod_lt _ hp⟩]
    have hne : (⟨(p + c.1 - t.1) % p, Nat.mod_lt _ hp⟩ : Fin p) ≠
        ⟨s % p, Nat.mod_lt _ hp⟩ := by
      intro heq
      apply hc
      ext
      dsimp only [c₀]
      have hval := congrArg Fin.val heq
      dsimp only at hval
      rw [← ZMod.natCast_eq_natCast_iff'] at hval
      have hle : t.1 ≤ p + c.1 := by omega
      simp only [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add] at hval
      have hc_eq : ((c.1 : ℕ) : ZMod p) = (((t.1 + s : ℕ) : ℕ) : ZMod p) := by
        calc
          ((c.1 : ℕ) : ZMod p) = (c.1 : ZMod p) - (t.1 : ZMod p) + (t.1 : ZMod p) := by ring
          _ = (s : ZMod p) + (t.1 : ZMod p) := by rw [hval]
          _ = (((t.1 + s : ℕ) : ℕ) : ZMod p) := by push_cast; ring
      rw [ZMod.natCast_eq_natCast_iff'] at hc_eq
      rwa [Nat.mod_eq_of_lt c.2] at hc_eq
    rw [Pi.single_eq_of_ne hne, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ c₀) hmem

/-- Action of $\mathcal{A}_{1,0}(x^{(p - j)i})$ on the zero-padded column vector $(\mathbf{b}, 0)$
(`main_arxiv.tex:497-503`). -/
theorem truncCirculant_one_zero_grdp_mulVec_zeroPadVec {p : ℕ} (hp : 0 < p)
    (i : ℕ) (j : Fin p) (b : Fin (p - 1) → ZMod 2) (u : Fin (p - 1)) :
    (truncCirculant p 1 0 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * i)) *ᵥ zeroPadVec b) u =
      zeroPadRowBit b ((p + u.1 - (i * j.1) % p) % p) := by
  rw [truncCirculant_one_zero_mulVec_eq_zero_zero,
    truncCirculant_zero_zero_gen_pow_mulVec hp ((p - j.1) * i), zeroPadVec_apply]
  congr 1
  rw [← ZMod.natCast_eq_natCast_iff']
  have hj_le : j.1 ≤ p := j.2.le
  have hmod_le : (i * j.1) % p ≤ p + u.1 := (Nat.mod_lt _ hp).le.trans (Nat.le_add_right p u.1)
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj_le,
    Nat.cast_sub hmod_le, ZMod.natCast_self, zero_sub, zero_add]
  ring

private lemma sum_filter_lt_eq {p r : ℕ} (hr : 0 < r) {α : Type*} [AddCommMonoid α]
    (g : Fin p → α) :
    (∑ j : Fin (p + r - 1), if hj : j.1 < p then g ⟨j.1, hj⟩ else 0) = ∑ j : Fin p, g j := by
  let gExt : Fin (p + r - 1) → α := fun j ↦ if hj : j.1 < p then g ⟨j.1, hj⟩ else 0
  have hrew : (∑ j : Fin (p + r - 1), if hj : j.1 < p then g ⟨j.1, hj⟩ else 0) =
      ∑ j : Fin (p + r - 1), if j.1 < p then gExt j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < p <;> simp [gExt, hj]
  rw [hrew, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
    (fun j hj ↦ by simp [gExt, (Finset.mem_filter.mp hj).2])

private lemma grdp_row_zero_mulVec {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r)
    (x : Fin (p + r - 1) → Fin (p - 1) → ZMod 2) (u : Fin (p - 1)) :
    (blockTruncCirculant r (p + r - 1) p 1 (esipMatrix (grdpHMatrix p r)) *ᵥ
        TauCeti.arrayFlattenLinearEquiv (ZMod 2) (Fin (p + r - 1)) (Fin (p - 1)) x)
        (⟨0, by omega⟩, u) =
      (∑ j : Fin (p - 1), x ⟨j.1, by omega⟩ u) + x ⟨p - 1, by omega⟩ u := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    TauCeti.arrayFlattenLinearEquiv_apply]
  have hblk : ∀ j : Fin (p + r - 1),
      (∑ v : Fin (p - 1),
        blockTruncCirculant r (p + r - 1) p 1 (esipMatrix (grdpHMatrix p r))
          (⟨0, by omega⟩, u) (j, v) * x j v) =
        if hj : j.1 < p then x ⟨j.1, by omega⟩ u else 0 := fun j ↦ by
    by_cases hj : j.1 < p
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single u]
      · rw [blockTruncCirculant_grdp_eq]; simp [hj]
      · intro v _ hv; rw [blockTruncCirculant_grdp_eq]; simp [hj, hv.symm]
      · intro hmem; exact absurd (Finset.mem_univ u) hmem
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [blockTruncCirculant_grdp_eq]; simp [hj]
  have hsum :
      (∑ j : Fin (p + r - 1), ∑ v : Fin (p - 1),
        blockTruncCirculant r (p + r - 1) p 1 (esipMatrix (grdpHMatrix p r))
          (⟨0, by omega⟩, u) (j, v) * x j v) =
      ∑ j : Fin (p + r - 1), if hj : j.1 < p then x ⟨j.1, by omega⟩ u else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hblk j
  have hsplit : (∑ j : Fin p, x ⟨j.1, by omega⟩ u) =
      (∑ j : Fin (p - 1), x ⟨j.1, by omega⟩ u) + x ⟨p - 1, by omega⟩ u := by
    have heqv := Fintype.sum_equiv (finCongr (by omega : p = (p - 1) + 1))
      (fun j : Fin p ↦ x ⟨j.1, by omega⟩ u)
      (fun j : Fin ((p - 1) + 1) ↦ x ⟨j.1, by omega⟩ u)
      (fun _ ↦ rfl)
    rw [heqv, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
  rw [hsum, sum_filter_lt_eq (by omega) (fun j : Fin p ↦ x ⟨j.1, by omega⟩ u), hsplit]

private lemma grdp_row_succ_mulVec {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r)
    (x : Fin (p + r - 1) → Fin (p - 1) → ZMod 2) (i : Fin (r - 1)) (u : Fin (p - 1)) :
    (blockTruncCirculant r (p + r - 1) p 1 (esipMatrix (grdpHMatrix p r)) *ᵥ
        TauCeti.arrayFlattenLinearEquiv (ZMod 2) (Fin (p + r - 1)) (Fin (p - 1)) x)
        (⟨i.1 + 1, by omega⟩, u) =
      (∑ j : Fin p,
          (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ
            x ⟨j.1, by omega⟩) u) +
        x ⟨p + i.1, by omega⟩ u := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    TauCeti.arrayFlattenLinearEquiv_apply]
  have hblk : ∀ j : Fin (p + r - 1),
      (∑ v : Fin (p - 1),
        blockTruncCirculant r (p + r - 1) p 1 (esipMatrix (grdpHMatrix p r))
          (⟨i.1 + 1, by omega⟩, u) (j, v) * x j v) =
      if hj : j.1 < p then
        (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ x j) u
      else if j.1 = p + i.1 then x j u else 0 := fun j ↦ by
    by_cases hj : j.1 < p
    · simp only [hj, ↓reduceDIte, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [blockTruncCirculant_grdp_eq]
      simp only [hj, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, Nat.sub_zero]
        have h1 : TauCeti.binaryCyclicGen p ^ (p * (i.1 + 1)) = 1 := by
          rw [pow_mul, TauCeti.binaryCyclicGen_pow_self, one_pow]
        rw [h1, truncCirculant_diag_one, Matrix.one_apply]
      · simp [hj0]
    · simp only [hj, ↓reduceDIte]
      by_cases hji : j.1 = p + i.1
      · simp only [hji, ↓reduceIte]
        rw [Finset.sum_eq_single u]
        · rw [blockTruncCirculant_grdp_eq]; simp [hji]
        · intro v _ hv; rw [blockTruncCirculant_grdp_eq]; simp [hji, hv.symm]
        · intro hmem; exact absurd (Finset.mem_univ u) hmem
      · simp only [hji, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [blockTruncCirculant_grdp_eq]
        have hne : i.1 ≠ j.1 - p := by omega
        simp [hj, hne]
  have hsum :
      (∑ j : Fin (p + r - 1), ∑ v : Fin (p - 1),
        blockTruncCirculant r (p + r - 1) p 1 (esipMatrix (grdpHMatrix p r))
          (⟨i.1 + 1, by omega⟩, u) (j, v) * x j v) =
      ∑ j : Fin (p + r - 1),
        if hj : j.1 < p then
          (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ x j) u
        else if j.1 = p + i.1 then x j u else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hblk j
  rw [hsum]
  let pCol : Fin (p + r - 1) := ⟨p + i.1, by omega⟩
  have hpCol_not : ¬ pCol.1 < p := by dsimp [pCol]; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pCol)]
  have hlast : (if hj : pCol.1 < p then
        (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - pCol.1) * (i.1 + 1))) *ᵥ
          x pCol) u
      else if pCol.1 = p + i.1 then x pCol u else 0) = x ⟨p + i.1, by omega⟩ u := by
    simp [hpCol_not, pCol]
  rw [hlast, add_comm]
  congr 1
  have hrest :
      (∑ j ∈ Finset.univ.erase pCol,
        if hj : j.1 < p then
          (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ x j) u
        else if j.1 = p + i.1 then x j u else 0) =
      ∑ j : Fin (p + r - 1),
        if hj : j.1 < p then
          (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ
            x ⟨j.1, by omega⟩) u
        else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pCol),
      dite_eq_right_iff.mpr (fun h ↦ absurd h hpCol_not), zero_add]
    refine Finset.sum_congr rfl fun j hjmem ↦ ?_
    have hjn : j.1 ≠ p + i.1 := fun h ↦ Finset.ne_of_mem_erase hjmem (Fin.ext h)
    by_cases hjlt : j.1 < p
    · simp [hjlt]
    · simp [hjlt, hjn]
  rw [hrest]
  exact sum_filter_lt_eq (by omega) (fun j : Fin p ↦
    (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ
      x ⟨j.1, by omega⟩) u)

/-- Parity-column equations for `x ∈ vesipCode p 1 r p (grdpHMatrix p r)`
($p, r \ge 2$): both the $\mathcal{A}_{1,1}$ form and the zero-padded $\mathcal{A}_{1,0}$ form. -/
theorem grdp_parity_col_eq {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r)
    {x : Fin (p + r - 1) → Fin (p - 1) → ZMod 2}
    (hx : x ∈ vesipCode p 1 r p (grdpHMatrix p r)) (i : Fin (r - 1)) :
    x ⟨p + i.1, by omega⟩ =
        ∑ j : Fin p,
          truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ
            x ⟨j.1, by omega⟩ ∧
      x ⟨p + i.1, by omega⟩ =
        ∑ j : Fin p,
          truncCirculant p 1 0 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ
            zeroPadVec (x ⟨j.1, by omega⟩) := by
  have h_main :
      x ⟨p + i.1, by omega⟩ =
        ∑ j : Fin p,
          truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ
            x ⟨j.1, by omega⟩ := by
    rw [vesipCode_def, TauCeti.mem_arrayCheckedBy_iff] at hx
    ext u
    have hrow := congrFun hx (⟨i.1 + 1, by omega⟩, u)
    rw [grdp_row_succ_mulVec hp hr x i u, Pi.zero_apply] at hrow
    simp only [Finset.sum_apply]
    set S := ∑ j : Fin p,
      (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i.1 + 1))) *ᵥ
        x ⟨j.1, by omega⟩) u
    calc
      x ⟨p + i.1, by omega⟩ u = x ⟨p + i.1, by omega⟩ u + (S + S) := by
        rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (S + x ⟨p + i.1, by omega⟩ u) + S := by ring
      _ = S := by rw [hrow, zero_add]
  refine ⟨h_main, ?_⟩
  rw [h_main]
  exact Finset.sum_congr rfl fun j _ ↦ truncCirculant_one_zero_mulVec_zeroPadVec (by omega) _ _

/-- Lemma 1: V-ESIP$(p, r, m = p, H')$ with $H_{i,j} = (x^{p-j})^i$
is identically equal to the generalized RDP code $\mathrm{RDP}(p + r - 1, r)$ for all
$p, r \ge 2$. -/
theorem vesipCode_grdp_eq_genRDPCode {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) :
    vesipCode p 1 r p (grdpHMatrix p r) = genRDPCode p r (by omega) (by omega) := by
  ext x
  rw [mem_genRDPCode_iff]
  constructor
  · intro hx
    refine ⟨fun u ↦ ?_, fun j u ↦ ?_⟩
    · rw [vesipCode_def, TauCeti.mem_arrayCheckedBy_iff] at hx
      have hrow := congrFun hx (⟨0, by omega⟩, u)
      rw [grdp_row_zero_mulVec hp hr x u, Pi.zero_apply] at hrow
      set S := ∑ j : Fin (p - 1), x ⟨j.1, by omega⟩ u
      calc
        x ⟨p - 1, by omega⟩ u = x ⟨p - 1, by omega⟩ u + (S + S) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
        _ = (S + x ⟨p - 1, by omega⟩ u) + S := by ring
        _ = S := by rw [hrow, zero_add]
    · have hu := congrFun (grdp_parity_col_eq hp hr hx j).2 u
      simp only [Finset.sum_apply] at hu
      rw [hu]
      exact Finset.sum_congr rfl fun ℓ _ ↦
        truncCirculant_one_zero_grdp_mulVec_zeroPadVec (by omega) (j.1 + 1) ℓ _ u
  · rintro ⟨hhor, hdiag⟩
    rw [vesipCode_def, TauCeti.mem_arrayCheckedBy_iff]
    ext ⟨i, u⟩
    rw [Pi.zero_apply]
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, grdp_row_zero_mulVec hp hr x u, hhor u]
      exact CharTwo.add_self_eq_zero _
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      let i' : Fin (r - 1) := ⟨i.1 - 1, by omega⟩
      rw [show i = ⟨i'.1 + 1, by omega⟩ from Fin.ext (Nat.sub_add_cancel hi_pos).symm,
        grdp_row_succ_mulVec hp hr x i' u]
      have hsum :
          (∑ j : Fin p,
            (truncCirculant p 1 1 (TauCeti.binaryCyclicGen p ^ ((p - j.1) * (i'.1 + 1))) *ᵥ
              x ⟨j.1, by omega⟩) u) =
          ∑ ℓ : Fin p,
            zeroPadRowBit (x ⟨ℓ.1, by omega⟩) ((p + u.1 - ((i'.1 + 1) * ℓ.1) % p) % p) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hvec := congrFun (truncCirculant_one_zero_mulVec_zeroPadVec (by omega)
          (TauCeti.binaryCyclicGen p ^ ((p - ℓ.1) * (i'.1 + 1))) (x ⟨ℓ.1, by omega⟩)) u
        rw [hvec]
        exact truncCirculant_one_zero_grdp_mulVec_zeroPadVec (by omega)
          (i'.1 + 1) ℓ (x ⟨ℓ.1, by omega⟩) u
      rw [hsum, hdiag i' u]
      exact CharTwo.add_self_eq_zero _

/-- Prime-parameter version of Lemma 1. -/
theorem vesipCode_grdp_eq_genRDPCode_of_prime {p r : ℕ} (hp : Nat.Prime p) (hr : 2 ≤ r) :
    vesipCode p 1 r p (grdpHMatrix p r) = genRDPCode p r hp.pos (by omega) :=
  vesipCode_grdp_eq_genRDPCode hp.two_le hr

private lemma isMDSRingCode_ringCheckedCode_submatrix_equiv {p τ r N : ℕ}
    (H : Matrix (Fin r) (Fin N) (BasePolyRing p τ)) (σ : Fin N ≃ Fin N) (k : ℕ) :
    IsMDSRingCode (ringCheckedCode (H.submatrix id σ)) k ↔
      IsMDSRingCode (ringCheckedCode H) k := by
  have hmem : ∀ c : Fin N → BasePolyRing p τ,
      c ∈ ringCheckedCode (H.submatrix id σ) ↔ (c ∘ σ.symm) ∈ ringCheckedCode H := fun c ↦ by
    rw [mem_ringCheckedCode_iff, mem_ringCheckedCode_iff]
    have heq : H.submatrix id σ *ᵥ c = H *ᵥ (c ∘ σ.symm) := by
      ext row
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact Fintype.sum_equiv σ _ _ fun j ↦ by simp
    rw [heq]
  let eC : ringCheckedCode (H.submatrix id σ) ≃ ringCheckedCode H :=
    { toFun := fun c ↦ ⟨c.1 ∘ σ.symm, (hmem c.1).mp c.2⟩
      invFun := fun d ↦ ⟨d.1 ∘ σ, (hmem (d.1 ∘ σ)).mpr (by
        have hcomp : (d.1 ∘ σ) ∘ σ.symm = d.1 := by ext j; simp
        rw [hcomp]
        exact d.2)⟩
      left_inv := fun c ↦ Subtype.ext (by ext j; simp)
      right_inv := fun d ↦ Subtype.ext (by ext j; simp) }
  rw [isMDSRingCode_def, isMDSRingCode_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h s hs
    let s' : Set (Fin N) := σ ⁻¹' s
    have hs' : s'.ncard = k := by
      rw [← hs, ← σ.image_preimage s, Set.ncard_image_of_injective _ σ.injective]
    let eS : s' ≃ s := σ.subtypeEquiv fun _ ↦ Iff.rfl
    let φ : (s' → BasePolyRing p τ) ≃ (s → BasePolyRing p τ) :=
      { toFun := fun g i ↦ g (eS.symm i), invFun := fun f j ↦ f (eS j),
        left_inv := fun g ↦ by ext j; simp, right_inv := fun f ↦ by ext i; simp }
    have hcomp :
        (fun d : ringCheckedCode H ↦ fun i : s ↦ d.1 i.1) =
          φ ∘ (fun c : ringCheckedCode (H.submatrix id σ) ↦ fun j : s' ↦ c.1 j.1) ∘ eC.symm := by
      ext d i; simp [φ, eS, eC]
    rw [hcomp]
    exact φ.bijective.comp ((h s' hs').comp eC.symm.bijective)
  · intro h s' hs'
    let s : Set (Fin N) := σ '' s'
    have hs : s.ncard = k := by rw [Set.ncard_image_of_injective _ σ.injective, hs']
    let eS : s' ≃ s := σ.subtypeEquiv fun _ ↦
      ⟨fun hj ↦ Set.mem_image_of_mem σ hj, fun ⟨_, hj', heq⟩ ↦ σ.injective heq ▸ hj'⟩
    let φ : (s → BasePolyRing p τ) ≃ (s' → BasePolyRing p τ) :=
      { toFun := fun f j ↦ f (eS j), invFun := fun g i ↦ g (eS.symm i),
        left_inv := fun f ↦ by ext i; simp, right_inv := fun g ↦ by ext j; simp }
    have hcomp :
        (fun c : ringCheckedCode (H.submatrix id σ) ↦ fun j : s' ↦ c.1 j.1) =
          φ ∘ (fun d : ringCheckedCode H ↦ fun i : s ↦ d.1 i.1) ∘ eC := by
      ext c j; simp [φ, eS, eC]
    rw [hcomp]
    exact φ.bijective.comp ((h s hs).comp eC.bijective)

/-- Column-reversal MDS equivalence between the generalized RDP ESIP code over $\mathbb{R}_{p,1}$
and the shortened IP code $\mathrm{SIP}(p + r - 1, r)$:
$j \mapsto (p - j) \bmod p$ maps columns of $H_{GRDP}$ to columns of $H_{BR}$. -/
theorem isMDSRingCode_esip_grdp_iff_shortenedIP {p r : ℕ} (hp : 0 < p) (hr : 0 < r) :
    IsMDSRingCode
        (esipCode p 1 r p
          (Matrix.of fun i j ↦ (TauCeti.binaryCyclicGen (p * 1) ^ (p - j.1)) ^ i.1))
        (p - 1) ↔
      TauCeti.IsMDSArrayCode (shortenedIPCode p r hp) (p - 1) := by
  let fσ : Fin (p + r - 1) → Fin (p + r - 1) := fun j ↦
    if hj : j.1 < p then ⟨(p - j.1) % p, by have := Nat.mod_lt (p - j.1) hp; omega⟩ else j
  have hfσ : Function.Involutive fσ := fun j ↦ by
    dsimp only [fσ]
    by_cases hj : j.1 < p
    · have hmod : (p - j.1) % p < p := Nat.mod_lt _ hp
      ext
      simp only [hj, ↓reduceDIte, hmod]
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · rw [Nat.mod_eq_of_lt (by omega : p - j.1 < p),
          show p - (p - j.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
    · simp [hj]
  let σ : Fin (p + r - 1) ≃ Fin (p + r - 1) := ⟨fσ, fσ, hfσ, hfσ⟩
  have hσ_apply : ∀ j, σ j = fσ j := fun _ ↦ rfl
  have hmat :
      (esipMatrix
          (Matrix.of fun (i : Fin r) (j : Fin p) ↦
            (TauCeti.binaryCyclicGen (p * 1) ^ (p - j.1)) ^ i.1)).map
          (modBaseRingHom p 1) =
        (shortenedIPParityMatrix p r).submatrix id σ := by
    rw [map_modBaseRingHom_esipMatrix, shortenedIPParityMatrix_def]
    ext i j
    by_cases hj : j.1 < p
    · have hσ : (σ j).1 < p := by
        rw [hσ_apply]
        dsimp only [fσ]
        simp only [hj, ↓reduceDIte]
        exact Nat.mod_lt _ hp
      simp only [appendTailIdentity_apply_left _ i hj, Matrix.submatrix_apply, id_eq,
        appendTailIdentity_apply_left _ i hσ, Matrix.map_apply, Matrix.of_apply, map_pow,
        modBaseRingHom_gen, brParityMatrix_apply]
      have hpow : basePolyGen p 1 ^ (p - j.1) = basePolyGen p 1 ^ (σ j).1 := by
        rw [hσ_apply]
        dsimp only [fσ]
        simp only [hj, ↓reduceDIte]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, Nat.sub_zero, Nat.mod_self, pow_zero]
          simpa [mul_one] using basePolyGen_pow_mul p 1
        · rw [Nat.mod_eq_of_lt (by omega : p - j.1 < p)]
      rw [hpow, ← pow_mul, mul_comm (σ j).1 i.1]
    · have hσ : σ j = j := by rw [hσ_apply]; dsimp only [fσ]; simp [hj]
      rw [Matrix.submatrix_apply, id_eq, hσ, appendTailIdentity_apply_right _ i hj,
        appendTailIdentity_apply_right _ i hj]
  rw [esipCode_def, hmat, isMDSRingCode_ringCheckedCode_submatrix_equiv,
    isMDSArrayCode_shortenedIPCode_iff hp]

/-- Transporting `grdpHMatrix p r` along `p = p * 1` gives an `(p + r - 1, p - 1)` MDS ESIP code
if and only if `shortenedIPCode p r hp` is MDS. -/
theorem isMDSRingCode_esip_grdpHMatrix_iff_shortenedIP {p r : ℕ} (hp : 0 < p) (hr : 0 < r) :
    IsMDSRingCode
        (esipCode p 1 r p
          ((grdpHMatrix p r).map
            (Ideal.quotEquivOfEq (by rw [mul_one])).toRingHom))
        (p - 1) ↔
      TauCeti.IsMDSArrayCode (shortenedIPCode p r hp) (p - 1) := by
  have heq :
      (grdpHMatrix p r).map
          (Ideal.quotEquivOfEq (by rw [mul_one] :
            Ideal.span ({X ^ p + 1} : Set (ZMod 2)[X]) =
              Ideal.span ({X ^ (p * 1) + 1} : Set (ZMod 2)[X]))).toRingHom =
        Matrix.of fun i j ↦ (TauCeti.binaryCyclicGen (p * 1) ^ (p - j.1)) ^ i.1 := by
    ext i j
    simp only [Matrix.map_apply, grdpHMatrix_apply, Matrix.of_apply, map_pow]
    rfl
  rw [heq]
  exact isMDSRingCode_esip_grdp_iff_shortenedIP hp hr

end Papers.arxiv_2310_08271
