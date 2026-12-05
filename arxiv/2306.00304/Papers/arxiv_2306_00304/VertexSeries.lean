module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinsuke Iwao, "On flagged $K$-theoretic
   symmetric polynomials", arXiv:2306.00304 (v1), https://arxiv.org/abs/2306.00304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00304.VertexComm

/-!
# Generating-Series Commutation and Section 3.1 Fermionic Lemma

This module proves the `Laurentβ R` (`R((z))[[β]]` / `R((t))[[β]]`) generating-series forms of
`\eqref{eq:comm_Groth}` and `\eqref{eq:comm_dual_Groth}` and the Section 3.1 lemma
`GDoubleBracket_eq_vevSeries` of `arXiv:2306.00304v1`, under standard Lean axioms.

## Main declarations

* `psiVevLaurent`, `psiStarInvVevLaurent`: `Laurentβ R` VEV generating series for arbitrary left
  and right operator series `Φ, Ψ : PowerSeries (Module.End R (FockSpace R))`.
* `psiVevLaurent_lhsGrothOp`, `psiStarInvVevLaurent_lhsDualGrothOp`: generating-series equations
  `\eqref{eq:comm_Groth}` and `\eqref{eq:comm_dual_Groth}` in `Laurentβ R`.
* `GDoubleBracket_eq_vevSeries`: Section 3.1 Lemma (`main.tex:392-403`).

## Source correspondence

* Section 3.1 (`main.tex:367-388`), generating-series equations `\eqref{eq:comm_Groth}` and
  `\eqref{eq:comm_dual_Groth}`: `psiVevLaurent_lhsGrothOp`,
  `psiStarInvVevLaurent_lhsDualGrothOp`.
* Section 3.1 Lemma (`main.tex:392-403`): `GDoubleBracket_eq_vevSeries`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00304

open FreeFermion

section SeriesCommutation

variable {R : Type*} [CommRing R]

private lemma hahn_coeff_mul_eq_finsum (u v : LaurentSeries R) (n : ℤ) :
    (u * v).coeff n = ∑ᶠ m : ℤ, u.coeff m * v.coeff (n - m) := by
  classical
  rw [HahnSeries.coeff_mul]
  let A := Finset.antidiagonal u.isPWO_support v.isPWO_support n
  have hsub : (Function.support fun m : ℤ ↦ u.coeff m * v.coeff (n - m)) ⊆
      ↑(A.image Prod.fst) := by
    intro m hm
    rw [Function.mem_support] at hm
    have hu : m ∈ u.support := (HahnSeries.mem_support u m).mpr fun h ↦ hm (by rw [h, zero_mul])
    have hv : n - m ∈ v.support :=
      (HahnSeries.mem_support v (n - m)).mpr fun h ↦ hm (by rw [h, mul_zero])
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(m, n - m), Finset.mem_antidiagonal.mpr ⟨hu, hv, add_sub_cancel m n⟩, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have h := (Finset.mem_antidiagonal.mp hij).2.2
    rw [show n - ij.1 = ij.2 by lia]
  · intro ij₁ hij₁ ij₂ hij₂ heq
    have h1 := (Finset.mem_antidiagonal.mp hij₁).2.2
    have h2 := (Finset.mem_antidiagonal.mp hij₂).2.2
    exact Prod.ext heq (by lia)

/-- For fixed `d : ℕ` and `Φ, Ψ, v`, the `z`-support of `n ↦ ⟨w| coeff_d(Φ ψ_n Ψ) |v⟩` is
bounded below. -/
theorem bddBelow_support_vev_psiEnd (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) (d : ℕ) :
    BddBelow (Function.support fun n : ℤ ↦
      vev w (PowerSeries.coeff (R := Module.End R (FockSpace R)) d
        (Φ * PowerSeries.C (psiEnd n) * Ψ) v)) := by
  obtain ⟨B, hB⟩ := exists_lt_psiEnd_eq_zero_finset (Finset.HasAntidiagonal.antidiagonal d)
    fun ab ↦ PowerSeries.coeff ab.2 Ψ v
  refine ⟨B, fun n hn ↦ ?_⟩
  rw [Function.mem_support] at hn
  by_contra hlt
  apply hn
  rw [not_le] at hlt
  rw [mul_assoc, PowerSeries.coeff_mul, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero]
  intro ab hab
  rw [PowerSeries.coeff_C_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    hB ab hab n hlt, map_zero, map_zero]

/-- For fixed `d : ℕ` and `Φ, Ψ, v`, the `t`-support of `n ↦ ⟨w| coeff_d(Φ ψ*_{-n} Ψ) |v⟩` is
bounded below. -/
theorem bddBelow_support_vev_psiStarEnd_neg (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) (d : ℕ) :
    BddBelow (Function.support fun n : ℤ ↦
      vev w (PowerSeries.coeff (R := Module.End R (FockSpace R)) d
        (Φ * PowerSeries.C (psiStarEnd (-n)) * Ψ) v)) := by
  obtain ⟨B, hB⟩ := exists_gt_psiStarEnd_eq_zero_finset (Finset.HasAntidiagonal.antidiagonal d)
    fun ab ↦ PowerSeries.coeff ab.2 Ψ v
  refine ⟨-B, fun n hn ↦ ?_⟩
  rw [Function.mem_support] at hn
  by_contra hlt
  apply hn
  rw [not_le] at hlt
  rw [mul_assoc, PowerSeries.coeff_mul, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero]
  intro ab hab
  rw [PowerSeries.coeff_C_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    hB ab hab (-n) (by lia), map_zero, map_zero]

/-- Generating series in `R((z))[[β]]` of vacuum expectation values
`\sum_{n \in \mathbb{Z}} \langle w | \Phi \psi_n \Psi | v \rangle z^n`. -/
def psiVevLaurent (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) : Laurentβ R :=
  PowerSeries.mk fun d ↦ HahnSeries.ofSuppBddBelow
    (fun n : ℤ ↦ vev w (PowerSeries.coeff (R := Module.End R (FockSpace R)) d
      (Φ * PowerSeries.C (psiEnd n) * Ψ) v))
    (bddBelow_support_vev_psiEnd w Φ Ψ v d)

theorem psiVevLaurent_def (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    psiVevLaurent w Φ Ψ v = PowerSeries.mk fun d ↦ HahnSeries.ofSuppBddBelow
      (fun n : ℤ ↦ vev w (PowerSeries.coeff (R := Module.End R (FockSpace R)) d
        (Φ * PowerSeries.C (psiEnd n) * Ψ) v))
      (bddBelow_support_vev_psiEnd w Φ Ψ v d) := by
  rw [psiVevLaurent]

@[simp]
theorem coeff_psiVevLaurent (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) (d : ℕ) (n : ℤ) :
    (PowerSeries.coeff d (psiVevLaurent w Φ Ψ v)).coeff n =
      vev w (PowerSeries.coeff (R := Module.End R (FockSpace R)) d
        (Φ * PowerSeries.C (psiEnd n) * Ψ) v) := by
  simp [psiVevLaurent]

@[simp]
theorem extractZCoeff_psiVevLaurent (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) (n : ℤ) :
    extractZCoeff n (psiVevLaurent w Φ Ψ v) =
      vevSeries w (Φ * PowerSeries.C (psiEnd n) * Ψ) v := by
  ext d
  simp

/-- Generating series in `R((t))[[β]]` (`t = w⁻¹`) of vacuum expectation values
`\sum_{n \in \mathbb{Z}} \langle w | \Phi \psi^*_{-n} \Psi | v \rangle t^n`. -/
def psiStarInvVevLaurent (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) : Laurentβ R :=
  PowerSeries.mk fun d ↦ HahnSeries.ofSuppBddBelow
    (fun n : ℤ ↦ vev w (PowerSeries.coeff (R := Module.End R (FockSpace R)) d
      (Φ * PowerSeries.C (psiStarEnd (-n)) * Ψ) v))
    (bddBelow_support_vev_psiStarEnd_neg w Φ Ψ v d)

theorem psiStarInvVevLaurent_def (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    psiStarInvVevLaurent w Φ Ψ v = PowerSeries.mk fun d ↦ HahnSeries.ofSuppBddBelow
      (fun n : ℤ ↦ vev w (PowerSeries.coeff (R := Module.End R (FockSpace R)) d
        (Φ * PowerSeries.C (psiStarEnd (-n)) * Ψ) v))
      (bddBelow_support_vev_psiStarEnd_neg w Φ Ψ v d) := by
  rw [psiStarInvVevLaurent]

@[simp]
theorem coeff_psiStarInvVevLaurent (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) (d : ℕ) (n : ℤ) :
    (PowerSeries.coeff d (psiStarInvVevLaurent w Φ Ψ v)).coeff n =
      vev w (PowerSeries.coeff (R := Module.End R (FockSpace R)) d
        (Φ * PowerSeries.C (psiStarEnd (-n)) * Ψ) v) := by
  simp [psiStarInvVevLaurent]

@[simp]
theorem extractZCoeff_psiStarInvVevLaurent (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) (n : ℤ) :
    extractZCoeff n (psiStarInvVevLaurent w Φ Ψ v) =
      vevSeries w (Φ * PowerSeries.C (psiStarEnd (-n)) * Ψ) v := by
  ext d
  simp

variable [Algebra ℚ R]

/-- Left annihilation of `expNegBetaUnit R ^ k` on `shiftedDualVacuum R r` inside
`psiVevLaurent`. -/
theorem psiVevLaurent_shiftedDualVacuum_expNegBetaUnit_zpow_mul (r k : ℤ)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    psiVevLaurent (shiftedDualVacuum R r)
        ((↑(expNegBetaUnit R ^ k) : PowerSeries (Module.End R (FockSpace R))) * Φ) Ψ v =
      psiVevLaurent (shiftedDualVacuum R r) Φ Ψ v := by
  refine laurentβ_ext_extractZCoeff fun n ↦ ?_
  simp only [extractZCoeff_psiVevLaurent, mul_assoc]
  exact vevSeries_shiftedDualVacuum_expNegBetaUnit_zpow_mul r k _ v

/-- Left annihilation of `expNegBetaUnit R ^ k` on `dualVacuum R` inside `psiVevLaurent`. -/
theorem psiVevLaurent_dualVacuum_expNegBetaUnit_zpow_mul (k : ℤ)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (v : FockSpace R) :
    psiVevLaurent (dualVacuum R)
        ((↑(expNegBetaUnit R ^ k) : PowerSeries (Module.End R (FockSpace R))) * Φ) Ψ v =
      psiVevLaurent (dualVacuum R) Φ Ψ v := by
  rw [← shiftedDualVacuum_zero, psiVevLaurent_shiftedDualVacuum_expNegBetaUnit_zpow_mul]

/-- Right annihilation of `expPosVertex x p q` on `shiftedVacuum r` inside `psiVevLaurent`. -/
theorem psiVevLaurent_mul_expPosVertex_shiftedVacuum (w : DualFockSpace R)
    (Φ Ψ : PowerSeries (Module.End R (FockSpace R))) (x : ℤ → R) (p q r : ℤ) :
    psiVevLaurent w Φ (Ψ * PowerSeries.C (expPosVertex x p q)) (shiftedVacuum r) =
      psiVevLaurent w Φ Ψ (shiftedVacuum r) := by
  refine laurentβ_ext_extractZCoeff fun n ↦ ?_
  simp only [extractZCoeff_psiVevLaurent, ← mul_assoc]
  exact vevSeries_mul_expPosVertex_shiftedVacuum w _ x p q r

/-- Generating-series form of `\eqref{eq:comm_Groth}` in `Laurentβ R` (`R((z))[[β]]`)
for arbitrary left/right `PowerSeries (Module.End R (FockSpace R))` factors `ΦL, ΦR`. -/
theorem psiVevLaurent_lhsGrothOp (w : DualFockSpace R)
    (ΦL ΦR : PowerSeries (Module.End R (FockSpace R)))
    (x : ℤ → R) (p q : ℤ) (v : FockSpace R) :
    psiVevLaurent w (ΦL * PowerSeries.C (expPosVertex x p q))
        ((↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) * ΦR) v =
      genSeriesDoubleBracket x p q *
        psiVevLaurent w
          (ΦL * (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))))
          (PowerSeries.C (expPosVertex x p q) * ΦR) v := by
  ext d n
  rw [coeff_psiVevLaurent]
  conv_rhs => rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  have heq : ΦL * PowerSeries.C (expPosVertex x p q) * PowerSeries.C (psiEnd n) *
        ((↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) * ΦR) =
      ΦL * lhsGrothOp x p q n * ΦR := by
    rw [lhsGrothOp_def]
    simp only [mul_assoc]
  rw [heq, coeff_sandwich_lhsGrothOp_apply, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [hahn_coeff_mul_eq_finsum]
  have hfin : (Function.support fun m : ℤ ↦
      PowerSeries.coeff ab.1 (GDoubleBracket x p q m) •
        PowerSeries.coeff ab.2 (ΦL * rhsGrothOp x p q (n - m) * ΦR) v).Finite := by
    obtain ⟨B, hB⟩ := exists_lt_psiEnd_eq_zero_finset (Finset.range (ab.2 + 1))
      fun c ↦ expPosVertex x p q (PowerSeries.coeff c ΦR v)
    refine Set.Finite.subset (Finset.finite_toSet (Finset.Icc (-(ab.1 : ℤ)) (n - B))) ?_
    intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply hm
      rw [coeff_GDoubleBracket_eq_zero_of_lt x p q ab.1 (by lia), zero_smul]
    · by_contra hgt
      apply hm
      rw [PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
      intro u hu
      have hu' := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
      rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero]
      intro w' hw'
      have hw'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hw'
      rw [mul_apply_eq_comp, rhsGrothOp_def, PowerSeries.coeff_mul_C,
        mul_apply_eq_comp, PowerSeries.coeff_mul_C, mul_apply_eq_comp,
        hB u.2 (Finset.mem_range.mpr (by omega)) (n - m) (by lia), map_zero, map_zero]
  refine (AddMonoidHom.map_finsum (vev w).toAddMonoidHom hfin).trans (finsum_congr fun m ↦ ?_)
  dsimp only [LinearMap.toAddMonoidHom_coe]
  rw [map_smul, smul_eq_mul, GDoubleBracket_eq_coeff, coeff_psiVevLaurent, rhsGrothOp_def]
  simp only [mul_assoc]

/-- Generating-series form of `\eqref{eq:comm_dual_Groth}` in `Laurentβ R` (`R((t))[[β]]`,
`t = w⁻¹`) for arbitrary left/right `PowerSeries (Module.End R (FockSpace R))` factors `ΦL, ΦR`. -/
theorem psiStarInvVevLaurent_lhsDualGrothOp (w : DualFockSpace R)
    (ΦL ΦR : PowerSeries (Module.End R (FockSpace R)))
    (x : ℤ → R) (p q : ℤ) (v : FockSpace R) :
    psiStarInvVevLaurent w (ΦL * (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))))
        (PowerSeries.C (expPosVertex x (q - 1) (p + 1)) * ΦR) v =
      invGenSeriesDoubleBracket x p q *
        psiStarInvVevLaurent w (ΦL * PowerSeries.C (expPosVertex x (q - 1) (p + 1)))
          ((expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) * ΦR) v := by
  ext d n
  rw [coeff_psiStarInvVevLaurent]
  conv_rhs => rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]
  have heq : ΦL * (expNegBetaUnit R : PowerSeries (Module.End R (FockSpace R))) *
        PowerSeries.C (psiStarEnd (-n)) *
        (PowerSeries.C (expPosVertex x (q - 1) (p + 1)) * ΦR) =
      ΦL * lhsDualGrothOp x p q (-n) * ΦR := by
    rw [lhsDualGrothOp_def]
    simp only [mul_assoc]
  rw [heq, coeff_sandwich_lhsDualGrothOp_apply, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [hahn_coeff_mul_eq_finsum]
  have hfin : (Function.support fun a : ℤ ↦
      (PowerSeries.coeff ab.1 (invGenSeriesDoubleBracket x p q)).coeff a •
        PowerSeries.coeff ab.2 (ΦL * rhsDualGrothOp x p q (-n + a) * ΦR) v).Finite := by
    let N : PowerSeries (Module.End R (FockSpace R)) := expNegBetaUnit R
    obtain ⟨B, hB⟩ := exists_gt_psiStarEnd_eq_zero_finset
      (Finset.product (Finset.range (ab.2 + 1)) (Finset.range (ab.2 + 1)))
      fun bc ↦ PowerSeries.coeff bc.1 N (PowerSeries.coeff bc.2 ΦR v)
    refine Set.Finite.subset (Finset.finite_toSet (Finset.Icc (-1 : ℤ) (B + n))) ?_
    intro a ha
    rw [Function.mem_support] at ha
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply ha
      rw [coeff_invGenSeriesDoubleBracket_eq_zero_of_lt x p q ab.1 (by lia), zero_smul]
    · by_contra hgt
      apply ha
      rw [PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
      intro u hu
      have hu' := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
      rw [mul_apply_eq_comp, PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_eq_zero]
      intro w' hw'
      have hw'' := Finset.HasAntidiagonal.mem_antidiagonal.mp hw'
      rw [mul_apply_eq_comp, rhsDualGrothOp_def, mul_assoc, PowerSeries.coeff_C_mul,
        mul_apply_eq_comp, PowerSeries.coeff_C_mul, mul_apply_eq_comp,
        hB (w'.2, u.2) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩) (-n + a) (by lia), map_zero, map_zero]
  refine (AddMonoidHom.map_finsum (vev w).toAddMonoidHom hfin).trans (finsum_congr fun a ↦ ?_)
  dsimp only [LinearMap.toAddMonoidHom_coe]
  rw [map_smul, smul_eq_mul, coeff_psiStarInvVevLaurent, rhsDualGrothOp_def,
    show -(n - a) = -n + a by lia]
  simp only [mul_assoc]

end SeriesCommutation

/-! ### Section 3.1 Lemma (`GDoubleBracket_eq_vevSeries`) -/

section Section31Lemma

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- Evaluation of `⟨0| ψ_k |-1⟩ = δ_{k, -1}`. -/
theorem vev_dualVacuum_psiEnd_shiftedVacuum_neg_one (k : ℤ) :
    vev (dualVacuum R) (psiEnd (R := R) k (shiftedVacuum (-1))) = if k = -1 then 1 else 0 := by
  have hsv : shiftedVacuum (R := R) (-1) = fockBasis ({-1} : Finset ℤ) := by
    rw [shiftedVacuum_eq_fockBasis_neg (by decide),
      show Finset.Ico (-1 : ℤ) 0 = {-1} from by decide]
  rw [hsv, dualVacuum_eq_dualBasis]
  by_cases hk : k = -1
  · subst hk
    rw [ite_eq_left rfl, psiEnd_of_neg (by decide), annihilOp_fockBasis,
      ite_eq_left (Finset.mem_singleton.mpr rfl)]
    have hfilt : {x ∈ ({-1} : Finset ℤ) | x < -1} = ∅ := by decide
    have hkos : (Finset.koszulSign ({-1} : Finset ℤ) (-1) : R) = 1 := by
      rw [Finset.koszulSign_apply, hfilt, Finset.card_empty, pow_zero]
    have her : ({-1} : Finset ℤ).erase (-1) = ∅ := by decide
    rw [hkos, one_smul, her, vev_dualBasis_fockBasis, ite_eq_left rfl]
  · rw [ite_eq_right hk]
    by_cases hnonneg : 0 ≤ k
    · rw [psiEnd_of_nonneg hnonneg, createOp_fockBasis]
      have hmem : k ∉ ({-1} : Finset ℤ) := by
        rw [Finset.mem_singleton]
        omega
      rw [ite_eq_right hmem, map_smul, vev_dualBasis_fockBasis]
      have hne : (∅ : Finset ℤ) ≠ insert k {-1} := (Finset.insert_ne_empty k {-1}).symm
      rw [ite_eq_right hne, smul_zero]
    · rw [psiEnd_of_neg (lt_of_not_ge hnonneg), annihilOp_fockBasis]
      have hnot : k ∉ ({-1} : Finset ℤ) := by
        rw [Finset.mem_singleton]
        exact hk
      rw [ite_eq_right hnot, map_zero]

/-- Section 3.1 Lemma (`main.tex:392-403`):
`G_n^{[[p/q]]}(x) = ⟨0| e^{H(x^{[p/q]})} ψ_{n-1} e^{-H^*(-\beta)} |-1⟩`. -/
theorem GDoubleBracket_eq_vevSeries (x : ℤ → R) (p q n : ℤ) :
    GDoubleBracket x p q n =
      vevSeries (dualVacuum R)
        (PowerSeries.C (expPosVertex x p q) * PowerSeries.C (psiEnd (n - 1)) *
          (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))))
        (shiftedVacuum (-1)) := by
  have h1 : vevSeries (dualVacuum R)
        (PowerSeries.C (expPosVertex x p q) * PowerSeries.C (psiEnd (n - 1)) *
          (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))))
        (shiftedVacuum (-1)) =
      extractZCoeff (n - 1)
        (psiVevLaurent (dualVacuum R) (1 * PowerSeries.C (expPosVertex x p q))
          ((↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) * 1)
          (shiftedVacuum (-1))) := by
    rw [extractZCoeff_psiVevLaurent, one_mul, mul_one]
  have hcomm := psiVevLaurent_lhsGrothOp (dualVacuum R)
    (1 : PowerSeries (Module.End R (FockSpace R)))
    (1 : PowerSeries (Module.End R (FockSpace R))) x p q (shiftedVacuum (-1))
  have htail : psiVevLaurent (dualVacuum R)
        (1 * (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))))
        (PowerSeries.C (expPosVertex x p q) * 1) (shiftedVacuum (-1)) =
      zPow (-1) := by
    refine laurentβ_ext_extractZCoeff fun k ↦ ?_
    rw [extractZCoeff_psiVevLaurent, one_mul, mul_one,
      vevSeries_mul_expPosVertex_shiftedVacuum]
    have hinv : (↑(expNegBetaUnit R)⁻¹ : PowerSeries (Module.End R (FockSpace R))) =
        ↑(expNegBetaUnit R ^ (-1 : ℤ)) := by
      rw [zpow_neg_one]
    rw [hinv, vevSeries_dualVacuum_expNegBetaUnit_zpow_mul, vevSeries_C,
      vev_dualVacuum_psiEnd_shiftedVacuum_neg_one, extractZCoeff_zPow]
    split_ifs <;> simp
  rw [h1, hcomm, htail, extractZCoeff_mul_zPow, sub_neg_eq_add, sub_add_cancel,
    GDoubleBracket_def]

end Section31Lemma

end Papers.arxiv_2306_00304
