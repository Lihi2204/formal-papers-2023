module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.ChanLambert
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic

/-!
# Ramanujan `φ, ψ` Carriers and Berndt's Identity

Defines the Laurent-series carriers `phiSeries` and `psiSeries` (Eq. (2.5)) matching
`PowerSeries.ramanujanPhi` and `PowerSeries.ramanujanPsi`, and proves Berndt's odd-denominator
Lambert series identity (Eq. (2.11)) from `chan_genchan` over `ℂ⸨X⸩`.

## Main declarations

* `Papers.arxiv_2307_09853.phiSeries`, `Papers.arxiv_2307_09853.psiSeries`:
  Laurent-series carriers for $\varphi(q)$ and $\psi(q)$ (Eq. (2.5)).
* `Papers.arxiv_2307_09853.berndtOddLambert_eq_phi_sq_sub_one`:
  Berndt's identity (Eq. (2.11)).

## Source correspondence

`main.tex`: Eqs. (2.5) and (2.11).
-/

@[expose] public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Ramanujan `φ, ψ` Laurent Carriers and Berndt's Identity (`\eqref{v-12}`) -/

section BerndtIdentity

/-- Laurent carrier for Ramanujan's $\varphi(q) = J_2^5 / (J_1^2 J_4^2)$ (`\eqref{v-5}`). -/
noncomputable def phiSeries {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  jSeries 2 q ^ 5 / (jSeries 1 q ^ 2 * jSeries 4 q ^ 2)

/-- Laurent carrier for Ramanujan's $\psi(q) = J_2^2 / J_1$ (`\eqref{v-5}`). -/
noncomputable def psiSeries {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  jSeries 2 q ^ 2 / jSeries 1 q

theorem phiSeries_def {K : Type*} [Field K] (q : K⸨X⸩) :
    phiSeries q = jSeries 2 q ^ 5 / (jSeries 1 q ^ 2 * jSeries 4 q ^ 2) := rfl

theorem psiSeries_def {K : Type*} [Field K] (q : K⸨X⸩) :
    psiSeries q = jSeries 2 q ^ 2 / jSeries 1 q := rfl

private lemma jSeries_one_X {K : Type*} [CommRing K] :
    jSeries 1 (HahnSeries.single 1 (1 : K)) = ((PowerSeries.pentagonalSeries K : K⟦X⟧) : K⸨X⸩) := by
  rw [jSeries_X one_pos, PowerSeries.expand_one, AlgHom.id_apply]

theorem phiSeries_X {K : Type*} [Field K] :
    phiSeries (HahnSeries.single 1 (1 : K)) = ((PowerSeries.ramanujanPhi K : K⟦X⟧) : K⸨X⸩) := by
  have h := congrArg (fun p : K⟦X⟧ ↦ (p : K⸨X⸩))
    (PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := K))
  rw [PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_pow,
    PowerSeries.coe_pow, ← jSeries_one_X, ← jSeries_X (by omega : 0 < 4),
    ← jSeries_X (by omega : 0 < 2)] at h
  have h1 : jSeries 1 (HahnSeries.single 1 (1 : K)) ≠ 0 := jSeries_ne_zero one_pos (by simp)
  have h4 : jSeries 4 (HahnSeries.single 1 (1 : K)) ≠ 0 :=
    jSeries_ne_zero (by omega) (by simp)
  rw [mul_assoc] at h
  rw [phiSeries_def, div_eq_iff (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h4))]
  exact h.symm

theorem psiSeries_X {K : Type*} [Field K] :
    psiSeries (HahnSeries.single 1 (1 : K)) = ((PowerSeries.ramanujanPsi K : K⟦X⟧) : K⸨X⸩) := by
  have h := congrArg (fun p : K⟦X⟧ ↦ (p : K⸨X⸩))
    (PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := K))
  rw [PowerSeries.coe_mul, PowerSeries.coe_pow, ← jSeries_one_X,
    ← jSeries_X (by omega : 0 < 2)] at h
  have h1 : jSeries 1 (HahnSeries.single 1 (1 : K)) ≠ 0 := jSeries_ne_zero one_pos (by simp)
  rw [psiSeries_def, div_eq_iff h1, mul_comm]
  exact h.symm

theorem finite_berndtOddLambert {K : Type*} [Field K] (q : K⸨X⸩)
    (hq : 0 < q.orderTop) (D : ℤ) :
    {n : ℕ | ¬ (D : WithTop ℤ) ≤ (q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))).orderTop}.Finite := by
  by_cases hq0 : q = 0
  · refine (Finset.range 0).finite_toSet.subset fun n hn ↦ ?_
    simp [hq0] at hn
  set B : ℕ := D.toNat + 1
  refine (Finset.range B).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
  by_contra hge
  have hge' : B ≤ n := Nat.le_of_not_lt hge
  have hq2 : 0 < (-(q ^ (2 * (n + 1)))).orderTop := by
    rw [orderTop_neg]
    exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑(2 * (n + 1)))).trans_le
      (orderTop_pow_ge_nat hq0 hq _)
  have h0 : (1 + q ^ (2 * (n + 1))).orderTop = 0 := by
    rw [show 1 + q ^ (2 * (n + 1)) = 1 - -(q ^ (2 * (n + 1))) by ring]
    exact orderTop_one_sub_eq_zero hq2
  have hne : 1 + q ^ (2 * (n + 1)) ≠ 0 := fun h ↦ by
    rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
  have hinv : ((1 + q ^ (2 * (n + 1)))⁻¹).orderTop = 0 := by
    have hm : (1 + q ^ (2 * (n + 1))).orderTop + ((1 + q ^ (2 * (n + 1)))⁻¹).orderTop =
        (1 : K⸨X⸩).orderTop := by
      rw [← orderTop_mul, mul_inv_cancel₀ hne]
    rw [h0, zero_add, orderTop_one] at hm; exact hm
  have hle : (D : WithTop ℤ) ≤ (q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))).orderTop := by
    rw [div_eq_mul_inv]
    calc (D : WithTop ℤ) = (D : WithTop ℤ) + 0 := (add_zero _).symm
      _ ≤ ((n + 1 : ℕ) : WithTop ℤ) + 0 := add_le_add (WithTop.coe_le_coe.mpr (by omega)) le_rfl
      _ ≤ (q ^ (n + 1)).orderTop + ((1 + q ^ (2 * (n + 1)))⁻¹).orderTop := by
          rw [hinv]; exact add_le_add (orderTop_pow_ge_nat hq0 hq (n + 1)) le_rfl
      _ ≤ (q ^ (n + 1) * (1 + q ^ (2 * (n + 1)))⁻¹).orderTop := orderTop_add_le_mul
  exact hn hle

/-- Hahn-summable family $\sum_{n=0}^\infty \frac{q^{n+1}}{1 + q^{2(n+1)}}$ (`\eqref{v-12}`). -/
noncomputable def berndtOddLambertFamily {K : Type*} [Field K] (q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℕ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite (fun n ↦ q ^ (n + 1) / (1 + q ^ (2 * (n + 1))))
      (finite_berndtOddLambert q hq)
  else 0

@[simp, grind =]
theorem berndtOddLambertFamily_apply {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (n : ℕ) :
    berndtOddLambertFamily q n = q ^ (n + 1) / (1 + q ^ (2 * (n + 1))) := by
  classical
  change (if h : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite (fun n ↦ q ^ (n + 1) / (1 + q ^ (2 * (n + 1))))
      (finite_berndtOddLambert q h) else 0) n = _
  rw [dite_eq_left hq, summableFamilyOfOrderTopFinite_apply]

private lemma qBracket_neg_one_eq_jSeries {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    qBracket (-1 : K⸨X⸩) q = 2 * jSeries 2 q ^ 2 / jSeries 1 q ^ 2 := by
  have h1 : qPochInf (-1 : K⸨X⸩) q = 2 * qPochInf (-q) q := by
    rw [qPochInf_succ_left _ hq, neg_mul, one_mul]; ring
  have h2 : qPochInf (q / -1) q = qPochInf (-q) q := by
    rw [show q / (-1 : K⸨X⸩) = -q by ring]
  have heul : qPochInf (-q) q * jSeries 1 q = jSeries 2 q := by
    rw [jSeries_def, jSeries_def, pow_one, mul_comm, qPochInf_mul_qPochInf_neg q hq]
  have hj1 : jSeries 1 q ≠ 0 := jSeries_ne_zero one_pos hq
  have hmul : qBracket (-1 : K⸨X⸩) q * jSeries 1 q ^ 2 = 2 * jSeries 2 q ^ 2 := by
    rw [qBracket_def, h1, h2]
    calc 2 * qPochInf (-q) q * qPochInf (-q) q * jSeries 1 q ^ 2
        = 2 * (qPochInf (-q) q * jSeries 1 q) ^ 2 := by ring
      _ = 2 * jSeries 2 q ^ 2 := by rw [heul]
  exact eq_div_of_mul_eq (pow_ne_zero 2 hj1) hmul

private lemma qBracket_I_mul_neg_I {q : ℂ⸨X⸩} (hq : 0 < q.orderTop) :
    qBracket (HahnSeries.C Complex.I) q * qBracket (-HahnSeries.C Complex.I) q =
      qBracket (-1 : ℂ⸨X⸩) (q ^ 2) := by
  have hI2 : (HahnSeries.C Complex.I : ℂ⸨X⸩) ^ 2 = -1 := by
    rw [sq, ← map_mul HahnSeries.C, Complex.I_mul_I, map_neg, map_one]
  simpa only [hI2] using qBracket_mul_neg (a := HahnSeries.C Complex.I)
    (fun h0 ↦ Complex.I_ne_zero (by simpa using congrArg (fun x : ℂ⸨X⸩ ↦ x.coeff 0) h0)) hq

private lemma berndtOddLambertFamily_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    HahnSeries.mapRingHom φ (berndtOddLambertFamily q).hsum =
      (berndtOddLambertFamily (HahnSeries.mapRingHom φ q)).hsum := by
  have hinj := φ.injective
  set f := HahnSeries.mapRingHom φ (Γ := ℤ)
  have hqφ : 0 < (f q).orderTop := by
    dsimp [f]; rw [HahnSeries.mapRingHom_apply]; rwa [orderTop_map_of_injective q hinj]
  ext d
  rw [HahnSeries.coeff_mapRingHom, HahnSeries.SummableFamily.coeff_hsum,
    HahnSeries.SummableFamily.coeff_hsum]
  let S := {n : ℕ | ((berndtOddLambertFamily q) n).coeff d ≠ 0}
  have hfin : S.Finite := by
    refine (finite_berndtOddLambert q hq (d + 1)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, S] at hn ⊢
    rw [berndtOddLambertFamily_apply hq] at hn
    intro hord; apply hn
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le hord)
  have hS_supp : Function.support (fun n ↦ ((berndtOddLambertFamily q) n).coeff d) ⊆
      hfin.toFinset := fun n hn ↦ hfin.mem_toFinset.mpr hn
  have heq_term : ∀ n : ℕ, berndtOddLambertFamily (f q) n = f (berndtOddLambertFamily q n) :=
    fun n ↦ by
      rw [berndtOddLambertFamily_apply hqφ, berndtOddLambertFamily_apply hq]
      simp only [map_div₀, map_add, map_one, map_pow]
  have hSφ_supp : Function.support (fun n ↦ ((berndtOddLambertFamily (f q)) n).coeff d) ⊆
      hfin.toFinset := fun n hn ↦ hfin.mem_toFinset.mpr (by
    simp only [Function.mem_support, ne_eq] at hn
    simp only [Set.mem_ofPred_eq, S]
    intro h0; apply hn
    rw [heq_term n, HahnSeries.coeff_mapRingHom, h0, map_zero])
  rw [finsum_eq_sum_of_support_subset _ hS_supp,
    finsum_eq_sum_of_support_subset _ hSφ_supp, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [heq_term n, HahnSeries.coeff_mapRingHom]

/-- **Berndt's identity** (`main.tex` `\eqref{v-12}`, Berndt 2006 (3.2.9)):
$\sum_{n=0}^\infty \frac{q^{n+1}}{1 + q^{2(n+1)}} = \frac{1}{4}\bigl(\varphi(q)^2 - 1\bigr)$
for any `q : ℚ⸨X⸩` with `q ≠ 0` and `0 < q.orderTop`. -/
theorem berndtOddLambert_eq_phi_sq_sub_one {q : ℚ⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (berndtOddLambertFamily q).hsum = (phiSeries q ^ 2 - 1) / 4 := by
  let ι : ℚ →+* ℂ := Rat.castHom ℂ
  let emb : ℚ⸨X⸩ →+* ℂ⸨X⸩ := HahnSeries.mapRingHom ι
  let qc : ℂ⸨X⸩ := emb q
  have h2_c : (2 : ℂ⸨X⸩) ≠ 0 := by
    intro h0
    have h0' : (HahnSeries.C (2 : ℂ) : ℂ⸨X⸩) = 0 := by simpa only [map_ofNat] using h0
    have hc := congrArg (fun x : ℂ⸨X⸩ ↦ x.coeff 0) h0'
    simp at hc
  have h4_c : (4 : ℂ⸨X⸩) ≠ 0 := by
    rw [show (4 : ℂ⸨X⸩) = 2 * 2 by ring]; exact mul_ne_zero h2_c h2_c
  have hqc0 : qc ≠ 0 := fun h ↦ hq0 (HahnSeries.mapRingHom_injective ι.injective
    (h.trans (map_zero emb).symm))
  have hqc : 0 < qc.orderTop := by
    dsimp [qc, emb]; rw [HahnSeries.mapRingHom_apply]; rwa [orderTop_map_of_injective _ ι.injective]
  have hqc2 : 0 < (qc ^ 2).orderTop := by
    have := orderTop_pow_ge_nat hqc0 hqc 2
    exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le this
  let ci : ℂ⸨X⸩ := HahnSeries.C Complex.I
  have hci0 : ci ≠ 0 := fun h0 ↦ Complex.I_ne_zero (by
    simpa [ci] using congrArg (fun x : ℂ⸨X⸩ ↦ x.coeff 0) h0)
  have hci_ord : ci.orderTop = 0 := by
    change (HahnSeries.single 0 Complex.I : ℂ⸨X⸩).orderTop = 0
    rw [HahnSeries.orderTop_single Complex.I_ne_zero]; rfl
  have hpow_ne : ∀ (w : ℂ⸨X⸩), w.orderTop = 0 → w ≠ 1 → ∀ n : ℤ, w ≠ qc ^ n := by
    intro w hw h1 n hwn
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hlt : (qc ^ n).orderTop < 0 := by
        have hp : 0 < (qc ^ (-n).toNat).orderTop :=
          (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑(-n).toNat)).trans_le
            (orderTop_pow_ge_nat hqc0 hqc (-n).toNat)
        have hz : qc ^ (-n) = qc ^ (-n).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        have hmul : (qc ^ n).orderTop + (qc ^ (-n)).orderTop = (1 : ℂ⸨X⸩).orderTop := by
          rw [← orderTop_mul, ← zpow_add₀ hqc0, add_neg_cancel, zpow_zero]
        rw [hz, orderTop_one] at hmul
        cases hord : (qc ^ n).orderTop with
        | top => simp [hord] at hmul
        | coe a =>
          cases hord2 : (qc ^ (-n).toNat).orderTop with
          | top => rw [hord2] at hmul; simp at hmul
          | coe b =>
            rw [hord, hord2, ← WithTop.coe_add] at hmul
            rw [hord2, WithTop.coe_pos] at hp
            have : a + b = 0 := WithTop.coe_injective hmul
            rw [WithTop.coe_lt_zero]; omega
      rw [← hwn, hw] at hlt; exact lt_irrefl _ hlt
    · exact h1 (by simpa using hwn)
    · have hgt : 0 < (qc ^ n).orderTop := by
        rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]
        exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑n.toNat)).trans_le
          (orderTop_pow_ge_nat hqc0 hqc n.toNat)
      rw [← hwn, hw] at hgt; exact lt_irrefl _ hgt
  have hci1 : ci ≠ 1 := fun h1 ↦ by
    have := congrArg (fun x : ℂ⸨X⸩ ↦ (x.coeff 0).re) h1
    simp only [ci, HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_one,
      ↓reduceIte, Complex.I_re, Complex.one_re] at this
    norm_num at this
  have hcni1 : -ci ≠ 1 := fun h1 ↦ by
    have := congrArg (fun x : ℂ⸨X⸩ ↦ (x.coeff 0).re) h1
    simp only [HahnSeries.coeff_neg, ci, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      HahnSeries.coeff_one, ↓reduceIte, Complex.neg_re, Complex.I_re, neg_zero,
      Complex.one_re] at this
    norm_num at this
  have hci2 : ci ^ 2 = -1 := by
    rw [sq, ← map_mul HahnSeries.C, Complex.I_mul_I, map_neg, map_one]
  have hci_inv : ci⁻¹ = -ci := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← sq, hci2, neg_neg]
  have hci_inv_mul : (-ci) * ci = 1 := by rw [neg_mul, ← sq, hci2, neg_neg]
  have hci3 : ci * ci * ci = -ci := by rw [← sq, hci2]; ring
  have hchan := chan_genchan two_ne_zero hqc hqc0 hci0 hci0 hci0
    (hpow_ne ci hci_ord hci1) (hpow_ne ci hci_ord hci1) (hpow_ne ci hci_ord hci1)
    (by rw [hci3]; exact hpow_ne (-ci) (by rwa [orderTop_neg]) hcni1)
  rw [show ci * ci = -1 from by rw [← sq, hci2], neg_one_mul] at hchan
  have hqb_neg_i : qBracket (-ci) qc = ci * qBracket ci qc := by
    rw [← hci_inv, qBracket_inv hci0 hqc, hci_inv, neg_neg]
  have hqb_prod := qBracket_I_mul_neg_I hqc
  change qBracket ci qc * qBracket (-ci) qc = qBracket (-1 : ℂ⸨X⸩) (qc ^ 2) at hqb_prod
  have hj1 : jSeries 1 qc ≠ 0 := jSeries_ne_zero one_pos hqc
  have hj2 : jSeries 2 qc ≠ 0 := jSeries_ne_zero (by omega) hqc
  have hj4 : jSeries 4 qc ≠ 0 := jSeries_ne_zero (by omega) hqc
  have hqb_m1 : qBracket (-1 : ℂ⸨X⸩) qc = 2 * jSeries 2 qc ^ 2 / jSeries 1 qc ^ 2 :=
    qBracket_neg_one_eq_jSeries hqc
  have hqb_m1_2 : qBracket (-1 : ℂ⸨X⸩) (qc ^ 2) = 2 * jSeries 4 qc ^ 2 / jSeries 2 qc ^ 2 := by
    have h := qBracket_neg_one_eq_jSeries hqc2
    have hj2_1 : jSeries 1 (qc ^ 2) = jSeries 2 qc := by
      simp only [jSeries_def, pow_one]
    have hj2_2 : jSeries 2 (qc ^ 2) = jSeries 4 qc := by
      simp only [jSeries_def, show (qc ^ 2) ^ 2 = qc ^ 4 by ring]
    rwa [hj2_1, hj2_2] at h
  have hLHS_eq : qBracket (-1 : ℂ⸨X⸩) qc * qBracket (-1 : ℂ⸨X⸩) qc * qBracket (-1 : ℂ⸨X⸩) qc *
      jSeries 1 qc ^ 2 / (qBracket ci qc * qBracket ci qc * qBracket ci qc * qBracket (-ci) qc) =
      2 * ci * phiSeries qc ^ 2 := by
    have hqb_sq : qBracket ci qc * qBracket ci qc = (-ci) * qBracket (-1 : ℂ⸨X⸩) (qc ^ 2) := by
      rw [← hqb_prod, hqb_neg_i]
      calc qBracket ci qc * qBracket ci qc
          = ((-ci) * ci) * (qBracket ci qc * qBracket ci qc) := by rw [hci_inv_mul, one_mul]
        _ = (-ci) * (qBracket ci qc * (ci * qBracket ci qc)) := by ring
    have hden : qBracket ci qc * qBracket ci qc * qBracket ci qc * qBracket (-ci) qc =
        (-ci) * qBracket (-1 : ℂ⸨X⸩) (qc ^ 2) ^ 2 := by
      calc qBracket ci qc * qBracket ci qc * qBracket ci qc * qBracket (-ci) qc
          = (qBracket ci qc * qBracket ci qc) * (qBracket ci qc * qBracket (-ci) qc) := by ring
        _ = ((-ci) * qBracket (-1 : ℂ⸨X⸩) (qc ^ 2)) * qBracket (-1 : ℂ⸨X⸩) (qc ^ 2) := by
            rw [hqb_sq, hqb_prod]
        _ = (-ci) * qBracket (-1 : ℂ⸨X⸩) (qc ^ 2) ^ 2 := by ring
    have hcj : (-ci) * (2 * jSeries 4 qc ^ 2 / jSeries 2 qc ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hci0) (pow_ne_zero 2 (div_ne_zero
        (mul_ne_zero h2_c (pow_ne_zero 2 hj4)) (pow_ne_zero 2 hj2)))
    rw [hden, hqb_m1, hqb_m1_2, phiSeries_def, div_eq_iff hcj]
    have hpow : 2 * ci * (jSeries 2 qc ^ 5 / (jSeries 1 qc ^ 2 * jSeries 4 qc ^ 2)) ^ 2 *
        ((-ci) * (2 * jSeries 4 qc ^ 2 / jSeries 2 qc ^ 2) ^ 2) =
        (ci * (-ci)) * (2 * jSeries 2 qc ^ 2 / jSeries 1 qc ^ 2 *
          (2 * jSeries 2 qc ^ 2 / jSeries 1 qc ^ 2) *
          (2 * jSeries 2 qc ^ 2 / jSeries 1 qc ^ 2) * jSeries 1 qc ^ 2) := by
      field_simp [hj1, hj2, hj4]
    rw [hpow, mul_comm ci (-ci), hci_inv_mul, one_mul]
  have hxl_neg : Xlam (-ci) qc = -1 - Xlam ci qc := by
    rw [← hci_inv, Xlam_inv hqc hci0 hci1]
  have hxl_ci : Xlam ci qc = (ci - 1) / 2 + 2 * ci * emb (berndtOddLambertFamily q).hsum := by
    rw [Xlam_eq_sub_geom hqc hci0]
    have hsplit := hsum_eq_sum_range_add_shiftNat (geomLambertFamily ci qc) 1
    simp only [Finset.sum_range_one, geomLambertFamily_apply _ hqc, pow_zero, mul_one] at hsplit
    have h0_term : ci / (1 - ci) = (ci - 1) / 2 := by
      have h1ci : 1 - ci ≠ 0 := sub_ne_zero.mpr hci1.symm
      rw [div_eq_div_iff h1ci h2_c]
      calc ci * 2 = ci - ci ^ 2 - 1 + ci := by rw [hci2]; ring
        _ = (ci - 1) * (1 - ci) := by ring
    have hmap_berndt : emb (berndtOddLambertFamily q).hsum = (berndtOddLambertFamily qc).hsum :=
      berndtOddLambertFamily_map ι hq
    have h2ci : (2 * ci : ℂ⸨X⸩) = HahnSeries.C (2 * Complex.I) := by
      dsimp [ci]; rw [map_mul, map_ofNat]
    have hdiff : (shiftNatFamily (geomLambertFamily ci qc) 1).hsum -
        (geomLambertFamily (qc / ci) qc).hsum = 2 * ci * (berndtOddLambertFamily qc).hsum := by
      rw [← HahnSeries.SummableFamily.hsum_sub]
      have hterm : ∀ n : ℕ,
          (shiftNatFamily (geomLambertFamily ci qc) 1 - geomLambertFamily (qc / ci) qc) n =
            HahnSeries.C (2 * Complex.I) * berndtOddLambertFamily qc n := fun n ↦ by
        rw [HahnSeries.SummableFamily.coe_sub, Pi.sub_apply, shiftNatFamily_apply,
          geomLambertFamily_apply _ hqc, geomLambertFamily_apply _ hqc,
          berndtOddLambertFamily_apply hqc]
        have ht : 0 < (qc ^ (n + 1)).orderTop :=
          (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑(n + 1))).trans_le
            (orderTop_pow_ge_nat hqc0 hqc (n + 1))
        have h1 : 1 - ci * qc ^ (n + 1) ≠ 0 := by
          have hord : (1 - ci * qc ^ (n + 1)).orderTop = 0 := orderTop_one_sub_eq_zero (by
            have : 0 < ci.orderTop + (qc ^ (n + 1)).orderTop := by rw [hci_ord, zero_add]; exact ht
            exact this.trans_le orderTop_add_le_mul)
          intro h; rw [h, orderTop_zero] at hord; exact WithTop.top_ne_zero hord
        have h2d : 1 + ci * qc ^ (n + 1) ≠ 0 := by
          have hord : (1 - (-ci) * qc ^ (n + 1)).orderTop = 0 := orderTop_one_sub_eq_zero (by
            have : 0 < (-ci).orderTop + (qc ^ (n + 1)).orderTop := by
              rw [orderTop_neg, hci_ord, zero_add]; exact ht
            exact this.trans_le orderTop_add_le_mul)
          intro h; apply WithTop.top_ne_zero (α := ℤ)
          rw [← hord, show 1 - (-ci) * qc ^ (n + 1) = 1 + ci * qc ^ (n + 1) by ring, h,
            orderTop_zero]
        have hqci : qc / ci * qc ^ n = (-ci) * qc ^ (n + 1) := by
          calc qc / ci * qc ^ n = qc * (-ci) * qc ^ n := by rw [div_eq_mul_inv, hci_inv]
            _ = (-ci) * qc ^ (n + 1) := by rw [pow_succ']; ring
        have hfac : (1 - ci * qc ^ (n + 1)) * (1 + ci * qc ^ (n + 1)) =
            1 + qc ^ (2 * (n + 1)) := by
          rw [show qc ^ (2 * (n + 1)) = (qc ^ (n + 1)) ^ 2 by rw [← pow_mul]; ring]
          linear_combination -(qc ^ (n + 1)) ^ 2 * hci2
        rw [hqci, ← h2ci, ← hfac]
        field_simp [h1, h2d]
        ring
      ext d
      rw [HahnSeries.SummableFamily.coeff_hsum, h2ci, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.SummableFamily.coeff_hsum]
      have hfin := (berndtOddLambertFamily qc).finite_co_support d
      have hsupp1 : Function.support (fun n ↦
          ((shiftNatFamily (geomLambertFamily ci qc) 1 - geomLambertFamily (qc / ci) qc) n).coeff d)
          ⊆ hfin.toFinset := fun n hn ↦ hfin.mem_toFinset.mpr (by
        simp only [Function.mem_support, ne_eq] at hn
        intro h0; apply hn
        dsimp only at h0
        rw [hterm n, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, h0, mul_zero])
      have hsupp2 : Function.support (fun n ↦ ((berndtOddLambertFamily qc n).coeff d)) ⊆
          hfin.toFinset := fun n hn ↦ hfin.mem_toFinset.mpr hn
      rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hterm n, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    rw [hsplit, h0_term, hmap_berndt]
    linear_combination hdiff
  have hphi_emb : emb (phiSeries q) = phiSeries qc := by
    have hj_emb : ∀ m : ℕ, 0 < m → emb (jSeries m q) = jSeries m qc := fun m hm ↦ by
      have hqm : 0 < (q ^ m).orderTop :=
        (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑m)).trans_le (orderTop_pow_ge_nat hq0 hq m)
      have hqmc : 0 < (qc ^ m).orderTop :=
        (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑m)).trans_le (orderTop_pow_ge_nat hqc0 hqc m)
      dsimp [emb, qc]; rw [jSeries_def, jSeries_def, HahnSeries.mapRingHom_apply,
        map_qPochInf ι (q ^ m) hqm (by rwa [← HahnSeries.mapRingHom_apply, map_pow]),
        ← HahnSeries.mapRingHom_apply, map_pow]
    rw [phiSeries_def, phiSeries_def, map_div₀, map_pow, map_mul, map_pow, map_pow,
      hj_emb 2 (by omega), hj_emb 1 (by omega), hj_emb 4 (by omega)]
  have hrhs : 1 + Xlam ci qc + Xlam ci qc + Xlam ci qc - Xlam (-ci) qc =
      2 * ci * (1 + 4 * emb (berndtOddLambertFamily q).hsum) := by
    rw [hxl_neg, hxl_ci]
    field_simp [h2_c]
    ring
  rw [hLHS_eq, hrhs] at hchan
  have h2ci_ne : (2 * ci : ℂ⸨X⸩) ≠ 0 := mul_ne_zero h2_c hci0
  have hsq_eq := mul_left_cancel₀ h2ci_ne hchan
  have hemb_eq : emb (berndtOddLambertFamily q).hsum = emb ((phiSeries q ^ 2 - 1) / 4) := by
    rw [map_div₀, map_sub, map_pow, map_one, map_ofNat, hphi_emb]
    field_simp [h4_c]
    linear_combination -hsq_eq
  exact HahnSeries.mapRingHom_injective ι.injective hemb_eq

end BerndtIdentity

end Papers.arxiv_2307_09853
