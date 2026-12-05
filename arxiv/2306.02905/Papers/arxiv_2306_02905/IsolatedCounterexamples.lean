module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Papers.arxiv_2306_02905.IsolatedEquivalence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Counterexamples for Section 4 (`Prop 4.3` and `Cor 4.4`)

This module formalizes the counterexamples and strictness witnesses for Section 4 of Bode and
Sánchez Quiceno (`arXiv:2306.02905v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02905».condMiiiWitnessPoly`,
  `Papers.«arxiv-2306.02905».satisfiesCondMiiiPrinted_not_imp_satisfiesCondMiii`: concrete witness
  showing that the literal line-1252 axis-restriction order (`SatisfiesCondMiiiPrinted`) is
  strictly weaker than the proof-consistent Condition `(M-iii)` (`SatisfiesCondMiii`).
- `Papers.«arxiv-2306.02905».errataProp43Poly`,
  `Papers.«arxiv-2306.02905».counterexample_prop_4_3_printed_j12`: counterexample refuting the
  printed $j \in \{1, 2\}$ indexing in Condition `(M-ii)` (`\label{prop:strongboundary2}`,
  line 1251).
- `Papers.«arxiv-2306.02905».errataCor44Poly`,
  `Papers.«arxiv-2306.02905».counterexample_cor_4_4_printed`: counterexample refuting the literal
  inverted negation in Corollary 4.4 (`\label{non-isolated}`, lines 1415–1417).

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`): Section 4 (`\label{section5}`), Proposition 4.3
(`\label{prop:strongboundary2}`, lines 1248–1378), and Corollary 4.4 (`\label{non-isolated}`,
lines 1415–1417).

## Formalization notes

1. **Proposition 4.3 (`\label{prop:strongboundary2}`, line 1251)**: Condition `(M-ii)` prints
   $j = 1, 2$ instead of $j = 2, 3$; `counterexample_prop_4_3_printed_j12` refutes the printed
   $j \in \{1, 2\}$ formulation on `errataProp43Poly`.
2. **Proposition 4.3 (`\label{prop:strongboundary2}`, lines 1252 and 1310–1326, formalization
   note)**: `satisfiesCondMiiiPrinted_not_imp_satisfiesCondMiii` shows on `condMiiiWitnessPoly` that
   literal line-1252 `SatisfiesCondMiiiPrinted` does not imply proof-consistent `SatisfiesCondMiii`.
3. **Corollary 4.4 (`\label{non-isolated}`, lines 1415–1417)**: The printed statement inverts the
   negation; `counterexample_cor_4_4_printed` disproves the printed statement via `errataCor44Poly`.
-/

public section

open Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2306_02905

private theorem faceFunction_eq_self_of_monomialRadialDeg_eq {P : WeightVec} {g : MixedPolynomial}
    {d : ℕ} (hg : g ≠ 0) (hdeg : ∀ m ∈ g.support, monomialRadialDeg P m = d) :
    faceFunction P g = g := by
  obtain ⟨w, hw, hweq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hg (P := P)
  obtain ⟨m₀, hm₀, rfl⟩ := mem_radialSupport_iff.mp hw
  have hmin : minRadialDegNat P g = d := by rw [← hweq, ← monomialRadialDeg_def, hdeg m₀ hm₀]
  ext m; rw [coeff_faceFunction]
  by_cases hm : m ∈ g.support
  · rw [hdeg m hm, hmin]; simp
  · have hc0 : g.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    split_ifs <;> simp [hc0]

/-! ### Witness separating literal line-1252 `(M-iii)` from proof-consistent `(M-iii)` -/

/-- Witness polynomial $f(u, v) = u^2 + i\bar u^2 + u(v-\bar v) + i\bar u(\bar v-v) + v^3 + u^3$
satisfying `SatisfiesCondMiiiPrinted` while violating `SatisfiesCondMiii` at $(0, 1)$. -/
noncomputable def condMiiiWitnessPoly : MixedPolynomial :=
  varU ^ 2 + MvPolynomial.C Complex.I * varUbar ^ 2 + varU * (varV - varVbar) +
    MvPolynomial.C Complex.I * varUbar * (varVbar - varV) + varV ^ 3 + varU ^ 3

/-- The literal line-1252 Condition `(M-iii)` is strictly weaker than `SatisfiesCondMiii`. -/
theorem satisfiesCondMiiiPrinted_not_imp_satisfiesCondMiii :
    SatisfiesCondMiiiPrinted condMiiiWitnessPoly ∧ ¬ SatisfiesCondMiii condMiiiWitnessPoly := by
  set f := condMiiiWitnessPoly
  have hpu :
      pderivU f = MvPolynomial.C 2 * varU + (varV - varVbar) + MvPolynomial.C 3 * varU ^ 2 := by
    apply evalMixed_injective; funext z; simp [f, condMiiiWitnessPoly, pow_succ]; ring
  have hpub : pderivUbar f =
      MvPolynomial.C (2 * Complex.I) * varUbar + MvPolynomial.C Complex.I * (varVbar - varV) := by
    apply evalMixed_injective; funext z; simp [f, condMiiiWitnessPoly, pow_succ]; ring
  have hpv :
      pderivV f = varU - MvPolynomial.C Complex.I * varUbar + MvPolynomial.C 3 * varV ^ 2 := by
    apply evalMixed_injective; funext z; simp [f, condMiiiWitnessPoly, pow_succ]; ring
  have hpvb : pderivVbar f = -varU + MvPolynomial.C Complex.I * varUbar := by
    apply evalMixed_injective; funext z; simp [f, condMiiiWitnessPoly, pow_succ]
  have hs1_eq : s1 f =
      MvPolynomial.monomial (Finsupp.single 0 3) (-3 * Complex.I) -
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 3 +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 2) (6 * Complex.I) +
        MvPolynomial.monomial (Finsupp.single 2 3) (3 * Complex.I) -
        MvPolynomial.monomial (Finsupp.single 2 2 + Finsupp.single 3 1) (3 * Complex.I) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    apply evalMixed_injective; funext z
    rw [evalMixed_s1, hpu, hpub, hpv, hpvb]
    simp only [evalMixed_add, evalMixed_sub, evalMixed_mul, evalMixed_C, evalMixed_neg,
      evalMixed_pow, evalMixed_varU, evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar,
      evalMixed_monomial, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      add_zero, zero_add, pow_zero, pow_one, mul_one]
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_conj]
    ring_nf; simp only [hI2]; ring
  have hmono_neg {p : MixedPolynomial} {d : ℕ} (h : ∀ m ∈ p.support, m 0 + m 1 + m 2 + m 3 = d) :
      ∀ m ∈ (-p).support, m 0 + m 1 + m 2 + m 3 = d := fun m hm ↦
    h m (by simpa [MvPolynomial.mem_support_iff] using hm)
  have hdeg_add {p q : MixedPolynomial} {d : ℕ}
      (hp : ∀ m ∈ p.support, m 0 + m 1 + m 2 + m 3 = d)
      (hq : ∀ m ∈ q.support, m 0 + m 1 + m 2 + m 3 = d) :
      ∀ m ∈ (p + q).support, m 0 + m 1 + m 2 + m 3 = d := fun m hm ↦
    (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hp m) (hq m)
  have hdeg_sub {p q : MixedPolynomial} {d : ℕ}
      (hp : ∀ m ∈ p.support, m 0 + m 1 + m 2 + m 3 = d)
      (hq : ∀ m ∈ q.support, m 0 + m 1 + m 2 + m 3 = d) :
      ∀ m ∈ (p - q).support, m 0 + m 1 + m 2 + m 3 = d := fun m hm ↦
    hdeg_add hp (hmono_neg hq) m (sub_eq_add_neg p q ▸ hm)
  have hdeg_C_mul {c : ℂ} {p : MixedPolynomial} {d : ℕ}
      (hp : ∀ m ∈ p.support, m 0 + m 1 + m 2 + m 3 = d) :
      ∀ m ∈ (MvPolynomial.C c * p).support, m 0 + m 1 + m 2 + m 3 = d := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact hp m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  have hdeg_X (i : Fin 4) : ∀ m ∈ (MvPolynomial.X i : MixedPolynomial).support,
      m 0 + m 1 + m 2 + m 3 = 1 := fun m hm ↦ by
    rw [MvPolynomial.support_X] at hm; rw [Finset.mem_singleton.mp hm]; fin_cases i <;> simp
  have hdeg_mon {m' : Fin 4 →₀ ℕ} {c : ℂ} {d : ℕ} (hd : m' 0 + m' 1 + m' 2 + m' 3 = d) :
      ∀ m ∈ (MvPolynomial.monomial m' c).support, m 0 + m 1 + m 2 + m 3 = d := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with h0
    · exact h0 ▸ hd
    · exact absurd rfl hm
  have hs1_deg3 : ∀ w ∈ radialSupport (s1 f), w.1 + w.2 = 3 := fun w hw ↦ by
    obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
    rw [hs1_eq] at hm
    have hd : m 0 + m 1 + m 2 + m 3 = 3 := by
      refine hdeg_sub (hdeg_add (hdeg_add (hdeg_sub (hdeg_mon (by simp)) (hdeg_mon (by simp)))
        (hdeg_mon (by simp))) (hdeg_mon (by simp))) (hdeg_mon (by simp)) m hm
    simpa [radialExp_fst, radialExp_snd] using by omega
  have h30 : (3, 0) ∈ radialSupport (s1 f) := by
    refine mem_radialSupport_iff.mpr ⟨Finsupp.single 0 3, ?_,
      by ext <;> simp [radialExp_fst, radialExp_snd]⟩
    rw [MvPolynomial.mem_support_iff, hs1_eq]
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.coe_sub,
      Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, MvPolynomial.coeff_monomial]
    have h1 : Finsupp.single (0 : Fin 4) 2 + Finsupp.single 1 1 ≠ Finsupp.single 0 3 := fun h ↦ by
      have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 1) h; simp at this
    have h2 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 2 ≠ Finsupp.single 0 3 := fun h ↦ by
      have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 2) h; simp at this
    have h3 : Finsupp.single (2 : Fin 4) 3 ≠ Finsupp.single 0 3 := fun h ↦ by
      have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 2) h; simp at this
    have h4 : Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 1 ≠ Finsupp.single 0 3 := fun h ↦ by
      have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 2) h; simp at this
    simp [h1, h2, h3, h4, Complex.I_ne_zero]
  have h03 : (0, 3) ∈ radialSupport (s1 f) := by
    refine mem_radialSupport_iff.mpr ⟨Finsupp.single 2 3, ?_,
      by ext <;> simp [radialExp_fst, radialExp_snd]⟩
    rw [MvPolynomial.mem_support_iff, hs1_eq]
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.coe_sub,
      Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, MvPolynomial.coeff_monomial]
    have h1 : Finsupp.single (0 : Fin 4) 3 ≠ Finsupp.single 2 3 := fun h ↦ by
      have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 0) h; simp at this
    have h2 : Finsupp.single (0 : Fin 4) 2 + Finsupp.single 1 1 ≠ Finsupp.single 2 3 := fun h ↦ by
      have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 0) h; simp at this
    have h3 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 2 ≠ Finsupp.single 2 3 := fun h ↦ by
      have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 0) h; simp at this
    have h4 : Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 1 ≠ Finsupp.single 2 3 := fun h ↦ by
      have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 3) h; simp at this
    simp [h1, h2, h3, h4, Complex.I_ne_zero]
  have hP_iff : ∀ P : WeightVec, P ∈ effectiveOneFaceWeights (s1 f) ↔ P = mkWeightVec 1 1 := by
    have hone : ∀ P : WeightVec, P ∈ oneFaceWeights (s1 f) ↔ P = mkWeightVec 1 1 := fun P ↦ by
      constructor
      · intro hP
        obtain ⟨hprim, hcard⟩ := (isOneFaceWeight_def _ _).mp (mem_oneFaceWeights_iff.mp hP)
        obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hcard
        have hs1 := hs1_deg3 w₁ (mem_faceSupport_iff.mp hw₁).1
        have hs2 := hs1_deg3 w₂ (mem_faceSupport_iff.mp hw₂).1
        have hw_eq := (mem_faceSupport_iff.mp hw₁).2.trans (mem_faceSupport_iff.mp hw₂).2.symm
        simp only [radialWeight_def] at hw_eq
        have hdiff : (P.p1 : ℤ) * w₁.1 + P.p2 * w₁.2 = (P.p1 : ℤ) * w₂.1 + P.p2 * w₂.2 := by
          exact_mod_cast hw_eq
        have hs_eq : (w₁.1 : ℤ) + w₁.2 = (w₂.1 : ℤ) + w₂.2 := by exact_mod_cast hs1.trans hs2.symm
        have hmul : ((P.p1 : ℤ) - P.p2) * ((w₁.1 : ℤ) - w₂.1) = 0 := by nlinarith
        have h1_ne : (w₁.1 : ℤ) - w₂.1 ≠ 0 := fun h0 ↦ hne <| Prod.ext (by omega) (by omega)
        have hp_eq : P.p1 = P.p2 := by
          have := (mul_eq_zero.mp hmul).resolve_right h1_ne; omega
        exact WeightVec.eq_of_isPrimitive_of_slope_eq hprim
          ((WeightVec.isPrimitive_def _).mpr (by simp))
          (WeightVec.slope_eq_iff.mpr (by simp [hp_eq]))
      · rintro rfl
        rw [mem_oneFaceWeights_iff, isOneFaceWeight_def]
        refine ⟨(WeightVec.isPrimitive_def _).mpr (by simp), ?_⟩
        have hm1 : (3, 0) ∈ faceSupport (mkWeightVec 1 1) (s1 f) :=
          mem_faceSupport_iff_forall_le.mpr ⟨h30, fun w hw ↦ by
            simp [radialWeight_def, hs1_deg3 w hw]⟩
        have hm2 : (0, 3) ∈ faceSupport (mkWeightVec 1 1) (s1 f) :=
          mem_faceSupport_iff_forall_le.mpr ⟨h03, fun w hw ↦ by
            simp [radialWeight_def, hs1_deg3 w hw]⟩
        exact Finset.one_lt_card.mpr ⟨(3, 0), hm1, (0, 3), hm2, by decide⟩
    intro P
    have hne : oneFaceWeights (s1 f) ≠ [] :=
      List.ne_nil_of_mem ((hone (mkWeightVec 1 1)).mpr rfl)
    rw [effectiveOneFaceWeights_of_ne_nil hne, hone]
  let P₀ := mkWeightVec 1 1
  have hmono {g : MixedPolynomial} {d : ℕ} (hg : g ≠ 0)
      (hsupp : ∀ m ∈ g.support, m 0 + m 1 + m 2 + m 3 = d) :
      minRadialDeg P₀ g = (d : WithTop ℕ) ∧ faceFunction P₀ g = g := by
    have hdeg : ∀ m ∈ g.support, monomialRadialDeg P₀ m = d := fun m hm ↦ by
      simp only [monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd, P₀,
        mkWeightVec_p1, mkWeightVec_p2, one_mul]
      simpa [add_assoc] using hsupp m hm
    obtain ⟨w, hw, hweq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hg (P := P₀)
    obtain ⟨m₀, hm₀, rfl⟩ := mem_radialSupport_iff.mp hw
    have hmin : minRadialDegNat P₀ g = d := by rw [← hweq, ← monomialRadialDeg_def, hdeg m₀ hm₀]
    refine ⟨(minRadialDeg_of_ne_zero hg P₀).trans (by simp [hmin]),
      faceFunction_eq_self_of_monomialRadialDeg_eq hg hdeg⟩
  have hne_pt (p : MixedPolynomial) (z : C2) (hz : evalMixed p z ≠ 0) : p ≠ 0 := fun h0 ↦
    hz (by simp [h0])
  have hff_pvb : faceFunction P₀ (pderivVbar f) = pderivVbar f :=
    (hmono (hne_pt _ (mkC2 1 0) (fun h0 ↦ by
        rw [hpvb] at h0; simp [Complex.ext_iff] at h0))
      (by
        rw [hpvb, varU_def, varUbar_def]
        exact hdeg_add (hmono_neg (hdeg_X 0)) (hdeg_C_mul (hdeg_X 1)))).2
  have hff_pub : faceFunction P₀ (pderivUbar f) = pderivUbar f :=
    (hmono (hne_pt _ (mkC2 1 0) (by rw [hpub]; simp))
      (by
        rw [hpub, varUbar_def, varV_def, varVbar_def]
        exact hdeg_add (hdeg_C_mul (hdeg_X 1)) (hdeg_C_mul (hdeg_sub (hdeg_X 3) (hdeg_X 2))))).2
  have hdeg_pv0 : ∀ m ∈ (varU - MvPolynomial.C Complex.I * varUbar).support,
      m 0 + m 1 + m 2 + m 3 = 1 := by
    rw [varU_def, varUbar_def]; exact hdeg_sub (hdeg_X 0) (hdeg_C_mul (hdeg_X 1))
  have hdeg_pv2 : ∀ m ∈ (MvPolynomial.C (3 : ℂ) * varV ^ 2).support,
      m 0 + m 1 + m 2 + m 3 = 2 := by
    rw [varV_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
    exact hdeg_mon (by simp)
  have hdeg_pu0 : ∀ m ∈ (MvPolynomial.C 2 * varU + (varV - varVbar)).support,
      m 0 + m 1 + m 2 + m 3 = 1 := by
    rw [varU_def, varV_def, varVbar_def]
    exact hdeg_add (hdeg_C_mul (hdeg_X 0)) (hdeg_sub (hdeg_X 2) (hdeg_X 3))
  have hdeg_pu2 : ∀ m ∈ (MvPolynomial.C (3 : ℂ) * varU ^ 2).support,
      m 0 + m 1 + m 2 + m 3 = 2 := by
    rw [varU_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial]
    exact hdeg_mon (by simp)
  obtain ⟨hd_pv0, hff_pv0⟩ :=
    hmono (hne_pt _ (mkC2 1 0) (by simp [Complex.ext_iff])) hdeg_pv0
  obtain ⟨hd_pv2, hff_pv2⟩ := hmono (hne_pt _ (mkC2 0 1) (by simp)) hdeg_pv2
  obtain ⟨hd_pu0, hff_pu0⟩ := hmono (hne_pt _ (mkC2 1 0) (by simp)) hdeg_pu0
  obtain ⟨hd_pu2, hff_pu2⟩ := hmono (hne_pt _ (mkC2 1 0) (by simp)) hdeg_pu2
  have hff_pv : faceFunction P₀ (pderivV f) = varU - MvPolynomial.C Complex.I * varUbar := by
    rw [hpv, faceFunction_add_of_lt (by rw [hd_pv0, hd_pv2]; exact_mod_cast Nat.one_lt_two),
      hff_pv0]
  have hff_pu : faceFunction P₀ (pderivU f) = MvPolynomial.C 2 * varU + (varV - varVbar) := by
    rw [hpu, faceFunction_add_of_lt (by rw [hd_pu0, hd_pu2]; exact_mod_cast Nat.one_lt_two),
      hff_pu0]
  have hprinted : SatisfiesCondMiiiPrinted f := by
    rw [satisfiesCondMiiiPrinted_def]; intro P hP; rw [(hP_iff P).mp hP]; refine ⟨?_, ?_, ?_⟩
    · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, _, _, hu, _⟩
      have hru :
          restrictVZero (pderivU f) = MvPolynomial.C 2 * varU + MvPolynomial.C 3 * varU ^ 2 := by
        apply evalMixed_injective; funext w; simp [evalMixed_restrictVZero, hpu]
      obtain ⟨hd_ru0, hff_ru0⟩ := hmono
        (hne_pt (MvPolynomial.C 2 * varU) (mkC2 1 0) (by simp))
        (by rw [varU_def]; exact hdeg_C_mul (hdeg_X 0))
      rw [hru, faceFunction_add_of_lt (by rw [hd_ru0, hd_pu2]; exact_mod_cast Nat.one_lt_two),
        hff_ru0] at hu
      simp [(mem_torusC2_iff.mp hzT).1] at hu
    · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hv, _, _, _⟩
      have hru : restrictUZero (pderivV f) = MvPolynomial.C 3 * varV ^ 2 := by
        apply evalMixed_injective; funext w; simp [evalMixed_restrictUZero, hpv]
      rw [hru, hff_pv2] at hv; simp [(mem_torusC2_iff.mp hzT).2] at hv
    · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hv, _, hu, _⟩
      rw [hff_pv] at hv; rw [hff_pu] at hu
      simp only [evalMixed_add, evalMixed_sub, evalMixed_mul, evalMixed_C, evalMixed_varU,
        evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar] at hu hv
      have him_v : (z 1 - conj (z 1)).re = 0 := by simp
      have hre_u : (z 0).re = 0 := by
        have := congrArg Complex.re hu; simp [him_v] at this; linarith
      have him_u : (z 0).im = 0 := by
        have := congrArg Complex.re hv
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.conj_re, Complex.conj_im, Complex.zero_re] at this
        linarith
      exact (mem_torusC2_iff.mp hzT).1 (Complex.ext hre_u him_u)
  refine ⟨hprinted, fun hMiii ↦ ?_⟩
  have hnz := (satisfiesCondMiii_iff_ne_zero.mp hMiii) P₀ ((hP_iff P₀).mpr rfl) (mkC2 0 1)
    (fun h0 ↦ by simpa using congrArg (fun w : C2 ↦ w 1) h0)
  apply hnz
  rw [hff_pu, hff_pub, hff_pv, hff_pvb, hpub, hpvb]
  simp

/-! ### Counterexample to printed Condition `(M-ii)` ($j \in \{1, 2\}$, line 1251, Erratum 4) -/

/-- Concrete mixed polynomial $f(u, v) = u^2 + 4 \bar u \bar v + v^2$ witnessing Erratum 4 on
Condition `(M-ii)`: $s_{1,f} = 8(u^2 - v^2)$ has a $1$-face at $P = (1, 1)$, $f$ has an isolated
singularity at the origin and is `SPND`, and satisfies `(M-i)`, repaired `(M-ii)`, and `(M-iii)`,
yet fails `SatisfiesCondMiiPrinted` because $(s_{1,f})_P$ vanishes identically along its own root
curve $(e^{i\tau}, \tau)$. -/
noncomputable def errataProp43Poly : MixedPolynomial :=
  varU ^ 2 + MvPolynomial.C 4 * varUbar * varVbar + varV ^ 2

private theorem pderiv_and_s_errataProp43Poly :
    pderivU errataProp43Poly = MvPolynomial.monomial (Finsupp.single 0 1) 2 ∧
      pderivUbar errataProp43Poly = MvPolynomial.monomial (Finsupp.single 3 1) 4 ∧
      pderivV errataProp43Poly = MvPolynomial.monomial (Finsupp.single 2 1) 2 ∧
      pderivVbar errataProp43Poly = MvPolynomial.monomial (Finsupp.single 1 1) 4 ∧
      s1 errataProp43Poly = MvPolynomial.monomial (Finsupp.single 0 2) 8 -
        MvPolynomial.monomial (Finsupp.single 2 2) 8 := by
  have hev_m (i : Fin 4) (n : ℕ) (c : ℂ) (z : C2) :
      evalMixed (MvPolynomial.monomial (Finsupp.single i n) c) z = c * evalAssign z i ^ n := by
    rw [evalMixed_def, MvPolynomial.eval_monomial]
    congr 1; exact Finsupp.prod_single_index (pow_zero (evalAssign z i))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply evalMixed_injective <;> funext z <;>
    simp only [errataProp43Poly, s1_def, sq, pderivU_add, pderivU_mul, pderivU_varU,
      pderivU_varUbar, pderivU_varV, pderivU_varVbar, pderivUbar_add, pderivUbar_mul,
      pderivUbar_varU, pderivUbar_varUbar, pderivUbar_varV, pderivUbar_varVbar, pderivV_add,
      pderivV_mul, pderivV_varU, pderivV_varUbar, pderivV_varV, pderivV_varVbar,
      pderivVbar_add, pderivVbar_mul, pderivVbar_varU, pderivVbar_varUbar, pderivVbar_varV,
      pderivVbar_varVbar, evalMixed_add, evalMixed_sub, evalMixed_mul, evalMixed_conjMixed,
      evalMixed_one, evalMixed_zero, evalMixed_varU, evalMixed_varUbar, evalMixed_varV,
      evalMixed_varVbar, hev_m, evalAssign_zero, evalAssign_one, evalAssign_two, evalAssign_three,
      map_add, map_mul, map_zero, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply,
      pderivU_C, pderivUbar_C, pderivV_C, pderivVbar_C, evalMixed_C,
      show conj (4 : ℂ) = 4 from map_ofNat _ 4] <;> ring

private theorem radialSupport_s1_errataProp43Poly :
    radialSupport (s1 errataProp43Poly) = {(2, 0), (0, 2)} := by
  have hs1 := pderiv_and_s_errataProp43Poly.2.2.2.2
  have hne : Finsupp.single (0 : Fin 4) 2 ≠ Finsupp.single (2 : Fin 4) 2 := fun h ↦ by
    have := congrArg (fun x : Fin 4 →₀ ℕ ↦ x 0) h; simp at this
  ext w; simp only [mem_radialSupport_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [MvPolynomial.mem_support_iff, hs1, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub,
      Pi.sub_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hm
    by_cases h1 : Finsupp.single 0 2 = m
    · subst h1; left; ext <;> simp [radialExp_fst, radialExp_snd]
    · by_cases h2 : Finsupp.single 2 2 = m
      · subst h2; right; ext <;> simp [radialExp_fst, radialExp_snd]
      · simp [h1, h2] at hm
  · rintro (rfl | rfl)
    · refine ⟨Finsupp.single 0 2, ?_, by ext <;> simp [radialExp_fst, radialExp_snd]⟩
      rw [MvPolynomial.mem_support_iff, hs1, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub,
        Pi.sub_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [hne.symm]
    · refine ⟨Finsupp.single 2 2, ?_, by ext <;> simp [radialExp_fst, radialExp_snd]⟩
      rw [MvPolynomial.mem_support_iff, hs1, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub,
        Pi.sub_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [hne]

private theorem mem_oneFaceWeights_s1_errataProp43Poly_iff (P : WeightVec) :
    P ∈ oneFaceWeights (s1 errataProp43Poly) ↔ P = mkWeightVec 1 1 := by
  constructor
  · intro hP
    obtain ⟨hprim, hcard⟩ := (isOneFaceWeight_def _ _).mp (mem_oneFaceWeights_iff.mp hP)
    have hsub : faceSupport P (s1 errataProp43Poly) ⊆ {(2, 0), (0, 2)} := fun w hw ↦
      radialSupport_s1_errataProp43Poly ▸ (mem_faceSupport_iff.mp hw).1
    have heq_fs : faceSupport P (s1 errataProp43Poly) = {(2, 0), (0, 2)} :=
      Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)
    have h20 : (2, 0) ∈ faceSupport P (s1 errataProp43Poly) := by simp [heq_fs]
    have h02 : (0, 2) ∈ faceSupport P (s1 errataProp43Poly) := by simp [heq_fs]
    have hdeg := (mem_faceSupport_iff.mp h20).2.trans (mem_faceSupport_iff.mp h02).2.symm
    simp only [radialWeight_def, mul_zero, add_zero, zero_add] at hdeg
    refine WeightVec.eq_of_isPrimitive_of_slope_eq hprim
      ((WeightVec.isPrimitive_def _).mpr (by simp)) (WeightVec.slope_eq_iff.mpr ?_)
    simp only [mkWeightVec_p1, mkWeightVec_p2]; omega
  · rintro rfl
    rw [mem_oneFaceWeights_iff, isOneFaceWeight_def]
    refine ⟨(WeightVec.isPrimitive_def _).mpr (by simp), ?_⟩
    have hfs : faceSupport (mkWeightVec 1 1) (s1 errataProp43Poly) = {(2, 0), (0, 2)} := by
      ext w; rw [mem_faceSupport_iff_forall_le, radialSupport_s1_errataProp43Poly]
      simp only [Finset.mem_insert, Finset.mem_singleton, radialWeight_def, mkWeightVec_p1,
        mkWeightVec_p2, one_mul]
      exact ⟨fun h ↦ h.1, fun h ↦ by rcases h with rfl | rfl <;>
        exact ⟨by simp, fun _ h' ↦ by rcases h' with rfl | rfl <;> omega⟩⟩
    rw [hfs]; decide

/-- Counterexample refuting the literal $j \in \{1, 2\}$ indexing in Condition `(M-ii)` (line 1251):
`errataProp43Poly` vanishes and is singular at $0$, has an isolated singularity at $0$, is `SPND`,
and satisfies `(M-i)`, repaired `(M-ii)`, and `(M-iii)`, yet violates `SatisfiesCondMiiPrinted`. -/
theorem counterexample_prop_4_3_printed_j12 :
    evalMixed errataProp43Poly 0 = 0 ∧ (0 : C2) ∈ singularSet errataProp43Poly ∧
      HasIsolatedSingularity errataProp43Poly ∧ IsSPND errataProp43Poly ∧
      SatisfiesCondMi errataProp43Poly ∧ SatisfiesCondMiiRepaired errataProp43Poly ∧
      SatisfiesCondMiii errataProp43Poly ∧ ¬ SatisfiesCondMiiPrinted errataProp43Poly := by
  set f := errataProp43Poly; let P₀ := mkWeightVec 1 1
  obtain ⟨hpu, hpub, hpv, hpvb, hs1_eq⟩ := pderiv_and_s_errataProp43Poly
  have hev_pu (z : C2) : evalMixed (pderivU f) z = 2 * z 0 := by
    simp [f, hpu, evalMixed_monomial]
  have hev_pub (z : C2) : evalMixed (pderivUbar f) z = 4 * conj (z 1) := by
    simp [f, hpub, evalMixed_monomial]
  have hev_pv (z : C2) : evalMixed (pderivV f) z = 2 * z 1 := by
    simp [f, hpv, evalMixed_monomial]
  have hev_pvb (z : C2) : evalMixed (pderivVbar f) z = 4 * conj (z 0) := by
    simp [f, hpvb, evalMixed_monomial]
  have hev_s1 (z : C2) : evalMixed (s1 f) z = 8 * (z 0 ^ 2 - z 1 ^ 2) := by
    rw [evalMixed_s1, hev_pu, hev_pub, hev_pv, hev_pvb]
    simp only [map_mul, map_ofNat, Complex.conj_conj]; ring
  have hev_s2 (z : C2) : evalMixed (s2 f) z = ((4 * ‖z 0‖ ^ 2 - 16 * ‖z 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [evalMixed_s2, hev_pu, hev_pub]; congr 1
    simp only [norm_mul, RCLike.norm_ofNat, RCLike.norm_conj]; ring
  have hev_s3 (z : C2) : evalMixed (s3 f) z = ((4 * ‖z 1‖ ^ 2 - 16 * ‖z 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [evalMixed_s3, hev_pv, hev_pvb]; congr 1
    simp only [norm_mul, RCLike.norm_ofNat, RCLike.norm_conj]; ring
  have hf0 : evalMixed f 0 = 0 := by simp [f, errataProp43Poly]
  have hs0 : (0 : C2) ∈ singularSet f := by rw [mem_singularSet_iff, hev_s1, hev_s2, hev_s3]; simp
  have hiso : HasIsolatedSingularity f := (hasIsolatedSingularity_def f).mpr <| by
    refine ⟨hs0, Set.univ, Filter.univ_mem, ?_⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hs0⟩
    obtain ⟨_, hs2_z, hs3_z⟩ := mem_singularSet_iff.mp hz
    have h2 : 4 * ‖z 0‖ ^ 2 - 16 * ‖z 1‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp (hev_s2 z ▸ hs2_z)
    have h3 : 4 * ‖z 1‖ ^ 2 - 16 * ‖z 0‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp (hev_s3 z ▸ hs3_z)
    exact ext_C2 (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
      (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  have hP₀_one : P₀ ∈ oneFaceWeights (s1 f) :=
    (mem_oneFaceWeights_s1_errataProp43Poly_iff P₀).mpr rfl
  have heff_iff : ∀ P, P ∈ effectiveOneFaceWeights (s1 f) ↔ P = P₀ := fun P ↦ by
    rw [effectiveOneFaceWeights_of_ne_nil (List.ne_nil_of_mem hP₀_one),
      mem_oneFaceWeights_s1_errataProp43Poly_iff]
  have hff_s1_eq : ∀ P : WeightVec, P.p1 = P.p2 → faceFunction P (s1 f) = s1 f := fun P hp ↦ by
    refine faceFunction_eq_self_of_monomialRadialDeg_eq (d := 2 * P.p1)
      (fun h0 ↦ by have := hev_s1 (mkC2 1 0); simp [h0] at this) fun m hm ↦ ?_
    rcases Finset.mem_insert.mp (radialSupport_s1_errataProp43Poly ▸
      mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩) with h1 | h2
    · rw [monomialRadialDeg_def, h1, radialWeight_def]; ring
    · rw [Finset.mem_singleton] at h2; rw [monomialRadialDeg_def, h2, radialWeight_def, ← hp]; ring
  have hsing_s1 : ∀ z ∈ singularSet (s1 f), z = 0 := fun z hz ↦ by
    have hs1_p : s1 f = MvPolynomial.C 8 * (varU * varU) - MvPolynomial.C 8 * (varV * varV) := by
      apply evalMixed_injective; funext w; rw [hev_s1]; simp; ring
    obtain ⟨_, hs2_z, hs3_z⟩ := mem_singularSet_iff.mp hz
    rw [evalMixed_s2, hs1_p, Complex.ofReal_eq_zero] at hs2_z
    rw [evalMixed_s3, hs1_p, Complex.ofReal_eq_zero] at hs3_z
    have he2 : ‖evalMixed (pderivU (MvPolynomial.C 8 * (varU * varU) -
        MvPolynomial.C 8 * (varV * varV))) z‖ ^ 2 -
        ‖evalMixed (pderivUbar (MvPolynomial.C 8 * (varU * varU) -
          MvPolynomial.C 8 * (varV * varV))) z‖ ^ 2 = 0 := hs2_z
    have he3 : ‖evalMixed (pderivV (MvPolynomial.C 8 * (varU * varU) -
        MvPolynomial.C 8 * (varV * varV))) z‖ ^ 2 -
        ‖evalMixed (pderivVbar (MvPolynomial.C 8 * (varU * varU) -
          MvPolynomial.C 8 * (varV * varV))) z‖ ^ 2 = 0 := hs3_z
    simp only [pderivU_sub, pderivU_mul, pderivU_C, pderivU_varU, pderivU_varV, pderivUbar_sub,
      pderivUbar_mul, pderivUbar_C, pderivUbar_varU, pderivUbar_varV, pderivV_sub, pderivV_mul,
      pderivV_C, pderivV_varU, pderivV_varV, pderivVbar_sub, pderivVbar_mul, pderivVbar_C,
      pderivVbar_varU, pderivVbar_varV, evalMixed_add, evalMixed_mul, evalMixed_C,
      evalMixed_varU, evalMixed_varV, evalMixed_zero, evalMixed_neg, zero_mul, mul_zero,
      zero_add, add_zero, sub_zero, zero_sub, mul_one, one_mul, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at he2 he3
    have h0 : ‖8 * (z 0 + z 0)‖ = 0 := sq_eq_zero_iff.mp he2
    have h1 : ‖-(8 * (z 1 + z 1))‖ = 0 := sq_eq_zero_iff.mp he3
    have hz0 : z 0 = 0 := by
      have := norm_eq_zero.mp h0; rw [show (8 : ℂ) * (z 0 + z 0) = 16 * z 0 by ring] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hz1 : z 1 = 0 := by
      have := norm_eq_zero.mp h1
      rw [show -(8 * (z 1 + z 1)) = -16 * z 1 by ring] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact ext_C2 (by simp [hz0]) (by simp [hz1])
  have hMi : SatisfiesCondMi f := by
    rw [satisfiesCondMi_def]
    refine ⟨(isNice_def _).mpr fun w hw ↦ ?_, ?_⟩
    · exfalso
      obtain ⟨hw1, hw2⟩ := pos_of_isNonExtremeVertex hw
      obtain ⟨P, _, _, _, _, hw_fs, _⟩ := (isNonExtremeVertex_def _ _).mp hw
      have hr : w ∈ ({(2, 0), (0, 2)} : Finset (ℕ × ℕ)) :=
        radialSupport_s1_errataProp43Poly ▸ (mem_faceSupport_iff.mp hw_fs).1
      rcases Finset.mem_insert.mp hr with rfl | h2
      · exact Nat.lt_irrefl 0 hw2
      · rw [Finset.mem_singleton] at h2; subst h2; exact Nat.lt_irrefl 0 hw1
    · have hP1 : firstWeight (s1 f) = P₀ :=
        (heff_iff _).mp (firstWeight_mem_effectiveOneFaceWeights _)
      have hPn : lastWeight (s1 f) = P₀ :=
        (heff_iff _).mp (lastWeight_mem_effectiveOneFaceWeights _)
      rw [isIND_iff_effectiveWeights, hP1, hPn, hff_s1_eq P₀ (by simp [P₀])]
      refine ⟨?_, ?_, fun P hlo hhi ↦ ?_⟩
      · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨_, hS⟩, hz1⟩
        exact hz1 (by simp [hsing_s1 z hS])
      · rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨⟨_, hS⟩, hz0⟩
        exact hz0 (by simp [hsing_s1 z hS])
      · have hp : P.p1 = P.p2 := by
          simpa [P₀, mkWeightVec_p1, mkWeightVec_p2] using
            WeightVec.slope_eq_iff.mp (le_antisymm hhi hlo)
        rw [hff_s1_eq P hp, isFaceND_def, Set.eq_empty_iff_forall_notMem]
        rintro z ⟨⟨_, hS⟩, hzT⟩; exact (mem_torusC2_iff.mp hzT).1 (by simp [hsing_s1 z hS])
  have hff_mono (g : MixedPolynomial) (d : ℕ) (m₁ m₂ : Fin 4 →₀ ℕ) (c₁ c₂ : ℂ)
      (hg : g = MvPolynomial.monomial m₁ c₁ - MvPolynomial.monomial m₂ c₂) (hne : g ≠ 0)
      (hd1 : monomialRadialDeg P₀ m₁ = d) (hd2 : monomialRadialDeg P₀ m₂ = d) :
      faceFunction P₀ g = g := by
    refine faceFunction_eq_self_of_monomialRadialDeg_eq (d := d) hne fun m hm ↦ ?_
    rw [MvPolynomial.mem_support_iff, hg, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub,
      Pi.sub_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hm
    by_cases h1 : m₁ = m; · exact h1 ▸ hd1
    · by_cases h2 : m₂ = m; · exact h2 ▸ hd2
      · simp [h1, h2] at hm
  have hff_pu : faceFunction P₀ (pderivU f) = pderivU f :=
    hff_mono (pderivU f) 1 (Finsupp.single 0 1) (Finsupp.single 0 1) 2 0
      (by simp [f, hpu]) (fun h0 ↦ by have := hev_pu (mkC2 1 0); simp [h0] at this)
      (by simp [monomialRadialDeg_single, P₀]) (by simp [monomialRadialDeg_single, P₀])
  have hff_pv : faceFunction P₀ (pderivV f) = pderivV f :=
    hff_mono (pderivV f) 1 (Finsupp.single 2 1) (Finsupp.single 2 1) 2 0
      (by simp [f, hpv]) (fun h0 ↦ by have := hev_pv (mkC2 0 1); simp [h0] at this)
      (by simp [monomialRadialDeg_single, P₀]) (by simp [monomialRadialDeg_single, P₀])
  have hMiii : SatisfiesCondMiii f := by
    rw [satisfiesCondMiii_iff_ne_zero]; intro P hP z hzne ⟨hu, _, hv, _⟩
    rw [(heff_iff P).mp hP, hff_pu, hev_pu] at hu; rw [(heff_iff P).mp hP, hff_pv, hev_pv] at hv
    exact hzne (ext_C2 (by simpa using (mul_eq_zero.mp hu).resolve_left two_ne_zero)
      (by simpa using (mul_eq_zero.mp hv).resolve_left two_ne_zero))
  have hs2_mono : s2 f = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 4 -
      MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 16 := by
    apply evalMixed_injective; funext z
    rw [hev_s2, evalMixed_sub, evalMixed_monomial, evalMixed_monomial]
    have h0 : z 0 * conj (z 0) = ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : z 1 * conj (z 1) = ((‖z 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      add_zero, zero_add, pow_one, pow_zero, mul_one, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    linear_combination -4 * h0 + 16 * h1
  have hs3_mono : s3 f = MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 4 -
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 16 := by
    apply evalMixed_injective; funext z
    rw [hev_s3, evalMixed_sub, evalMixed_monomial, evalMixed_monomial]
    have h0 : z 0 * conj (z 0) = ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : z 1 * conj (z 1) = ((‖z 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      add_zero, zero_add, pow_one, pow_zero, mul_one, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    linear_combination -4 * h1 + 16 * h0
  have hd_u : monomialRadialDeg P₀ (Finsupp.single 0 1 + Finsupp.single 1 1) = 2 := by
    simp [monomialRadialDeg_add, monomialRadialDeg_single, P₀]
  have hd_v : monomialRadialDeg P₀ (Finsupp.single 2 1 + Finsupp.single 3 1) = 2 := by
    simp [monomialRadialDeg_add, monomialRadialDeg_single, P₀]
  have hff_s2 : faceFunction P₀ (s2 f) = s2 f := hff_mono (s2 f) 2 _ _ 4 16 hs2_mono
    (fun h0 ↦ by have := hev_s2 (mkC2 1 0); simp [h0] at this) hd_u hd_v
  have hff_s3 : faceFunction P₀ (s3 f) = s3 f := hff_mono (s3 f) 2 _ _ 4 16 hs3_mono
    (fun h0 ↦ by have := hev_s3 (mkC2 1 0); simp [h0] at this) hd_v hd_u
  have hMii : SatisfiesCondMiiRepaired f := by
    rw [satisfiesCondMiiRepaired_def]
    intro P hP τ₀ ε; rw [(heff_iff P).mp hP]
    refine ⟨fun u t hp ↦ ?_, fun t v hp ↦ ?_⟩
    · rw [isPolarRootParam_def] at hp
      have hroot := hp.2.2.2.2 τ₀ ⟨by linarith [hp.1], by linarith [hp.1]⟩
      rw [polarFaceMap_def, hff_s1_eq P₀ (by simp [P₀]), hev_s1] at hroot
      have hsq : u τ₀ ^ 2 = Complex.exp ((t τ₀ : ℂ) * Complex.I) ^ 2 := by
        simpa [mkC2_zero, mkC2_one] using sub_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left
          (by norm_num))
      have hnu : ‖u τ₀‖ ^ 2 = 1 := by
        simpa [norm_pow, Complex.norm_exp_ofReal_mul_I] using congrArg norm hsq
      exact ⟨fun h0 ↦ by
          rw [polarFaceMap_def, hff_s2, hev_s2] at h0; simp [hnu] at h0; norm_num at h0,
        fun h0 ↦ by rw [polarFaceMap_def, hff_s3, hev_s3] at h0; simp [hnu] at h0; norm_num at h0⟩
    · rw [isPolarRootParamU_def] at hp
      have hroot := hp.2.2.2.2 τ₀ ⟨by linarith [hp.1], by linarith [hp.1]⟩
      rw [polarFaceMapU_def, hff_s1_eq P₀ (by simp [P₀]), hev_s1] at hroot
      have hsq : Complex.exp ((t τ₀ : ℂ) * Complex.I) ^ 2 = v τ₀ ^ 2 := by
        simpa [mkC2_zero, mkC2_one] using sub_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left
          (by norm_num))
      have hnv : ‖v τ₀‖ ^ 2 = 1 := by
        simpa [norm_pow, Complex.norm_exp_ofReal_mul_I] using (congrArg norm hsq).symm
      exact ⟨fun h0 ↦ by
          rw [polarFaceMapU_def, hff_s2, hev_s2] at h0; simp [hnv] at h0; norm_num at h0,
        fun h0 ↦ by rw [polarFaceMapU_def, hff_s3, hev_s3] at h0; simp [hnv] at h0; norm_num at h0⟩
  have hspnd : IsSPND f := (isolatedSingularity_iff_isSPND_of_condM hs0 hMi hMii hMiii).mp hiso
  have hnot_pr : ¬ SatisfiesCondMiiPrinted f := fun hpr ↦ by
    rw [satisfiesCondMiiPrinted_def] at hpr
    let u : ℝ → ℂ := fun τ ↦ Complex.exp ((τ : ℂ) * Complex.I)
    have hparam : IsPolarRootParam P₀ (s1 f) 0 1 u id := (isPolarRootParam_def _ _ _ _ _ _).mpr
      ⟨zero_lt_one, (Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn, contDiffOn_id,
        fun _ _ ↦ Or.inr (by rw [deriv_id]; exact one_ne_zero),
        fun τ _ ↦ by rw [polarFaceMap_def, hff_s1_eq P₀ (by simp [P₀]), hev_s1]; simp [u]⟩
    have hno := (hpr P₀ ((heff_iff P₀).mpr rfl) 0 1 u id hparam).1
      (by rw [polarFaceMap_def, hff_s1_eq P₀ (by simp [P₀]), hev_s1]; simp [u])
    rw [show (fun τ ↦ (polarFaceMap P₀ (s1 f) (u τ) (id τ)).re) = fun _ ↦ 0 by
      funext τ; rw [polarFaceMap_def, hff_s1_eq P₀ (by simp [P₀]), hev_s1]; simp [u]] at hno
    exact hno isLocalExtr_const
  exact ⟨hf0, hs0, hiso, hspnd, hMi, hMii, hMiii, hnot_pr⟩

/-! ### Counterexample to printed Corollary 4.4 (lines 1415–1417, Erratum 5) -/

/-- Concrete mixed polynomial $f(u, v) = (u - v)(\bar u - \bar v) + u^2 \bar u + i v^2 \bar v$
refuting the printed inverted negation in Corollary 4.4 (lines 1415–1417, Erratum 5). -/
noncomputable def errataCor44Poly : MixedPolynomial :=
  (varU - varV) * (varUbar - varVbar) + varU ^ 2 * varUbar +
    MvPolynomial.C Complex.I * varV ^ 2 * varVbar

private theorem polarFaceMap_one_one_eq_zero_of_scale {g : MixedPolynomial} {k : ℕ}
    {a b : ℂ} (ha : a ≠ 0)
    (hpt : ∀ s : ℝ, evalMixed g (mkC2 ((s : ℂ) * Complex.I) (s : ℂ)) =
      a * (s : ℂ) ^ k + b * (s : ℂ) ^ (k + 1))
    {u : ℂ} {t : ℝ} {c : ℂ}
    (hdiag : ∀ s : ℝ, evalMixed g
      (mkC2 ((s : ℂ) * u) ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        c * (s : ℂ) ^ (k + 1)) :
    polarFaceMap (mkWeightVec 1 1) g u t = 0 := by
  let P₀ := mkWeightVec 1 1; set d := minRadialDegNat P₀ g
  have hd_le : d ≤ k := by
    by_contra hgt; push Not at hgt
    let ψ : ℝ → ℂ := fun s ↦ (a + b * (s : ℂ)) -
      (s : ℂ) * ((s : ℂ) ^ (d - (k + 1)) * polarPolyLift P₀ g Complex.I s 0)
    have hψ_cont : Continuous ψ :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub <|
        Complex.continuous_ofReal.mul ((Complex.continuous_ofReal.pow _).mul
          ((contDiff_polarPolyLift (n := 0) P₀ g).continuous.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
    have hψ0 : ψ 0 ≠ 0 := by
      change a + b * 0 - 0 * _ ≠ 0; simp [ha]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (hψ_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hψ0))
    set s₀ := r / 2; have hs₀_pos : 0 < s₀ := by positivity
    have hsc := evalMixed_scale_eq_polarPolyLift P₀ g Complex.I s₀ 0
    simp only [P₀, mkWeightVec_p1, mkWeightVec_p2, pow_one, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one] at hsc
    rw [hpt s₀] at hsc
    have hpow : (s₀ : ℂ) ^ d = (s₀ : ℂ) ^ k * ((s₀ : ℂ) * (s₀ : ℂ) ^ (d - (k + 1))) := by
      rw [← mul_assoc, ← pow_succ, ← pow_add, show k + 1 + (d - (k + 1)) = d by omega]
    have hmul0 : (s₀ : ℂ) ^ k * ψ s₀ = 0 := by
      dsimp only [ψ, P₀, d] at hsc hpow ⊢; rw [hpow] at hsc; linear_combination hsc
    exact hball
      (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
        dsimp only [s₀]; linarith)
      ((mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')))
  by_contra hne
  let φ : ℝ → ℂ := fun s ↦ polarPolyLift P₀ g u s t - c * (s : ℂ) ^ (k + 1 - d)
  have hφ_cont : Continuous φ :=
    ((contDiff_polarPolyLift (n := 0) P₀ g).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).sub
      (continuous_const.mul (Complex.continuous_ofReal.pow _))
  have hφ0 : φ 0 ≠ 0 := by
    change polarPolyLift P₀ g u 0 t - c * (0 : ℂ) ^ (k + 1 - d) ≠ 0
    rw [polarPolyLift_zero, zero_pow (by omega : k + 1 - d ≠ 0), mul_zero, sub_zero]
    exact hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hφ_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hφ0))
  set s₀ := r / 2; have hs₀_pos : 0 < s₀ := by positivity
  have hsc := evalMixed_scale_eq_polarPolyLift P₀ g u s₀ t
  simp only [P₀, mkWeightVec_p1, mkWeightVec_p2, pow_one] at hsc
  rw [hdiag s₀] at hsc
  have hpow : (s₀ : ℂ) ^ d * (s₀ : ℂ) ^ (k + 1 - d) = (s₀ : ℂ) ^ (k + 1) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hmul0 : (s₀ : ℂ) ^ d * φ s₀ = 0 := by
    dsimp only [φ, P₀, d] at hsc hpow ⊢; rw [← hpow] at hsc; linear_combination -hsc
  exact hball
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]; dsimp only [s₀]; linarith)
    ((mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')))

/-- Counterexample refuting the literal printed formulation of Corollary 4.4 (lines 1415–1417,
Erratum 5): for $P = (1, 1)$ and $p = (1, 1) \in (\mathbb{C}^*)^2$, `errataCor44Poly` vanishes and
is singular at $0$, $p$ solves $(s_{1,f})_P(p) = (s_{2,f})_P(p) = (s_{3,f})_P(p) = 0$, the local
immersed root parametrization $\tau \mapsto (e^{i\tau}, \tau)$ of $(s_{1,f})_P = 0$ through $p$
violates BOTH `(M-ii)` and `(M-iii)` at $p$, yet `HasIsolatedSingularity errataCor44Poly` holds. -/
theorem counterexample_cor_4_4_printed :
    let P := mkWeightVec 1 1; let p := mkC2 1 1
    let u : ℝ → ℂ := fun τ ↦ Complex.exp ((τ : ℂ) * Complex.I)
    evalMixed errataCor44Poly 0 = 0 ∧ (0 : C2) ∈ singularSet errataCor44Poly ∧ p ∈ torusC2 ∧
      evalMixed (faceFunction P (s1 errataCor44Poly)) p = 0 ∧
      evalMixed (faceFunction P (s2 errataCor44Poly)) p = 0 ∧
      evalMixed (faceFunction P (s3 errataCor44Poly)) p = 0 ∧
      IsPolarRootParam P (s1 errataCor44Poly) 0 1 u id ∧
      mkC2 (u 0) (Complex.exp (((id 0 : ℝ) : ℂ) * Complex.I)) = p ∧
      (polarFaceMap P (s2 errataCor44Poly) (u 0) (id 0) = 0 ∧
        IsLocalExtr (fun τ ↦ (polarFaceMap P (s2 errataCor44Poly) (u τ) (id τ)).re) 0) ∧
      (polarFaceMap P (s3 errataCor44Poly) (u 0) (id 0) = 0 ∧
        IsLocalExtr (fun τ ↦ (polarFaceMap P (s3 errataCor44Poly) (u τ) (id τ)).re) 0) ∧
      (evalMixed (faceFunction P (pderivU errataCor44Poly)) p = 0 ∧
        evalMixed (faceFunction P (pderivUbar errataCor44Poly)) p = 0 ∧
        evalMixed (faceFunction P (pderivV errataCor44Poly)) p = 0 ∧
        evalMixed (faceFunction P (pderivVbar errataCor44Poly)) p = 0) ∧
      HasIsolatedSingularity errataCor44Poly := by
  intro P p u; set f := errataCor44Poly
  have hev_pu (w₁ w₂ : ℂ) : evalMixed (pderivU f) (mkC2 w₁ w₂) =
      (conj w₁ - conj w₂) + 2 * w₁ * conj w₁ := by
    simp only [f, errataCor44Poly, sq, pderivU_add, pderivU_sub, pderivU_mul, pderivU_C,
      pderivU_varU, pderivU_varUbar, pderivU_varV, pderivU_varVbar, evalMixed_add, evalMixed_sub,
      evalMixed_mul, evalMixed_C, evalMixed_one, evalMixed_zero, evalMixed_varU, evalMixed_varUbar,
      evalMixed_varV, evalMixed_varVbar, mkC2_zero, mkC2_one]; ring
  have hev_pub (w₁ w₂ : ℂ) : evalMixed (pderivUbar f) (mkC2 w₁ w₂) = (w₁ - w₂) + w₁ ^ 2 := by
    simp only [f, errataCor44Poly, sq, pderivUbar_add, pderivUbar_sub, pderivUbar_mul, pderivUbar_C,
      pderivUbar_varU, pderivUbar_varUbar, pderivUbar_varV, pderivUbar_varVbar, evalMixed_add,
      evalMixed_sub, evalMixed_mul, evalMixed_C, evalMixed_one, evalMixed_zero, evalMixed_varU,
      evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar, mkC2_zero, mkC2_one]; ring
  have hev_pv (w₁ w₂ : ℂ) : evalMixed (pderivV f) (mkC2 w₁ w₂) =
      -(conj w₁ - conj w₂) + 2 * Complex.I * w₂ * conj w₂ := by
    simp only [f, errataCor44Poly, sq, pderivV_add, pderivV_sub, pderivV_mul, pderivV_C,
      pderivV_varU, pderivV_varUbar, pderivV_varV, pderivV_varVbar, evalMixed_add, evalMixed_sub,
      evalMixed_mul, evalMixed_C, evalMixed_one, evalMixed_zero, evalMixed_varU, evalMixed_varUbar,
      evalMixed_varV, evalMixed_varVbar, mkC2_zero, mkC2_one]; ring
  have hev_pvb (w₁ w₂ : ℂ) : evalMixed (pderivVbar f) (mkC2 w₁ w₂) =
      -(w₁ - w₂) + Complex.I * w₂ ^ 2 := by
    simp only [f, errataCor44Poly, sq, pderivVbar_add, pderivVbar_sub, pderivVbar_mul, pderivVbar_C,
      pderivVbar_varU, pderivVbar_varUbar, pderivVbar_varV, pderivVbar_varVbar, evalMixed_add,
      evalMixed_sub, evalMixed_mul, evalMixed_C, evalMixed_one, evalMixed_zero, evalMixed_varU,
      evalMixed_varUbar, evalMixed_varV, evalMixed_varVbar, mkC2_zero, mkC2_one]; ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpu_curve (τ : ℝ) : polarFaceMap P (pderivU f) (u τ) τ = 0 :=
    polarFaceMap_one_one_eq_zero_of_scale (k := 1) (a := -1 - Complex.I) (b := 2)
      (by intro h; have := congrArg Complex.re h; norm_num at this)
      (fun s ↦ by
        rw [hev_pu]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        linear_combination -2 * (s : ℂ) ^ 2 * hI2)
      (c := 2 * u τ * conj (u τ)) (fun s ↦ by rw [hev_pu]; simp [u]; ring)
  have hpub_curve (τ : ℝ) : polarFaceMap P (pderivUbar f) (u τ) τ = 0 :=
    polarFaceMap_one_one_eq_zero_of_scale (k := 1) (a := -1 + Complex.I) (b := -1)
      (by intro h; have := congrArg Complex.re h; norm_num at this)
      (fun s ↦ by rw [hev_pub]; linear_combination (s : ℂ) ^ 2 * hI2)
      (c := u τ ^ 2) (fun s ↦ by rw [hev_pub]; simp [u]; ring)
  have hpv_curve (τ : ℝ) : polarFaceMap P (pderivV f) (u τ) τ = 0 :=
    polarFaceMap_one_one_eq_zero_of_scale (k := 1) (a := 1 + Complex.I) (b := 2 * Complex.I)
      (by intro h; have := congrArg Complex.re h; norm_num at this)
      (fun s ↦ by rw [hev_pv]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring)
      (c := 2 * Complex.I * u τ * conj (u τ)) (fun s ↦ by rw [hev_pv]; simp [u]; ring)
  have hpvb_curve (τ : ℝ) : polarFaceMap P (pderivVbar f) (u τ) τ = 0 :=
    polarFaceMap_one_one_eq_zero_of_scale (k := 1) (a := 1 - Complex.I) (b := Complex.I)
      (by intro h; have := congrArg Complex.re h; norm_num at this)
      (fun s ↦ by rw [hev_pvb]; ring)
      (c := Complex.I * u τ ^ 2) (fun s ↦ by rw [hev_pvb]; simp [u]; ring)
  have hs1_curve (τ : ℝ) : polarFaceMap P (s1 f) (u τ) τ = 0 :=
    polarFaceMap_one_one_eq_zero_of_scale (k := 3) (a := 6 * Complex.I) (b := 0)
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (fun s ↦ by
        rw [evalMixed_s1, hev_pu, hev_pub, hev_pv, hev_pvb]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, Complex.conj_ofReal,
          Complex.conj_I]
        linear_combination (-3 * Complex.I * (s : ℂ) ^ 3) * hI2)
      (c := -4 * Complex.I * u τ * conj (u τ) ^ 3)
      (fun s ↦ by
        rw [evalMixed_s1, hev_pu, hev_pub, hev_pv, hev_pvb]
        simp only [u, sub_self, neg_zero, zero_add, map_mul, map_pow, Complex.conj_ofReal,
          Complex.conj_I]
        ring)
  have hs2_curve (τ : ℝ) : polarFaceMap P (s2 f) (u τ) τ = 0 :=
    polarFaceMap_one_one_eq_zero_of_scale (k := 3) (a := -6) (b := 3) (by norm_num)
      (fun s ↦ by
        rw [s2_def, evalMixed_sub, evalMixed_mul, evalMixed_conjMixed, evalMixed_mul,
          evalMixed_conjMixed, hev_pu, hev_pub]
        simp only [map_add, map_sub, map_neg, map_mul, map_pow, Complex.conj_ofReal,
          Complex.conj_I, map_ofNat]
        have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI2
        ring_nf; simp only [hI2, hI4]; ring)
      (c := 3 * u τ ^ 2 * conj (u τ) ^ 2)
      (fun s ↦ by
        rw [s2_def, evalMixed_sub, evalMixed_mul, evalMixed_conjMixed, evalMixed_mul,
          evalMixed_conjMixed, hev_pu, hev_pub]
        simp only [u, sub_self, zero_add, map_mul, map_pow, Complex.conj_ofReal, map_ofNat,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring)
  have hs3_curve (τ : ℝ) : polarFaceMap P (s3 f) (u τ) τ = 0 :=
    polarFaceMap_one_one_eq_zero_of_scale (k := 3) (a := 6) (b := 3) (by norm_num)
      (fun s ↦ by
        rw [s3_def, evalMixed_sub, evalMixed_mul, evalMixed_conjMixed, evalMixed_mul,
          evalMixed_conjMixed, hev_pv, hev_pvb]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, Complex.conj_ofReal,
          Complex.conj_I, map_ofNat]
        linear_combination (-6 * (s : ℂ) ^ 3 - 3 * (s : ℂ) ^ 4) * hI2)
      (c := 3 * u τ ^ 2 * conj (u τ) ^ 2)
      (fun s ↦ by
        rw [s3_def, evalMixed_sub, evalMixed_mul, evalMixed_conjMixed, evalMixed_mul,
          evalMixed_conjMixed, hev_pv, hev_pvb]
        simp only [u, sub_self, neg_zero, zero_add, map_mul, map_pow, Complex.conj_I,
          Complex.conj_ofReal, Complex.conj_conj, map_ofNat]
        linear_combination (-3 * (s : ℂ) ^ 4 * Complex.exp ((τ : ℂ) * Complex.I) ^ 2 *
          conj (Complex.exp ((τ : ℂ) * Complex.I)) ^ 2) * hI2)
  have hp_eq : mkC2 (u 0) (Complex.exp (((id 0 : ℝ) : ℂ) * Complex.I)) = p := by simp [u, p]
  have hf0 : evalMixed f 0 = 0 := by simp [f, errataCor44Poly]
  have hs0 : (0 : C2) ∈ singularSet f := by
    rw [mem_singularSet_iff_norm_sq, show (0 : C2) = mkC2 0 0 by simp, hev_pu, hev_pub, hev_pv,
      hev_pvb]; simp
  have hiso : HasIsolatedSingularity f := (hasIsolatedSingularity_def f).mpr <| by
    refine ⟨hs0, Set.univ, Filter.univ_mem, ?_⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hs0⟩
    rw [← mkC2_eta z, mem_singularSet_iff_norm_sq, hev_pu, hev_pub, hev_pv, hev_pvb] at hz
    obtain ⟨hs1_z, hs2_z, hs3_z⟩ := hz
    set a := (conj (z 0) - conj (z 1)) + 2 * z 0 * conj (z 0); set b := (z 0 - z 1) + z 0 ^ 2
    set c := -(conj (z 0) - conj (z 1)) + 2 * Complex.I * z 1 * conj (z 1)
    set d := -(z 0 - z 1) + Complex.I * z 1 ^ 2
    have hna : ‖a‖ = ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
    have hnc : ‖c‖ = ‖d‖ := by nlinarith [norm_nonneg c, norm_nonneg d]
    have hsum_norm : ‖a + c‖ = ‖b + d‖ := by
      by_cases hb0 : b = 0
      · simpa [norm_eq_zero.mp (by simpa [hb0] using hna), hb0] using hnc
      · have hcb0 : conj b ≠ 0 := fun h0 ↦ hb0 (by simpa using congrArg conj h0)
        set μ := a * (conj b)⁻¹
        have hμ_norm : ‖μ‖ = 1 := by
          rw [norm_mul, norm_inv, RCLike.norm_conj, hna, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb0)]
        have ha_μ : a = μ * conj b := by simp [μ, mul_assoc, inv_mul_cancel₀ hcb0]
        have hc_μ : c = μ * conj d :=
          mul_left_cancel₀ hcb0 (by linear_combination -hs1_z + conj d * ha_μ)
        rw [show a + c = μ * conj (b + d) by rw [ha_μ, hc_μ, ← mul_add, ← map_add], norm_mul,
          hμ_norm, one_mul, RCLike.norm_conj]
    have hac_eq : a + c = ((2 * ‖z 0‖ ^ 2 : ℝ) : ℂ) + ((2 * ‖z 1‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
      have h0 : z 0 * conj (z 0) = ((‖z 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : z 1 * conj (z 1) = ((‖z 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp only [a, c]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination 2 * h0 + 2 * Complex.I * h1
    have hac_sq : ‖a + c‖ ^ 2 = 4 * ‖z 0‖ ^ 4 + 4 * ‖z 1‖ ^ 4 := by
      rw [← Complex.normSq_eq_norm_sq, hac_eq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hbd_le : ‖b + d‖ ≤ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
      rw [show b + d = z 0 ^ 2 + Complex.I * z 1 ^ 2 by dsimp only [b, d]; ring]
      exact (norm_add_le _ _).trans (by simp [norm_pow])
    have hbd_sq : ‖b + d‖ ^ 2 ≤ (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd_le 2
    rw [← hsum_norm, hac_sq] at hbd_sq
    have hsq0 : ‖z 0‖ = 0 := by
      have hz0_sq : ‖z 0‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg (‖z 0‖ ^ 2 - ‖z 1‖ ^ 2), sq_nonneg (‖z 0‖ ^ 2),
          sq_nonneg (‖z 1‖ ^ 2)]
      exact sq_eq_zero_iff.mp hz0_sq
    have hsq1 : ‖z 1‖ = 0 := by
      have hz1_sq : ‖z 1‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg (‖z 0‖ ^ 2 - ‖z 1‖ ^ 2), sq_nonneg (‖z 0‖ ^ 2),
          sq_nonneg (‖z 1‖ ^ 2)]
      exact sq_eq_zero_iff.mp hz1_sq
    exact ext_C2 (by simpa using norm_eq_zero.mp hsq0) (by simpa using norm_eq_zero.mp hsq1)
  have hparam : IsPolarRootParam P (s1 f) 0 1 u id := (isPolarRootParam_def _ _ _ _ _ _).mpr
    ⟨zero_lt_one, (Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn, contDiffOn_id,
      fun _ _ ↦ Or.inr (by rw [deriv_id]; exact one_ne_zero), fun τ _ ↦ hs1_curve τ⟩
  have hextr2 : IsLocalExtr (fun τ ↦ (polarFaceMap P (s2 f) (u τ) (id τ)).re) 0 := by
    rw [show (fun τ ↦ (polarFaceMap P (s2 f) (u τ) (id τ)).re) = fun _ ↦ 0 by
      funext τ; simp [hs2_curve τ]]; exact isLocalExtr_const
  have hextr3 : IsLocalExtr (fun τ ↦ (polarFaceMap P (s3 f) (u τ) (id τ)).re) 0 := by
    rw [show (fun τ ↦ (polarFaceMap P (s3 f) (u τ) (id τ)).re) = fun _ ↦ 0 by
      funext τ; simp [hs3_curve τ]]; exact isLocalExtr_const
  have hp_eq0 : mkC2 (u 0) 1 = p := by simpa using hp_eq
  exact ⟨hf0, hs0, mkC2_mem_torusC2_iff.mpr ⟨one_ne_zero, one_ne_zero⟩,
    by simpa [polarFaceMap_def, hp_eq0] using hs1_curve 0,
    by simpa [polarFaceMap_def, hp_eq0] using hs2_curve 0,
    by simpa [polarFaceMap_def, hp_eq0] using hs3_curve 0,
    hparam, hp_eq, ⟨hs2_curve 0, hextr2⟩, ⟨hs3_curve 0, hextr3⟩,
    ⟨by simpa [polarFaceMap_def, hp_eq0] using hpu_curve 0,
      by simpa [polarFaceMap_def, hp_eq0] using hpub_curve 0,
      by simpa [polarFaceMap_def, hp_eq0] using hpv_curve 0,
      by simpa [polarFaceMap_def, hp_eq0] using hpvb_curve 0⟩, hiso⟩

end Papers.arxiv_2306_02905
