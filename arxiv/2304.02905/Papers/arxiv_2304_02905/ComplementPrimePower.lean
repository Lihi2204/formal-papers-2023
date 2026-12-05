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
public import Papers.arxiv_2304_02905.BasicGraphProps
public import Papers.arxiv_2304_02905.IlicPrelims

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# $A_\alpha$-Spectrum and $A_\alpha$-Energy of the Complement of Unitary Addition Cayley Graphs

Formalizes Section 4 of `UACG.tex` (`arXiv:2304.02905`) under
standard Lean axioms, with repaired formulas and explicit counterexamples for Proposition 4.1
(`\label{prop2}`, `UACG.tex:564-612`) and Corollary 4.1 (`UACG.tex:616-619`), plus Remark 4.1
(`UACG.tex:642-644`):

- **Proposition 4.1**: `convexAdjCharpoly_uacg_compl_primePow`,
  `convexAdjSpectrum_uacg_compl_primePow`, `prop2_printed_counterexample`.
- **Corollary 4.1**: `alphaEnergy_uacg_compl_primePow`,
  `alphaEnergy_uacg_compl_primePow_of_le_low`, `alphaEnergy_uacg_compl_primePow_of_mid`,
  `alphaEnergy_uacg_compl_primePow_of_high`, `cor4_1_printed_counterexample`.
- **Remark 4.1**: `isRegularOfDegree_uacg_compl_of_even`, `convexAdjSpectrum_uacg_compl_of_even`,
  `convexAdjSpectrum_uacg_compl_of_even_adjEigenvalues`, `alphaEnergy_uacg_compl_of_even`.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2304_02905

/-! ### 1. Proposition 4.1: Exact $A_\alpha$-Spectrum of $\overline{G_{p^m}}$ -/

section PrimePowerComplSpectrum

private def primePowSigmaEquiv (p m : ℕ) [NeZero p] [NeZero (p ^ m)]
    (hp : p.Prime) (hm : 1 ≤ m) : (Σ _ : ZMod p, Fin (p ^ (m - 1))) ≃ ZMod (p ^ m) where
  toFun u := ((u.1.val + p * u.2.val : ℕ) : ZMod (p ^ m))
  invFun z := ⟨((z.val % p : ℕ) : ZMod p), ⟨z.val / p, by
    rw [Nat.div_lt_iff_lt_mul hp.pos, mul_comm, ← pow_succ', Nat.sub_add_cancel hm]
    exact ZMod.val_lt z⟩⟩
  left_inv := fun ⟨r, a⟩ ↦ by
    have hr := ZMod.val_lt r
    have hval := ZMod.val_natCast_of_lt (show r.val + p * a.val < p ^ m by
      calc r.val + p * a.val < p + p * a.val := by omega
        _ = p * (a.val + 1) := by ring
        _ ≤ p * p ^ (m - 1) := Nat.mul_le_mul_left p a.isLt
        _ = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm])
    refine Sigma.ext ?_ (heq_of_eq (Fin.ext ?_)) <;> dsimp only
    · rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, ZMod.natCast_zmod_val]
    · rw [hval, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hr, zero_add]
  right_inv z := by
    dsimp only; rw [ZMod.val_natCast_of_lt (Nat.mod_lt z.val hp.pos), Nat.mod_add_div,
      ZMod.natCast_zmod_val]

private lemma castHom_primePowSigmaEquiv {p m : ℕ} [NeZero p] [NeZero (p ^ m)]
    (hp : p.Prime) (hm : 1 ≤ m) (u : Σ _ : ZMod p, Fin (p ^ (m - 1))) :
    ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
      (primePowSigmaEquiv p m hp hm u) = u.1 := by
  change ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
    ((u.1.val + p * u.2.val : ℕ) : ZMod (p ^ m)) = u.1
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

private lemma isUnit_zmod_primePow_iff {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hm : 1 ≤ m) (z : ZMod (p ^ m)) :
    IsUnit z ↔ ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) z ≠ 0 := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  let π := ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
  refine ⟨fun hu h0 ↦ not_isUnit_zero (h0 ▸ hu.map π), fun hne ↦ ?_⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hne ?_).symm.pow_right m
  change π z = 0; conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rwa [map_natCast, ZMod.natCast_eq_zero_iff]

private lemma compl_adj_primePowSigmaEquiv_iff {p m : ℕ} [NeZero p] [NeZero (p ^ m)]
    (hp : p.Prime) (hm : 1 ≤ m) (u v : Σ _ : ZMod p, Fin (p ^ (m - 1))) :
    (unitaryAdditionCayleyGraph (p ^ m))ᶜ.Adj
        (primePowSigmaEquiv p m hp hm u) (primePowSigmaEquiv p m hp hm v) ↔
      u ≠ v ∧ v.1 = -u.1 := by
  simp only [SimpleGraph.compl_adj, unitaryAdditionCayleyGraph_adj, not_and,
    (primePowSigmaEquiv p m hp hm).injective.ne_iff]
  refine and_congr_right fun hne ↦ ?_
  rw [isUnit_zmod_primePow_iff hp hm, not_not, map_add, castHom_primePowSigmaEquiv,
    castHom_primePowSigmaEquiv, add_eq_zero_iff_eq_neg']
  exact ⟨fun h ↦ h hne, fun h _ ↦ h⟩

private lemma neg_ne_self_of_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {r : ZMod p} (hr : r ≠ 0) : -r ≠ r := fun hneg ↦ hr <|
  (isUnit_two_iff_odd.mpr (hp.odd_of_ne_two (by omega))).mul_right_eq_zero.mp <| by
    calc (2 : ZMod p) * r = r + r := two_mul r
      _ = -r + r := congrArg (· + r) hneg.symm
      _ = 0 := neg_add_cancel r

private lemma sub_totient_primePow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    p ^ m = p ^ (m - 1) * p ∧ p ^ m - (p ^ m).totient = p ^ (m - 1) := by
  have h : p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hm]
  exact ⟨h, by rw [Nat.totient_prime_pow hp hm, h, ← Nat.mul_sub_left_distrib,
    show p - (p - 1) = 1 by have := hp.pos; omega, mul_one]⟩

private lemma degree_uacg_compl_primePow {p m : ℕ} [NeZero p] [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (u : Σ _ : ZMod p, Fin (p ^ (m - 1))) :
    ((unitaryAdditionCayleyGraph (p ^ m))ᶜ.degree (primePowSigmaEquiv p m hp hm u) : ℝ) =
      if u.1 = 0 then (p ^ (m - 1) : ℝ) - 1 else (p ^ (m - 1) : ℝ) := by
  have hpm_neven : ¬ Even (p ^ m) := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega)).pow
  have hpm_ge3 : 3 ≤ p ^ m := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hm)
  have hK_pos : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp.pos
  obtain ⟨_, hsub⟩ := sub_totient_primePow hp hm
  have hnu : ¬ IsUnit (primePowSigmaEquiv p m hp hm u) ↔ u.1 = 0 := by
    rw [isUnit_zmod_primePow_iff hp hm, not_not, castHom_primePowSigmaEquiv]
  rw [degree_uacg_compl (by omega)]
  by_cases hu : u.1 = 0
  · simp [hpm_neven, hnu.mpr hu, hu, show p ^ m - 1 - (p ^ m).totient = p ^ (m - 1) - 1 by omega,
      Nat.cast_sub hK_pos]
  · simp [hpm_neven, mt hnu.mp hu, hu, hsub]

private lemma mulVec_reindex_uacg_compl {p m : ℕ} [NeZero p] [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (α : ℝ)
    (x : (Σ _ : ZMod p, Fin (p ^ (m - 1))) → ℝ) (r : ZMod p) (a : Fin (p ^ (m - 1))) :
    (Matrix.reindex (primePowSigmaEquiv p m hp hm).symm (primePowSigmaEquiv p m hp hm).symm
        ((unitaryAdditionCayleyGraph (p ^ m))ᶜ.convexAdjMatrix α) *ᵥ x) ⟨r, a⟩ =
      (if r = 0 then α * (p ^ (m - 1) : ℝ) - 1 else α * (p ^ (m - 1) : ℝ)) * x ⟨r, a⟩ +
        (1 - α) * ∑ b : Fin (p ^ (m - 1)), x ⟨-r, b⟩ := by
  let e := primePowSigmaEquiv p m hp hm
  let G := (unitaryAdditionCayleyGraph (p ^ m))ᶜ
  let M := Matrix.reindex e.symm e.symm (G.convexAdjMatrix α)
  let d : ℝ := if r = 0 then α * (p ^ (m - 1) : ℝ) - 1 else α * (p ^ (m - 1) : ℝ)
  have hentry (s : ZMod p) (b : Fin (p ^ (m - 1))) : M ⟨r, a⟩ ⟨s, b⟩ =
      (if s = r ∧ b = a then d else 0) + (if s = -r then 1 - α else 0) := by
    change G.convexAdjMatrix α (e ⟨r, a⟩) (e ⟨s, b⟩) = _
    by_cases h : (⟨r, a⟩ : Σ _ : ZMod p, Fin (p ^ (m - 1))) = ⟨s, b⟩
    · obtain ⟨hsr, hba⟩ := Sigma.mk.inj h; subst hsr; obtain rfl := eq_of_heq hba
      rw [SimpleGraph.convexAdjMatrix_apply_self, degree_uacg_compl_primePow hp hp3 hm]
      by_cases hr : r = 0
      · subst hr; simp [d]; ring
      · simp [d, hr, (neg_ne_self_of_odd_prime hp hp3 hr).symm]
    · have hne : e ⟨r, a⟩ ≠ e ⟨s, b⟩ := e.injective.ne h
      have hnot : ¬ (s = r ∧ b = a) := fun ⟨h1, h2⟩ ↦ h (by subst h1 h2; rfl)
      have hadj : G.Adj (e ⟨r, a⟩) (e ⟨s, b⟩) ↔ s = -r := by
        simpa [G, e, h] using compl_adj_primePowSigmaEquiv_iff hp hm ⟨r, a⟩ ⟨s, b⟩
      dsimp only [G] at hadj ⊢; rw [SimpleGraph.convexAdjMatrix_apply_ne _ α hne]
      by_cases hneg : s = -r
      · simp only [eq_true (hadj.mpr hneg), eq_false hnot, eq_true hneg, ↓reduceIte, zero_add]
      · simp only [eq_false (mt hadj.mp hneg), eq_false hnot, eq_false hneg, ↓reduceIte, add_zero]
  change (M *ᵥ x) ⟨r, a⟩ = d * x ⟨r, a⟩ + (1 - α) * ∑ b : Fin (p ^ (m - 1)), x ⟨-r, b⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  simp_rw [hentry, add_mul, Finset.sum_add_distrib]
  rw [show ∑ s : ZMod p, ∑ b : Fin (p ^ (m - 1)),
        (if s = r ∧ b = a then d else 0) * x ⟨s, b⟩ = d * x ⟨r, a⟩ by
      rw [Finset.sum_eq_single r (fun s _ hs ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hs])
          (fun h ↦ absurd (Finset.mem_univ r) h),
        Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ a) h),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h],
    show ∑ s : ZMod p, ∑ b : Fin (p ^ (m - 1)),
        (if s = -r then 1 - α else 0) * x ⟨s, b⟩ = (1 - α) * ∑ b : Fin (p ^ (m - 1)), x ⟨-r, b⟩ by
      rw [Finset.sum_eq_single (-r) (fun s _ hs ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hs])
          (fun h ↦ absurd (Finset.mem_univ (-r)) h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]]

private def signedZeroSubmodule (p : ℕ) (sgn : ℝ) : Submodule ℝ (ZMod p → ℝ) where
  carrier := {y | y 0 = 0 ∧ ∀ r : ZMod p, y (-r) = sgn * y r}
  zero_mem' := ⟨rfl, fun _ ↦ by simp⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], fun r ↦ by simp [hx.2 r, hy.2 r, mul_add]⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], fun r ↦ by simp [hx.2 r, mul_left_comm]⟩

private def oddZModSignedEquiv (p : ℕ) [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (sgn : ℝ) (hsgn : sgn * sgn = 1) :
    (Fin ((p - 1) / 2) → ℝ) ≃ₗ[ℝ] signedZeroSubmodule p sgn :=
  have hhalf : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
  { toFun := fun f ↦
      ⟨fun r ↦ if h0 : r = 0 then 0 else if h : r.val ≤ (p - 1) / 2 then
          f ⟨r.val - 1, by
            have hr0 : r.val ≠ 0 := fun hz ↦ h0 (ZMod.val_injective p (by simpa using hz))
            omega⟩
        else sgn * f ⟨p - r.val - 1, by have hrlt := ZMod.val_lt r; omega⟩,
        ⟨by simp, fun r ↦ by
          by_cases hr : r = 0
          · subst hr; simp
          · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
            have hr0 : 0 < r.val := Nat.pos_of_ne_zero fun hz ↦
              hr (ZMod.val_injective p (by simpa using hz))
            have hrlt := ZMod.val_lt r
            have hnval : (-r).val = p - r.val := by
              rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
            by_cases hle : r.val ≤ (p - 1) / 2
            · simp only [hr, hnr, hle, show ¬ (-r).val ≤ (p - 1) / 2 by omega, ↓reduceDIte]
              exact congrArg (sgn * f ·) (Fin.ext (by dsimp only; omega))
            · simp only [hr, hnr, hle, show (-r).val ≤ (p - 1) / 2 by omega, ↓reduceDIte]
              rw [← mul_assoc, hsgn, one_mul]
              exact congrArg f (Fin.ext (by dsimp only; omega))⟩⟩
    invFun := fun y k ↦ y.1 ((k.1 + 1 : ℕ) : ZMod p)
    map_add' := fun _ _ ↦ Subtype.ext <| funext fun r ↦ by
      by_cases h0 : r = 0 <;> [simp [h0];
        (by_cases hle : r.val ≤ (p - 1) / 2 <;> simp [h0, hle, mul_add])]
    map_smul' := fun _ _ ↦ Subtype.ext <| funext fun r ↦ by
      by_cases h0 : r = 0 <;> [simp [h0];
        (by_cases hle : r.val ≤ (p - 1) / 2 <;> simp [h0, hle, mul_left_comm])]
    left_inv := fun f ↦ funext fun k ↦ by
      have hval : (((k.1 + 1 : ℕ) : ZMod p)).val = k.1 + 1 := ZMod.val_natCast_of_lt (by omega)
      have hne : (((k.1 + 1 : ℕ) : ZMod p)) ≠ 0 := fun h0 ↦ by
        have := congrArg ZMod.val h0; rw [hval, ZMod.val_zero] at this; omega
      simp only [hne, show (((k.1 + 1 : ℕ) : ZMod p)).val ≤ (p - 1) / 2 by omega, ↓reduceDIte]
      exact congrArg f (Fin.ext (by dsimp only; omega))
    right_inv := fun y ↦ Subtype.ext <| funext fun r ↦ by
      by_cases hr : r = 0
      · subst hr; simp [y.2.1]
      · have hr0 : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦
          hr (ZMod.val_injective p (by simpa using h0))
        have hrlt := ZMod.val_lt r
        by_cases hle : r.val ≤ (p - 1) / 2
        · simp only [hr, hle, ↓reduceDIte]
          rw [show ((r.val - 1 + 1 : ℕ) : ZMod p) = r by
            rw [Nat.sub_add_cancel hr0, ZMod.natCast_zmod_val]]
        · simp only [hr, hle, ↓reduceDIte]
          rw [show ((p - r.val - 1 + 1 : ℕ) : ZMod p) = -r by
              rw [Nat.sub_add_cancel (by omega : 1 ≤ p - r.val), Nat.cast_sub hrlt.le,
                ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub],
            y.2.2 r, ← mul_assoc, hsgn, one_mul] }

private def complQuotientEnd (p K : ℕ) (α : ℝ) : Module.End ℝ (ZMod p → ℝ) where
  toFun y r := if r = 0 then ((K : ℝ) - 1) * y 0
    else α * (K : ℝ) * y r + (1 - α) * (K : ℝ) * y (-r)
  map_add' _ _ := funext fun r ↦ by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun r ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma charpoly_complQuotientEnd {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (K : ℕ) (α : ℝ) :
    (complQuotientEnd p K α).charpoly =
      (Polynomial.X - Polynomial.C ((2 * α - 1) * (K : ℝ))) ^ ((p - 1) / 2) *
        (Polynomial.X - Polynomial.C ((K : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (K : ℝ)) ^ ((p - 1) / 2) := by
  let Q := complQuotientEnd p K α; let e₀ : ZMod p → ℝ := Pi.single 0 1
  let ep := oddZModSignedEquiv p hp hp3 1 (by norm_num)
  let em := oddZModSignedEquiv p hp hp3 (-1) (by norm_num)
  let projP (y : ZMod p → ℝ) : signedZeroSubmodule p 1 :=
    ⟨fun r ↦ if r = 0 then 0 else (y r + y (-r)) / 2,
      ⟨by simp, fun r ↦ by by_cases hr : r = 0 <;> simp [hr, add_comm]⟩⟩
  let projM (y : ZMod p → ℝ) : signedZeroSubmodule p (-1) :=
    ⟨fun r ↦ if r = 0 then 0 else (y r - y (-r)) / 2,
      ⟨by simp, fun r ↦ by by_cases hr : r = 0 <;> simp [hr]; ring⟩⟩
  let eQ : (ℝ × (Fin ((p - 1) / 2) → ℝ) × (Fin ((p - 1) / 2) → ℝ)) ≃ₗ[ℝ] (ZMod p → ℝ) :=
    { toFun := fun w ↦ w.1 • e₀ + (ep w.2.1).1 + (em w.2.2).1
      invFun := fun y ↦ (y 0, ep.symm (projP y), em.symm (projM y))
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_smul, smul_add]
      left_inv := fun ⟨c, fp, fm⟩ ↦ by
        refine Prod.ext (by simp [e₀, (ep fp).2.1, (em fm).2.1]) (Prod.ext ?_ ?_) <;> dsimp only
        · rw [show projP (c • e₀ + (ep fp).1 + (em fm).1) = ep fp from
            Subtype.ext <| funext fun r ↦ by
              by_cases hr : r = 0
              · subst hr; simp [projP, (ep fp).2.1]
              · simp [projP, hr, e₀, neg_ne_zero.mpr hr, (ep fp).2.2 r, (em fm).2.2 r]; ring,
            ep.symm_apply_apply]
        · rw [show projM (c • e₀ + (ep fp).1 + (em fm).1) = em fm from
            Subtype.ext <| funext fun r ↦ by
              by_cases hr : r = 0
              · subst hr; simp [projM, (em fm).2.1]
              · simp [projM, hr, e₀, neg_ne_zero.mpr hr, (ep fp).2.2 r, (em fm).2.2 r],
            em.symm_apply_apply]
      right_inv := fun y ↦ funext fun r ↦ by
        dsimp only; rw [ep.apply_symm_apply, em.apply_symm_apply]
        by_cases hr : r = 0
        · subst hr; simp [projP, projM, e₀]
        · simp [projP, projM, hr, e₀]; ring }
  let M_end : Module.End ℝ (ℝ × (Fin ((p - 1) / 2) → ℝ) × (Fin ((p - 1) / 2) → ℝ)) :=
    (((K : ℝ) - 1) • (1 : Module.End ℝ _)).prodMap
      (((K : ℝ) • (1 : Module.End ℝ _)).prodMap
        (((2 * α - 1) * (K : ℝ)) • (1 : Module.End ℝ _)))
  have hconj : eQ.conj M_end = Q := by
    refine LinearMap.ext fun y ↦ ?_
    rcases h : eQ.symm y with ⟨c, fp, fm⟩
    have hy : y = eQ (c, fp, fm) := by rw [← h, eQ.apply_symm_apply]
    change eQ (M_end (eQ.symm y)) = Q y; rw [hy, eQ.symm_apply_apply]
    have hM_app : M_end (c, fp, fm) =
        (((K : ℝ) - 1) * c, (K : ℝ) • fp, ((2 * α - 1) * (K : ℝ)) • fm) := rfl
    rw [hM_app]; ext r
    change ((((K : ℝ) - 1) * c) • e₀ + (ep ((K : ℝ) • fp)).1 +
        (em (((2 * α - 1) * (K : ℝ)) • fm)).1) r = _
    by_cases hr : r = 0
    · subst hr; simp [eQ, Q, complQuotientEnd, e₀, (ep fp).2.1, (em fm).2.1]
    · simp [eQ, Q, complQuotientEnd, hr, neg_ne_zero.mpr hr, e₀, (ep fp).2.2 r, (em fm).2.2 r]
      ring
  rw [show complQuotientEnd p K α = Q from rfl, ← hconj, LinearMap.charpoly_eq_of_conj]
  simp only [M_end, LinearMap.charpoly_prodMap, LinearMap.charpoly_smul_one, Module.finrank_self,
    pow_one, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; ring

/-- **Proposition 4.1 (repaired)**: for an odd prime `p ≥ 3`, `m ≥ 1`, and any `α : ℝ`, the
$A_\alpha$-characteristic polynomial of `(unitaryAdditionCayleyGraph (p ^ m))ᶜ` factors into five
linear-power factors (correcting the printed `-p^(m-1)` root to `(2 * α - 1) * p^(m-1)`). -/
theorem convexAdjCharpoly_uacg_compl_primePow {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (α : ℝ) :
    ((unitaryAdditionCayleyGraph (p ^ m))ᶜ).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C ((2 * α - 1) * (p ^ (m - 1) : ℝ))) ^ ((p - 1) / 2) *
        (Polynomial.X - Polynomial.C (α * (p ^ (m - 1) : ℝ) - 1)) ^ (p ^ (m - 1) - 1) *
        (Polynomial.X - Polynomial.C (α * (p ^ (m - 1) : ℝ))) ^ ((p - 1) * (p ^ (m - 1) - 1)) *
        (Polynomial.X - Polynomial.C ((p ^ (m - 1) : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (p ^ (m - 1) : ℝ)) ^ ((p - 1) / 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let K : ℕ := p ^ (m - 1)
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ hp.pos
  have hK_R : (K : ℝ) = (p ^ (m - 1) : ℝ) := Nat.cast_pow p (m - 1)
  let e := primePowSigmaEquiv p m hp hm
  let M : Matrix (Σ _ : ZMod p, Fin K) (Σ _ : ZMod p, Fin K) ℝ :=
    Matrix.reindex e.symm e.symm ((unitaryAdditionCayleyGraph (p ^ m))ᶜ.convexAdjMatrix α)
  let d (r : ZMod p) : ℝ := if r = 0 then α * (K : ℝ) - 1 else α * (K : ℝ)
  have hM_cp : ((unitaryAdditionCayleyGraph (p ^ m))ᶜ).convexAdjCharpoly α = M.charpoly := by
    rw [SimpleGraph.convexAdjCharpoly_def, Matrix.charpoly_reindex]
  have hp_pos : ∀ _ : ZMod p, 1 ≤ K := fun _ ↦ hK_pos
  have hConstInv : ∀ x ∈ Matrix.blockConstSubspace (fun _ : ZMod p ↦ K),
      M.mulVecLin x ∈ Matrix.blockConstSubspace (fun _ : ZMod p ↦ K) := fun x hx r a a' ↦ by
    dsimp only [M, Matrix.mulVecLin_apply]
    rw [mulVec_reindex_uacg_compl hp hp3 hm α x r a,
      mulVec_reindex_uacg_compl hp hp3 hm α x r a', hx r a a']
  have hZeroInv : ∀ x ∈ Matrix.blockZeroSumSubspace (fun _ : ZMod p ↦ K),
      M.mulVecLin x ∈ Matrix.blockZeroSumSubspace (fun _ : ZMod p ↦ K) := fun x hx r ↦ by
    have hcongr : ∑ a : Fin K, (M *ᵥ x) ⟨r, a⟩ = ∑ a : Fin K, d r * x ⟨r, a⟩ :=
      Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [M, d]; rw [mulVec_reindex_uacg_compl hp hp3 hm α x r a, hx (-r), hK_R]; ring
    rw [Matrix.mulVecLin_apply, hcongr, ← Finset.mul_sum, hx r, mul_zero]
  have hfactor : M.charpoly =
      (M.mulVecLin.restrict hConstInv).charpoly * (M.mulVecLin.restrict hZeroInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace _ hp_pos) hConstInv hZeroInv
  let Q := complQuotientEnd p K α
  have hConstCharpoly : (M.mulVecLin.restrict hConstInv).charpoly = Q.charpoly := by
    have hconj :
        (Matrix.blockConstEquiv (fun _ ↦ K) hp_pos).conj Q = M.mulVecLin.restrict hConstInv := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨r, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.blockConstEquiv_apply, Matrix.mulVecLin_apply, LinearMap.restrict_apply]
      dsimp only [M]; rw [mulVec_reindex_uacg_compl hp hp3 hm α x.1 r a, ← hK_R]
      have hsum : ∑ b : Fin K, x.1 ⟨-r, b⟩ = (K : ℝ) * x.1 ⟨-r, ⟨0, hK_pos⟩⟩ := by
        rw [Finset.sum_congr rfl fun b _ ↦ x.2 (-r) b ⟨0, hK_pos⟩, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, x.2 r a ⟨0, hK_pos⟩]
      by_cases hr : r = 0
      · subst hr; simp [Q, complQuotientEnd, Matrix.blockConstEquiv_symm_apply]; ring
      · simp [Q, complQuotientEnd, hr, Matrix.blockConstEquiv_symm_apply]; ring
    rw [← hconj, LinearMap.charpoly_eq_of_conj]
  let DZero : Matrix (Σ _ : ZMod p, Fin (K - 1)) (Σ _ : ZMod p, Fin (K - 1)) ℝ :=
    Matrix.diagonal fun u ↦ d u.1
  have hZeroCharpoly : (M.mulVecLin.restrict hZeroInv).charpoly =
      (Polynomial.X - Polynomial.C (α * (K : ℝ) - 1)) ^ (K - 1) *
        (Polynomial.X - Polynomial.C (α * (K : ℝ))) ^ ((p - 1) * (K - 1)) := by
    have hconj : (Matrix.blockZeroSumEquiv (fun _ ↦ K) hp_pos).conj DZero.mulVecLin =
        M.mulVecLin.restrict hZeroInv := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨r, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply]
      dsimp only [M]
      rw [mulVec_reindex_uacg_compl hp hp3 hm α x.1 r a, x.2 (-r), mul_zero, add_zero, ← hK_R]
      by_cases ha : a.1 = 0
      · rw [show a = ⟨0, hK_pos⟩ from Fin.ext ha, Matrix.blockZeroSumEquiv_apply_zero]
        have hsum := x.2 r
        rw [← (finCongr (Nat.sub_add_cancel hK_pos)).sum_comp, Fin.sum_univ_succ] at hsum
        change x.1 ⟨r, ⟨0, hK_pos⟩⟩ +
          ∑ k : Fin (K - 1), x.1 ⟨r, ⟨k.1 + 1, by have := k.2; omega⟩⟩ = 0 at hsum
        simp_rw [DZero, Matrix.mulVec_diagonal, Matrix.blockZeroSumEquiv_symm_apply]
        rw [← Finset.mul_sum, ← mul_neg,
          show -(∑ k : Fin (K - 1), x.1 ⟨r, ⟨k.1 + 1, by have := k.2; omega⟩⟩) =
            x.1 ⟨r, ⟨0, hK_pos⟩⟩ by linarith]
      · rw [Matrix.blockZeroSumEquiv_apply_of_ne_zero _ hp_pos _ r ha]
        simp only [DZero, Matrix.mulVec_diagonal, Matrix.blockZeroSumEquiv_symm_apply, d]
        rw [show (⟨a.1 - 1 + 1, by have := a.2; omega⟩ : Fin K) = a from
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha))]
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_diagonal, Fintype.prod_sigma]
    dsimp only; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
      show ∏ r ∈ Finset.univ.erase (0 : ZMod p), (Polynomial.X - Polynomial.C (d r)) ^ (K - 1) =
        (Polynomial.X - Polynomial.C (α * (K : ℝ))) ^ ((p - 1) * (K - 1)) by
      rw [Finset.prod_congr rfl fun r hr ↦
          show (Polynomial.X - Polynomial.C (d r)) ^ (K - 1) =
              (Polynomial.X - Polynomial.C (α * (K : ℝ))) ^ (K - 1) by
            simp only [d, (Finset.mem_erase.mp hr).1, ↓reduceIte],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
        Finset.card_univ, ZMod.card, ← pow_mul, mul_comm (K - 1) (p - 1)]]
    simp only [d, ↓reduceIte]
  rw [hM_cp, hfactor, hConstCharpoly, hZeroCharpoly, charpoly_complQuotientEnd hp hp3 K α, hK_R]
  ring

/-- **Proposition 4.1 (repaired spectrum)**: exact $A_\alpha$-spectrum multiset of
`(unitaryAdditionCayleyGraph (p ^ m))ᶜ` for an odd prime `p ≥ 3`, `m ≥ 1`, and `α : ℝ`. -/
theorem convexAdjSpectrum_uacg_compl_primePow {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (α : ℝ) :
    ((unitaryAdditionCayleyGraph (p ^ m))ᶜ).convexAdjSpectrum α =
      Multiset.replicate ((p - 1) / 2) ((2 * α - 1) * (p ^ (m - 1) : ℝ)) +
        Multiset.replicate (p ^ (m - 1) - 1) (α * (p ^ (m - 1) : ℝ) - 1) +
        Multiset.replicate ((p - 1) * (p ^ (m - 1) - 1)) (α * (p ^ (m - 1) : ℝ)) +
        {(p ^ (m - 1) : ℝ) - 1} +
        Multiset.replicate ((p - 1) / 2) (p ^ (m - 1) : ℝ) := by
  have hm1 : ∀ (c : ℝ) (k : ℕ), ((Polynomial.X - Polynomial.C c) ^ k).Monic := fun c k ↦
    (Polynomial.monic_X_sub_C c).pow k
  rw [SimpleGraph.convexAdjSpectrum_def, convexAdjCharpoly_uacg_compl_primePow hp hp3 hm α,
    Polynomial.roots_mul (((((hm1 _ _).mul (hm1 _ _)).mul (hm1 _ _)).mul
      (Polynomial.monic_X_sub_C _)).mul (hm1 _ _)).ne_zero,
    Polynomial.roots_mul ((((hm1 _ _).mul (hm1 _ _)).mul (hm1 _ _)).mul
      (Polynomial.monic_X_sub_C _)).ne_zero,
    Polynomial.roots_mul (((hm1 _ _).mul (hm1 _ _)).mul (hm1 _ _)).ne_zero,
    Polynomial.roots_mul ((hm1 _ _).mul (hm1 _ _)).ne_zero]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- Counterexample to the printed Proposition 4.1: at `p = 3`, `m = 1`, `α = 1 / 2`, the printed
value `-(3 ^ (1 - 1) : ℝ) = -1` is not in `((unitaryAdditionCayleyGraph 3)ᶜ).convexAdjSpectrum
(1 / 2)`, whereas the repaired eigenvalue `(2 * (1 / 2) - 1) * (3 ^ (1 - 1) : ℝ) = 0` is. -/
theorem prop2_printed_counterexample :
    -((3 ^ (1 - 1) : ℝ)) ∉ ((unitaryAdditionCayleyGraph 3)ᶜ).convexAdjSpectrum (1 / 2) ∧
      ((2 * (1 / 2 : ℝ) - 1) * (3 ^ (1 - 1) : ℝ)) ∈
        ((unitaryAdditionCayleyGraph 3)ᶜ).convexAdjSpectrum (1 / 2) := by
  have hspec := convexAdjSpectrum_uacg_compl_primePow (p := 3) (m := 1)
    (by decide) (by decide) (by decide) (1 / 2)
  norm_num at hspec
  rw [(show (unitaryAdditionCayleyGraph 3)ᶜ ≃g (unitaryAdditionCayleyGraph (3 ^ 1))ᶜ from
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩).convexAdjSpectrum_eq (1 / 2), hspec]
  exact ⟨fun hmem ↦ by simp at hmem; norm_num at hmem, by norm_num⟩

end PrimePowerComplSpectrum

/-! ### 2. Corollary 4.1: Repaired $A_\alpha$-Energy of $\overline{G_{p^m}}$ -/

section PrimePowerComplEnergy

private lemma primePow_real_bounds {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    (0 : ℝ) < p ∧ (3 : ℝ) ≤ p ∧ (p : ℝ) ≤ p ^ m :=
  ⟨by exact_mod_cast hp.pos, by exact_mod_cast hp3,
    by exact_mod_cast Nat.le_self_pow (by omega) p⟩

/-- **Corollary 4.1 (repaired unified formula)**: for an odd prime `p ≥ 3`, `m ≥ 1`, and
`α ∈ [0, 1)`, exact $A_\alpha$-energy of `(unitaryAdditionCayleyGraph (p ^ m))ᶜ`. -/
theorem alphaEnergy_uacg_compl_primePow {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α =
      ((p ^ (m + 1) : ℝ) + (p ^ m : ℝ) - 2 * (p : ℝ) +
        α * (-(p ^ (m + 1) : ℝ) + 3 * (p ^ m : ℝ) - 4 * (p ^ (m - 1) : ℝ) - (p : ℝ) + 3)) /
          (2 * (p : ℝ)) +
      (((p : ℝ) - 1) / 2) * |((α - 1) * (p ^ m : ℝ) + α) / (p : ℝ)| +
      |((1 - α) * (p ^ m : ℝ) - (p : ℝ) + α) / (p : ℝ)| := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hK_pos : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp.pos
  obtain ⟨hpm_eq, hsub⟩ := sub_totient_primePow hp hm
  have hedge : 2 * ((unitaryAdditionCayleyGraph (p ^ m))ᶜ.edgeFinset.card : ℝ) =
      ((p ^ m : ℝ) - 1) * (p ^ (m - 1) : ℝ) := by
    have hR : 2 * ((unitaryAdditionCayleyGraph (p ^ m))ᶜ.edgeFinset.card : ℝ) =
        ((p ^ m - 1 : ℕ) : ℝ) * (p ^ (m - 1) : ℝ) := by
      have h := two_mul_card_edgeFinset_uacg_compl
        (le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hm)) hp_odd.pow
      rw [hsub] at h; exact_mod_cast h
    rwa [Nat.cast_sub (by omega : 1 ≤ p ^ m), Nat.cast_pow, Nat.cast_one] at hR
  obtain ⟨hp_pos, hp3_R, _⟩ := primePow_real_bounds hp hp3 hm
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hpm_R : (p ^ m : ℝ) = (p : ℝ) * (p ^ (m - 1) : ℝ) := by
    exact_mod_cast hpm_eq.trans (mul_comm _ _)
  have hpm1_R : (p ^ (m + 1) : ℝ) = (p : ℝ) ^ 2 * (p ^ (m - 1) : ℝ) := by
    exact_mod_cast (by rw [← pow_add, show 2 + (m - 1) = m + 1 by omega] :
      p ^ (m + 1) = p ^ 2 * p ^ (m - 1))
  have hshift : 2 * α * ((unitaryAdditionCayleyGraph (p ^ m))ᶜ.edgeFinset.card : ℝ) /
      (Fintype.card (ZMod (p ^ m)) : ℝ) = α * ((p ^ m : ℝ) - 1) / (p : ℝ) := by
    rw [ZMod.card, Nat.cast_pow, mul_right_comm 2 α _, hedge, hpm_R]; field_simp
  have hhalf_R : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
    obtain ⟨k, hk⟩ := hp_odd; have h2 : (p : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    rw [show (p - 1) / 2 = k by omega, h2]; ring
  let sh : ℝ := α * ((p ^ m : ℝ) - 1) / (p : ℝ)
  have ⟨hα0, hα1⟩ := hα; have h1m : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have h1_eq : (2 * α - 1) * (p ^ (m - 1) : ℝ) - sh = ((α - 1) * (p ^ m : ℝ) + α) / (p : ℝ) :=
    by dsimp [sh]; rw [hpm_R]; field_simp; ring
  have h2_abs : |α * (p ^ (m - 1) : ℝ) - 1 - sh| = ((p : ℝ) - α) / (p : ℝ) := by
    rw [show α * (p ^ (m - 1) : ℝ) - 1 - sh = (α - (p : ℝ)) / (p : ℝ) by
        dsimp [sh]; rw [hpm_R]; field_simp; ring,
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp_pos.le)]; ring
  have h3_abs : |α * (p ^ (m - 1) : ℝ) - sh| = α / (p : ℝ) := by
    rw [show α * (p ^ (m - 1) : ℝ) - sh = α / (p : ℝ) by dsimp [sh]; rw [hpm_R]; field_simp; ring,
      abs_of_nonneg (div_nonneg hα0 hp_pos.le)]
  have h4_eq : (p ^ (m - 1) : ℝ) - 1 - sh = ((1 - α) * (p ^ m : ℝ) - (p : ℝ) + α) / (p : ℝ) :=
    by dsimp [sh]; rw [hpm_R]; field_simp; ring
  have h5_abs : |(p ^ (m - 1) : ℝ) - sh| = ((1 - α) * (p ^ m : ℝ) + α) / (p : ℝ) := by
    rw [show (p ^ (m - 1) : ℝ) - sh = ((1 - α) * (p ^ m : ℝ) + α) / (p : ℝ) by
        dsimp [sh]; rw [hpm_R]; field_simp; ring,
      abs_of_nonneg (div_nonneg (by positivity) hp_pos.le)]
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, hshift,
    convexAdjSpectrum_uacg_compl_primePow hp hp3 hm α]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_mul]
  change (((p - 1) / 2 : ℕ) : ℝ) * |(2 * α - 1) * (p ^ (m - 1) : ℝ) - sh| +
      ((p ^ (m - 1) - 1 : ℕ) : ℝ) * |α * (p ^ (m - 1) : ℝ) - 1 - sh| +
      ((p - 1 : ℕ) : ℝ) * ((p ^ (m - 1) - 1 : ℕ) : ℝ) * |α * (p ^ (m - 1) : ℝ) - sh| +
      |(p ^ (m - 1) : ℝ) - 1 - sh| + (((p - 1) / 2 : ℕ) : ℝ) * |(p ^ (m - 1) : ℝ) - sh| = _
  rw [hhalf_R, Nat.cast_sub hK_pos, Nat.cast_pow, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one, h1_eq, h2_abs, h3_abs, h4_eq, h5_abs, hpm1_R, hpm_R]
  field_simp; ring

/-- **Corollary 4.1 (low regime)**: for `α ∈ [0, (p^m - p) / (p^m - 1)]`, closed-form
$A_\alpha$-energy of `(unitaryAdditionCayleyGraph (p ^ m))ᶜ`. -/
theorem alphaEnergy_uacg_compl_primePow_of_le_low {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hlow : α ≤ ((p ^ m : ℝ) - (p : ℝ)) / ((p ^ m : ℝ) - 1)) :
    alphaEnergy ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α =
      ((p ^ (m + 1) : ℝ) + (p ^ m : ℝ) - 2 * (p : ℝ) +
        α * (-(p ^ (m + 1) : ℝ) + (p ^ m : ℝ) - 2 * (p ^ (m - 1) : ℝ) - (p : ℝ) + 3)) /
          (p : ℝ) := by
  obtain ⟨hp_pos, hp3_R, hpm_ge⟩ := primePow_real_bounds hp hp3 hm
  have hmul := (le_div_iff₀ (by linarith : (0 : ℝ) < (p ^ m : ℝ) - 1)).mp hlow
  rw [alphaEnergy_uacg_compl_primePow hp hp3 hm hα,
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hp_pos.le),
    abs_of_nonneg (div_nonneg (by linarith) hp_pos.le)]; ring

/-- **Corollary 4.1 (middle regime)**: for `(p^m - p) / (p^m - 1) ≤ α ≤ p^m / (p^m + 1)`,
closed-form $A_\alpha$-energy of `(unitaryAdditionCayleyGraph (p ^ m))ᶜ`. -/
theorem alphaEnergy_uacg_compl_primePow_of_mid {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hmid1 : ((p ^ m : ℝ) - (p : ℝ)) / ((p ^ m : ℝ) - 1) ≤ α)
    (hmid2 : α ≤ (p ^ m : ℝ) / ((p ^ m : ℝ) + 1)) :
    alphaEnergy ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α =
      ((p ^ (m + 1) : ℝ) - (p ^ m : ℝ) +
        α * (-(p ^ (m + 1) : ℝ) + 3 * (p ^ m : ℝ) - 2 * (p ^ (m - 1) : ℝ) - (p : ℝ) + 1)) /
          (p : ℝ) := by
  obtain ⟨hp_pos, hp3_R, hpm_ge⟩ := primePow_real_bounds hp hp3 hm
  have hmul1 := (div_le_iff₀ (by linarith : (0 : ℝ) < (p ^ m : ℝ) - 1)).mp hmid1
  have hmul2 := (le_div_iff₀ (by linarith : (0 : ℝ) < (p ^ m : ℝ) + 1)).mp hmid2
  rw [alphaEnergy_uacg_compl_primePow hp hp3 hm hα,
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp_pos.le),
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp_pos.le)]; ring

/-- **Corollary 4.1 (high regime)**: for `p^m / (p^m + 1) ≤ α < 1`, closed-form $A_\alpha$-energy
of `(unitaryAdditionCayleyGraph (p ^ m))ᶜ`. -/
theorem alphaEnergy_uacg_compl_primePow_of_high {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hhigh : (p ^ m : ℝ) / ((p ^ m : ℝ) + 1) ≤ α) :
    alphaEnergy ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α =
      2 * α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)) / (p : ℝ) := by
  obtain ⟨hp_pos, hp3_R, hpm_ge⟩ := primePow_real_bounds hp hp3 hm
  have hmul := (div_le_iff₀ (by linarith : (0 : ℝ) < (p ^ m : ℝ) + 1)).mp hhigh
  rw [alphaEnergy_uacg_compl_primePow hp hp3 hm hα,
    abs_of_nonneg (div_nonneg (by linarith) hp_pos.le),
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hp_pos.le)]; ring

/-- Counterexample to the printed Corollary 4.1: at `p = 3`, `m = 1`, `α = 1 / 2`, the true
$A_\alpha$-energy of `(unitaryAdditionCayleyGraph 3)ᶜ` is `4 / 3`, whereas the printed formula
evaluates to `7 / 3 ≠ 4 / 3`. -/
theorem cor4_1_printed_counterexample :
    alphaEnergy ((unitaryAdditionCayleyGraph 3)ᶜ) (1 / 2) = 4 / 3 ∧
      (((3 ^ (1 + 1) : ℝ) - (3 : ℝ) +
          (1 / 2 : ℝ) * (2 - (3 : ℝ) - 2 * (3 ^ (1 - 1) : ℝ) + (3 ^ 1 : ℝ))) / (3 : ℝ) +
        |((3 ^ 1 : ℝ) - (3 : ℝ) - (1 / 2 : ℝ) * (3 ^ 1 : ℝ) + (1 / 2 : ℝ)) / (3 : ℝ)|) =
          7 / 3 ∧
      alphaEnergy ((unitaryAdditionCayleyGraph 3)ᶜ) (1 / 2) ≠
        (((3 ^ (1 + 1) : ℝ) - (3 : ℝ) +
            (1 / 2 : ℝ) * (2 - (3 : ℝ) - 2 * (3 ^ (1 - 1) : ℝ) + (3 ^ 1 : ℝ))) / (3 : ℝ) +
          |((3 ^ 1 : ℝ) - (3 : ℝ) - (1 / 2 : ℝ) * (3 ^ 1 : ℝ) + (1 / 2 : ℝ)) / (3 : ℝ)|) := by
  have htrue : alphaEnergy ((unitaryAdditionCayleyGraph 3)ᶜ) (1 / 2) = 4 / 3 := by
    rw [iso_alphaEnergy_eq (show (unitaryAdditionCayleyGraph 3)ᶜ ≃g
          (unitaryAdditionCayleyGraph (3 ^ 1))ᶜ from ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩) (1 / 2),
      alphaEnergy_uacg_compl_primePow_of_mid (p := 3) (m := 1) (by decide) (by decide) (by decide)
        ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)]
    norm_num
  exact ⟨htrue, by norm_num, by rw [htrue]; norm_num⟩

end PrimePowerComplEnergy

/-! ### 3. Remark 4.1: Complement of Even-Order Unitary Addition Cayley Graphs -/

section EvenCompl

private lemma charpoly_neg_one_sub_matrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (-(1 : Matrix (Fin n) (Fin n) ℝ) - B).charpoly =
      (-1 : ℝ[X]) ^ n * B.charpoly.comp (-Polynomial.X - 1) := by
  let φ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X - 1)
  have hdet := congrArg Matrix.det (show B.charmatrix.map φ =
      -(-(1 : Matrix (Fin n) (Fin n) ℝ) - B).charmatrix by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq, φ]; ring
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply_ne hij, φ])
  rw [Matrix.det_neg, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← Matrix.charpoly, ← Matrix.charpoly] at hdet
  rw [show B.charpoly.comp (-Polynomial.X - 1) = φ B.charpoly from rfl, hdet, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma neg_one_pow_mul_eval₂_prod (s : Multiset ℝ) :
    (-1 : ℝ[X]) ^ s.card *
        (s.map fun r ↦ Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X - 1)
          (Polynomial.X - Polynomial.C r)).prod =
      (s.map fun r ↦ Polynomial.X - Polynomial.C (-1 - r)).prod := by
  let φ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X - 1)
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hlin : -φ (Polynomial.X - Polynomial.C a) = Polynomial.X - Polynomial.C (-1 - a) := by
      simp only [φ, map_sub, map_neg, map_one, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C]; ring
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, ← ih, ← hlin]; ring

private lemma adjMatrix_compl_charpoly_roots_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (Gᶜ.adjMatrix ℝ).charpoly.roots =
      {(Fintype.card V : ℝ) - 1 - (k : ℝ)} +
        (((G.adjMatrix ℝ).charpoly.roots).erase (k : ℝ)).map (fun μ ↦ -1 - μ) := by
  let A := G.adjMatrix ℝ; let Ac := Gᶜ.adjMatrix ℝ
  let S₁ : Submodule ℝ (V → ℝ) := Submodule.span ℝ {(1 : V → ℝ)}
  let S₀ : Submodule ℝ (V → ℝ) :=
    { carrier := {x | ∑ v : V, x v = 0}, zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change ∑ v, (x v + y v) = 0; rw [Finset.sum_add_distrib, hx, hy, add_zero]
      smul_mem' := fun c _ hx ↦ by
        change ∑ v, c * _ = 0; rw [← Finset.mul_sum, hx, mul_zero] }
  have h1_ne : (1 : V → ℝ) ≠ 0 := fun h ↦ by obtain ⟨v⟩ := ‹Nonempty V›; simpa using congrFun h v
  have hV_pos : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcompl : IsCompl S₁ S₀ := ⟨by
    rw [Submodule.disjoint_def]; rintro x hx1 hx0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx1
    have hsum : ∑ v : V, (c • (1 : V → ℝ)) v = c * (Fintype.card V : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [show ∑ v : V, (c • (1 : V → ℝ)) v = 0 from hx0] at hsum
    simp [(mul_eq_zero.mp hsum.symm).resolve_right hV_pos], by
    rw [codisjoint_iff, eq_top_iff]; intro x _
    let c : ℝ := (∑ v : V, x v) / (Fintype.card V : ℝ)
    have h0 : x - c • (1 : V → ℝ) ∈ S₀ := by
      change ∑ v : V, (x v - c * 1) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      dsimp only [c]; rw [mul_div_cancel₀ _ hV_pos, sub_self]
    rw [show x = c • (1 : V → ℝ) + (x - c • (1 : V → ℝ)) by simp]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) h0⟩
  have hA1_act : A *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
    ext v; rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one]; simp [G.card_neighborFinset_eq_degree, hreg.degree_eq v]
  have hAc_eq : Ac = Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) - 1 - A := G.adjMatrix_compl ℝ
  have hAc1_act : Ac *ᵥ (1 : V → ℝ) = ((Fintype.card V : ℝ) - 1 - (k : ℝ)) • (1 : V → ℝ) := by
    rw [hAc_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hA1_act]
    ext v; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  have hS1_inv (M : Matrix V V ℝ) (μ : ℝ) (hM1 : M *ᵥ (1 : V → ℝ) = μ • (1 : V → ℝ)) :
      ∀ x ∈ S₁, M.mulVecLin x ∈ S₁ := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hM1, smul_comm]
    exact Submodule.mem_span_singleton.mpr ⟨μ * c, by rw [mul_smul]⟩
  have hS1_cp (M : Matrix V V ℝ) (μ : ℝ) (hM1 : M *ᵥ (1 : V → ℝ) = μ • (1 : V → ℝ)) :
      (M.mulVecLin.restrict (hS1_inv M μ hM1)).charpoly = Polynomial.X - Polynomial.C μ := by
    have hres : M.mulVecLin.restrict (hS1_inv M μ hM1) = μ • (1 : Module.End ℝ S₁) := by
      ext ⟨x, hx⟩ v; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change (M *ᵥ (c • (1 : V → ℝ))) v = μ * (c * 1)
      rw [Matrix.mulVec_smul, hM1]; simp [mul_comm]
    rw [hres, LinearMap.charpoly_smul_one, finrank_span_singleton h1_ne, pow_one]
  have hA_S0 : ∀ x ∈ S₀, A.mulVecLin x ∈ S₀ := fun x hx ↦ by
    change ∑ v : V, (A *ᵥ x) v = 0
    have hrow (w : V) : ∑ v : V, A v w = (k : ℝ) := by
      rw [show (∑ v : V, A v w) = ∑ v : V, A w v from
        Finset.sum_congr rfl fun v _ ↦ G.isSymm_adjMatrix.apply w v]
      simpa [Matrix.mulVec, dotProduct] using congrFun hA1_act w
    simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hrow, ← Finset.mul_sum, show ∑ w, x w = 0 from hx, mul_zero]
  have hAc_S0_act : ∀ x ∈ S₀, Ac *ᵥ x = -x - A *ᵥ x := fun x hx ↦ by
    rw [hAc_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      show Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (1 : ℝ)) *ᵥ x = 0 by
        ext v; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_one, one_mul,
          Pi.zero_apply]; exact hx, zero_sub]
  have hAc_S0 : ∀ x ∈ S₀, Ac.mulVecLin x ∈ S₀ := fun x hx ↦ by
    change ∑ v : V, (Ac *ᵥ x) v = 0; rw [hAc_S0_act x hx]
    simp [Finset.sum_sub_distrib, show ∑ v, x v = 0 from hx,
      show ∑ v, (A *ᵥ x) v = 0 from hA_S0 x hx]
  have hA_cp : A.charpoly =
      (Polynomial.X - Polynomial.C (k : ℝ)) * (A.mulVecLin.restrict hA_S0).charpoly := by
    rw [← Matrix.charpoly_mulVecLin A, LinearMap.charpoly_eq_mul_of_isCompl_invariant
      A.mulVecLin hcompl (hS1_inv A _ hA1_act) hA_S0, hS1_cp A _ hA1_act]
  have hAc_cp : Ac.charpoly = (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1 - (k : ℝ))) *
      (Ac.mulVecLin.restrict hAc_S0).charpoly := by
    rw [← Matrix.charpoly_mulVecLin Ac, LinearMap.charpoly_eq_mul_of_isCompl_invariant
      Ac.mulVecLin hcompl (hS1_inv Ac _ hAc1_act) hAc_S0, hS1_cp Ac _ hAc1_act]
  let b := Module.finBasis ℝ S₀; let B := LinearMap.toMatrix b b (A.mulVecLin.restrict hA_S0)
  have hB_splits : B.charpoly.Splits := Polynomial.Splits.of_dvd
    G.isHermitian_adjMatrix_real.splits_charpoly A.charpoly_monic.ne_zero
    ⟨Polynomial.X - Polynomial.C (k : ℝ), by
      rw [hA_cp, LinearMap.charpoly_toMatrix (A.mulVecLin.restrict hA_S0) b, mul_comm]⟩
  have hAc_S0_prod : (Ac.mulVecLin.restrict hAc_S0).charpoly =
      ((B.charpoly.roots.map fun r ↦ -1 - r).map
        fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    let φ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X - 1)
    rw [show Ac.mulVecLin.restrict hAc_S0 = -(1 : Module.End ℝ S₀) - A.mulVecLin.restrict hA_S0
        by ext ⟨x, hx⟩ v; change (Ac *ᵥ x) v = (-x - A *ᵥ x) v; rw [hAc_S0_act x hx],
      ← LinearMap.charpoly_toMatrix _ b, map_sub (LinearMap.toMatrix b b),
      map_neg (LinearMap.toMatrix b b), LinearMap.toMatrix_one, charpoly_neg_one_sub_matrix,
      congrArg ((-1 : ℝ[X]) ^ ·) (show Module.finrank ℝ S₀ = B.charpoly.roots.card by
        rw [← hB_splits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
          Fintype.card_fin]),
      show B.charpoly.comp (-Polynomial.X - 1) =
          φ (B.charpoly.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod by
        change φ B.charpoly = _
        conv_lhs => rw [hB_splits.eq_prod_roots_of_monic B.charpoly_monic],
      map_multiset_prod, Multiset.map_map, Function.comp_def, neg_one_pow_mul_eval₂_prod,
      Multiset.map_map]; rfl
  rw [hAc_cp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (by
      rw [hAc_S0_prod]; exact (Polynomial.monic_multiset_prod_of_monic _ _
        fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero)),
    Polynomial.roots_X_sub_C, hAc_S0_prod, Polynomial.roots_multiset_prod_X_sub_C,
    hA_cp, ← LinearMap.charpoly_toMatrix _ b,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) B.charpoly_monic.ne_zero),
    Polynomial.roots_X_sub_C]
  simp_rw [Multiset.singleton_add]; rw [Multiset.erase_cons_head]

private def uacgComplIsoUnitaryCayleyCompl {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (unitaryAdditionCayleyGraph n)ᶜ ≃g (SimpleGraph.unitaryCayleyGraph n)ᶜ where
  toEquiv := (uacgIsoUnitaryCayleyOfEven hn heven).toEquiv
  map_rel_iff' := fun {x y} ↦ by
    simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv,
      (uacgIsoUnitaryCayleyOfEven hn heven).injective.ne_iff,
      (uacgIsoUnitaryCayleyOfEven hn heven).map_rel_iff]

/-- For even `n ≥ 2`, `(unitaryAdditionCayleyGraph n)ᶜ` is `(n - 1 - n.totient)`-regular. -/
theorem isRegularOfDegree_uacg_compl_of_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n) :
    (unitaryAdditionCayleyGraph n)ᶜ.IsRegularOfDegree (n - 1 - n.totient) := by
  have hreg := (isRegularOfDegree_uacg_of_even hn heven).compl; rwa [ZMod.card] at hreg

/-- **Remark 4.1 (spectrum)**: for even `n ≥ 2` and any `α : ℝ`, the $A_\alpha$-spectrum of
`(unitaryAdditionCayleyGraph n)ᶜ` consists of `n - 1 - n.totient` together with
`α * (n - n.totient) - (1 - α) * μ - 1` for the remaining eigenvalues `μ` of
`(SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ`. -/
theorem convexAdjSpectrum_uacg_compl_of_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    (α : ℝ) :
    (unitaryAdditionCayleyGraph n)ᶜ.convexAdjSpectrum α =
      {(n : ℝ) - 1 - (n.totient : ℝ)} +
        (((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ).charpoly.roots.erase
            (n.totient : ℝ)).map
          fun μ ↦ α * ((n : ℝ) - (n.totient : ℝ)) - (1 - α) * μ - 1 := by
  have hregX := (isRegularOfDegree_unitaryCayleyGraph hn).compl; rw [ZMod.card] at hregX
  have hle : n.totient ≤ n - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt n (by omega))
  rw [(uacgComplIsoUnitaryCayleyCompl hn heven).convexAdjSpectrum_eq α,
    isRegularOfDegree_convexAdjSpectrum_eq hregX α,
    adjMatrix_compl_charpoly_roots_of_isRegularOfDegree (isRegularOfDegree_unitaryCayleyGraph hn),
    ZMod.card, Multiset.map_add, Multiset.map_singleton, Multiset.map_map, Function.comp_def,
    show ((n - 1 - n.totient : ℕ) : ℝ) = (n : ℝ) - 1 - (n.totient : ℝ) by
      rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
  congr 1; · congr 1; ring
  · exact Multiset.map_congr rfl fun μ _ ↦ by ring

/-- **Remark 4.1 (ordered-eigenvalue form)**: for even `n ≥ 2` and any `α : ℝ`, the
$A_\alpha$-spectrum of `(unitaryAdditionCayleyGraph n)ᶜ` consists of `n - 1 - n.totient` and
`α * (n - n.totient) - (1 - α) * λ_i - 1` for `i = 1, ..., n - 1` (the `0`-indexed eigenvalues
`adjEigenvalues` of `SimpleGraph.unitaryCayleyGraph n` after `λ_0 = n.totient`). -/
theorem convexAdjSpectrum_uacg_compl_of_even_adjEigenvalues {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (heven : Even n) (α : ℝ) :
    (unitaryAdditionCayleyGraph n)ᶜ.convexAdjSpectrum α =
      {(n : ℝ) - 1 - (n.totient : ℝ)} +
        Multiset.map
          (fun i : Fin (n - 1) ↦
            α * ((n : ℝ) - (n.totient : ℝ)) -
              (1 - α) *
                (SimpleGraph.unitaryCayleyGraph n).adjEigenvalues
                  ⟨i.1 + 1, by rw [ZMod.card]; omega⟩ - 1)
          Finset.univ.val := by
  let Xn := SimpleGraph.unitaryCayleyGraph n
  have hlam0 : Xn.adjEigenvalues ⟨0, by rw [ZMod.card]; omega⟩ = (n.totient : ℝ) := by
    rw [← Xn.spectralRadius_eq_adjEigenvalues_zero,
      (isRegularOfDegree_unitaryCayleyGraph hn).spectralRadius_eq]
  have herase : (Xn.adjMatrix ℝ).charpoly.roots.erase (n.totient : ℝ) =
      Multiset.map (fun i : Fin (n - 1) ↦ Xn.adjEigenvalues ⟨i.1 + 1, by rw [ZMod.card]; omega⟩)
        Finset.univ.val := by
    let e : Fin (n - 1 + 1) ≃ Fin (Fintype.card (ZMod n)) := finCongr (by rw [ZMod.card]; omega)
    rw [Xn.roots_charpoly_adjMatrix_real,
      show (Finset.univ : Finset (Fin (Fintype.card (ZMod n)))).val =
          (Finset.univ.map e.toEmbedding).val by rw [Finset.map_univ_equiv],
      Finset.map_val, Multiset.map_map, Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe,
      ← Multiset.singleton_add,
      show (Xn.adjEigenvalues ∘ ⇑e.toEmbedding) 0 = (n.totient : ℝ) by simpa [e] using hlam0,
      Multiset.singleton_add, Multiset.erase_cons_head, Fin.univ_val_map]; rfl
  rw [convexAdjSpectrum_uacg_compl_of_even hn heven α, herase, Multiset.map_map]; rfl

/-- **Remark 4.1 ($A_\alpha$-energy)**: for even `n ≥ 2` and `α ∈ [0, 1)`, exact $A_\alpha$-energy
of `(unitaryAdditionCayleyGraph n)ᶜ`. -/
theorem alphaEnergy_uacg_compl_of_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy ((unitaryAdditionCayleyGraph n)ᶜ) α =
      (1 - α) *
        (2 * ((n : ℝ) - 1) + ((2 : ℝ) ^ n.primeFactors.card - 2) * (n.totient : ℝ) -
          (∏ p ∈ n.primeFactors, (p : ℝ)) + ∏ p ∈ n.primeFactors, (2 - (p : ℝ))) := by
  rw [iso_alphaEnergy_eq (uacgComplIsoUnitaryCayleyCompl hn heven) α,
    isRegularOfDegree_alphaEnergy_eq (isRegularOfDegree_unitaryCayleyGraph hn).compl hα.2.le,
    unitaryCayleyGraph_compl_energy_eq hn]

end EvenCompl

end Papers.arxiv_2304_02905
