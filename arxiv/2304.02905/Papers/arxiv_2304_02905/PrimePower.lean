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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.FinEquiv

/-!
# $A_\alpha$-Spectrum and Energy of $G_{p^m}$ and Even-Order $G_n$

Formalizes Section 3 (`arXiv:2304.02905`, `UACG.tex`, standard
Lean axioms): Prop 3.1 (`convexAdjCharpoly_uacg_primePow`, `convexAdjSpectrum_uacg_primePow`),
Cor 3.1 (`alphaEnergy_uacg_primePow`, root bounds), and Remark 3.1
(`convexAdjSpectrum_uacg_of_even`, `convexAdjSpectrum_uacg_of_even_eq_ramanujanSum`,
`alphaEnergy_uacg_of_even`).
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2304_02905

/-! ### 1. Algebraic Helpers and Equivariant Block Structure for $n = p^m$ -/

/-- Auxiliary real expression `x = (1 + α) * p ^ m - 2 * p ^ (m - 1) - 1` appearing in the
quadratic $A_\alpha$-eigenvalues of `unitaryAdditionCayleyGraph (p ^ m)`. -/
@[expose] noncomputable def uacgPrimePowX (p m : ℕ) (α : ℝ) : ℝ :=
  (1 + α) * (p ^ m : ℝ) - 2 * (p ^ (m - 1) : ℝ) - 1

/-- Definitional expansion of `uacgPrimePowX`. -/
theorem uacgPrimePowX_def (p m : ℕ) (α : ℝ) :
    uacgPrimePowX p m α = (1 + α) * (p ^ m : ℝ) - 2 * (p ^ (m - 1) : ℝ) - 1 := rfl

/-- Auxiliary radical `y = √((1 - p ^ m + α * p ^ m) ^ 2 + 4 * (1 - α) * p ^ (m - 1))`
appearing in the quadratic $A_\alpha$-eigenvalues of `unitaryAdditionCayleyGraph (p ^ m)`. -/
@[expose] noncomputable def uacgPrimePowY (p m : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt ((1 - (p ^ m : ℝ) + α * (p ^ m : ℝ)) ^ 2 + 4 * (1 - α) * (p ^ (m - 1) : ℝ))

/-- Definitional expansion of `uacgPrimePowY`. -/
theorem uacgPrimePowY_def (p m : ℕ) (α : ℝ) :
    uacgPrimePowY p m α =
      Real.sqrt ((1 - (p ^ m : ℝ) + α * (p ^ m : ℝ)) ^ 2 + 4 * (1 - α) * (p ^ (m - 1) : ℝ)) := rfl

section PrimePowerSpectrum

private lemma pow_eq_mul_pow_pred {p m : ℕ} (hm : 1 ≤ m) : p ^ m = p * p ^ (m - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']

private lemma pow_real_eq_mul_pow_pred {p m : ℕ} (hm : 1 ≤ m) :
    (p : ℝ) * (p ^ (m - 1) : ℝ) = (p ^ m : ℝ) := by exact_mod_cast (pow_eq_mul_pow_pred hm).symm

private def zmodPrimePowEquiv (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero p] [NeZero (p ^ m)] : (Σ _ : ZMod p, Fin (p ^ (m - 1))) ≃ ZMod (p ^ m) where
  toFun u := ((u.1.val + p * u.2.1 : ℕ) : ZMod (p ^ m))
  invFun z := ⟨(z.val : ZMod p), ⟨z.val / p,
    Nat.div_lt_of_lt_mul (pow_eq_mul_pow_pred hm ▸ ZMod.val_lt z)⟩⟩
  left_inv := fun ⟨r, a⟩ ↦ by
    have hr := ZMod.val_lt r
    have hmul : p * (a.1 + 1) ≤ p ^ m :=
      (pow_eq_mul_pow_pred hm).symm ▸ Nat.mul_le_mul_left p a.isLt
    have hval : ((r.val + p * a.1 : ℕ) : ZMod (p ^ m)).val = r.val + p * a.1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith)]
    exact Sigma.ext
      (by change ((((r.val + p * a.1 : ℕ) : ZMod (p ^ m)).val : ℕ) : ZMod p) = r
          rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
            ZMod.natCast_zmod_val])
      (heq_of_eq (Fin.ext (by
        change ((r.val + p * a.1 : ℕ) : ZMod (p ^ m)).val / p = a.1
        rw [hval, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hr, zero_add])))
  right_inv z := by
    simp only [ZMod.val_natCast]; rw [Nat.mod_add_div z.val p, ZMod.natCast_zmod_val]

private lemma castHom_zmodPrimePowEquiv {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero p] [NeZero (p ^ m)] (u : Σ _ : ZMod p, Fin (p ^ (m - 1))) :
    ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
      (zmodPrimePowEquiv p m hp hm u) = u.1 := by
  change ZMod.castHom _ (ZMod p) ((u.1.val + p * u.2.1 : ℕ) : ZMod (p ^ m)) = u.1
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

private lemma isUnit_zmodPrimePow_iff_castHom_ne_zero {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero (p ^ m)] (z : ZMod (p ^ m)) :
    IsUnit z ↔ ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) z ≠ 0 := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  let π := ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
  refine ⟨fun hz h0 ↦ not_isUnit_zero (h0 ▸ hz.map π), fun hne ↦ ?_⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hne ?_).symm.pow_right m
  change π z = 0; conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rwa [map_natCast, ZMod.natCast_eq_zero_iff]

private noncomputable def reindexedUACGMx (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m)
    [NeZero p] [NeZero (p ^ m)] (α : ℝ) :
    Matrix (Σ _ : ZMod p, Fin (p ^ (m - 1))) (Σ _ : ZMod p, Fin (p ^ (m - 1))) ℝ :=
  let e := zmodPrimePowEquiv p m hp hm
  Matrix.reindex e.symm e.symm ((unitaryAdditionCayleyGraph (p ^ m)).convexAdjMatrix α)

private lemma mulVec_reindexedUACGMx {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) [NeZero p] [NeZero (p ^ m)] (α : ℝ)
    (f : (Σ _ : ZMod p, Fin (p ^ (m - 1))) → ℝ) (r : ZMod p) (a : Fin (p ^ (m - 1))) :
    (reindexedUACGMx p m hp hm α *ᵥ f) ⟨r, a⟩ =
      (if r = 0 then α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ))
        else α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)) - 1) * f ⟨r, a⟩ +
        (1 - α) * ∑ s ∈ Finset.univ.erase (-r), ∑ b : Fin (p ^ (m - 1)), f ⟨s, b⟩ := by
  let _ : Fact p.Prime := ⟨hp⟩; let e := zmodPrimePowEquiv p m hp hm
  let d : ℝ := if r = 0 then α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ))
    else α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)) - 1
  have hne_even : ¬ Even (p ^ m) := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega)).pow
  have hpm2 : 2 ≤ p ^ m := le_trans (by omega) (Nat.le_self_pow (by omega) p)
  have hphi_pos : 1 ≤ (p ^ m).totient := Nat.totient_pos.mpr (pow_pos hp.pos m)
  have hphi_real : ((p ^ m).totient : ℝ) = (p ^ m : ℝ) - (p ^ (m - 1) : ℝ) := by
    rw [Nat.totient_prime_pow hp hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le,
      Nat.cast_one]; linarith [pow_real_eq_mul_pow_pred (p := p) hm]
  have hterm (s : ZMod p) (b : Fin (p ^ (m - 1))) :
      reindexedUACGMx p m hp hm α ⟨r, a⟩ ⟨s, b⟩ * f ⟨s, b⟩ =
        (if s = r ∧ b = a then d * f ⟨r, a⟩ else 0) +
          (if s ≠ -r then (1 - α) * f ⟨s, b⟩ else 0) := by
    by_cases h_eq : s = r ∧ b = a
    · rcases h_eq with ⟨hsr, hba⟩; rw [hsr, hba]
      have hunit : IsUnit (e ⟨r, a⟩) ↔ r ≠ 0 := by
        rw [isUnit_zmodPrimePow_iff_castHom_ne_zero hp hm, castHom_zmodPrimePowEquiv]
      change (unitaryAdditionCayleyGraph (p ^ m)).convexAdjMatrix α
        (e ⟨r, a⟩) (e ⟨r, a⟩) * f ⟨r, a⟩ = _
      rw [SimpleGraph.convexAdjMatrix_apply_self, degree_unitaryAdditionCayleyGraph hpm2]
      simp only [hne_even, false_or, hunit, ↓reduceIte, and_self]
      by_cases hr : r = 0
      · subst hr; simp [d, hphi_real]
      · have hp2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ absurd (Nat.le_of_dvd (by decide)
          ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))) (by omega)
        have hnr : r ≠ -r := fun h ↦ hr ((mul_eq_zero.mp (by
          rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left hp2)
        simp [d, hr, hnr, Nat.cast_sub hphi_pos, hphi_real]; ring
    · have hne : (⟨r, a⟩ : Σ _ : ZMod p, Fin (p ^ (m - 1))) ≠ ⟨s, b⟩ := fun h ↦
        h_eq ⟨(Sigma.mk.inj h).1.symm, (eq_of_heq (Sigma.mk.inj h).2).symm⟩
      have hadj : (unitaryAdditionCayleyGraph (p ^ m)).Adj (e ⟨r, a⟩) (e ⟨s, b⟩) ↔ s ≠ -r := by
        rw [unitaryAdditionCayleyGraph_adj, and_iff_right (e.injective.ne hne),
          isUnit_zmodPrimePow_iff_castHom_ne_zero hp hm, map_add, castHom_zmodPrimePowEquiv,
          castHom_zmodPrimePowEquiv, ne_eq]; dsimp only; rw [add_comm, ← eq_neg_iff_add_eq_zero]
      change (unitaryAdditionCayleyGraph (p ^ m)).convexAdjMatrix α
        (e ⟨r, a⟩) (e ⟨s, b⟩) * f ⟨s, b⟩ = _
      rw [SimpleGraph.convexAdjMatrix_apply_ne _ _ (e.injective.ne hne)]
      simp only [hadj, ite_eq_right_iff.mpr fun h ↦ absurd h h_eq, zero_add]
      by_cases hnr : s = -r <;> simp [hnr]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]; simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ s : ZMod p, ∑ b : Fin (p ^ (m - 1)),
      (if s = r ∧ b = a then d * f ⟨r, a⟩ else 0) = d * f ⟨r, a⟩ := by
    rw [Finset.sum_eq_single r (fun _ _ hsr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsr])
      (absurd (Finset.mem_univ r)), Finset.sum_eq_single a (fun _ _ hba ↦ by simp [hba])
      (absurd (Finset.mem_univ a))]; simp
  have h2 : ∑ s : ZMod p, ∑ b : Fin (p ^ (m - 1)), (if s ≠ -r then (1 - α) * f ⟨s, b⟩ else 0) =
      (1 - α) * ∑ s ∈ Finset.univ.erase (-r), ∑ b : Fin (p ^ (m - 1)), f ⟨s, b⟩ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-r)), Finset.mul_sum]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [(Finset.mem_erase.mp hs).1]
  rw [h1, h2]

private lemma charpoly_zeroSumSubspace_uacg {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) [NeZero p] [NeZero (p ^ m)] (α : ℝ)
    (hZeroInv : ∀ x ∈ Matrix.blockZeroSumSubspace (fun _ : ZMod p ↦ p ^ (m - 1)),
      (reindexedUACGMx p m hp hm α).mulVecLin x ∈
        Matrix.blockZeroSumSubspace (fun _ : ZMod p ↦ p ^ (m - 1))) :
    ((reindexedUACGMx p m hp hm α).mulVecLin.restrict hZeroInv).charpoly =
      (Polynomial.X - Polynomial.C ((p ^ (m - 1) : ℝ) * ((p : ℝ) - 1) * α - 1)) ^
          ((p - 1) * (p ^ (m - 1) - 1)) *
        (Polynomial.X - Polynomial.C (α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)))) ^
          (p ^ (m - 1) - 1) := by
  let K := p ^ (m - 1); have hK : ∀ _ : ZMod p, 1 ≤ K := fun _ ↦ Nat.one_le_pow _ _ hp.pos
  let eZ := Matrix.blockZeroSumEquiv (fun _ : ZMod p ↦ K) hK
  let μ0 : ℝ := α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ))
  let μ1 : ℝ := (p ^ (m - 1) : ℝ) * ((p : ℝ) - 1) * α - 1
  have hμ1 : α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)) - 1 = μ1 := by
    dsimp only [μ1]; rw [← pow_real_eq_mul_pow_pred (p := p) hm]; ring
  let D : Matrix (Σ _ : ZMod p, Fin (K - 1)) (Σ _ : ZMod p, Fin (K - 1)) ℝ :=
    Matrix.diagonal fun u ↦ if u.1 = 0 then μ0 else μ1
  have hconj : eZ.conj D.mulVecLin =
      (reindexedUACGMx p m hp hm α).mulVecLin.restrict hZeroInv :=
    LinearMap.ext fun x ↦ Subtype.ext <| funext fun ⟨r, a⟩ ↦ by
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply, Matrix.mulVecLin_apply]
    have hx_act : (reindexedUACGMx p m hp hm α *ᵥ x.1) ⟨r, a⟩ = (if r = 0 then μ0 else μ1) *
        x.1 ⟨r, a⟩ := by
      rw [mulVec_reindexedUACGMx hp hp3 hm α x.1 r a, Finset.sum_eq_zero fun s _ ↦ x.2 s,
        mul_zero, add_zero]; by_cases hr : r = 0 <;> simp [hr, μ0, hμ1]
    rw [hx_act]; by_cases ha : a.1 = 0
    · rw [show a = ⟨0, hK r⟩ from Fin.ext ha, Matrix.blockZeroSumEquiv_apply_zero]
      have hsum : x.1 ⟨r, ⟨0, hK r⟩⟩ + ∑ k : Fin (K - 1), x.1 ⟨r, ⟨k.1 + 1, by
          have := k.2; have := hK r; omega⟩⟩ = 0 := by
        have hx := x.2 r; rwa [← (finCongr (Nat.sub_add_cancel (hK r))).sum_comp,
          Fin.sum_univ_succ] at hx
      have hdiag : ∑ k : Fin (K - 1), (D *ᵥ eZ.symm x) ⟨r, k⟩ = (if r = 0 then μ0 else μ1) *
          ∑ k : Fin (K - 1), x.1 ⟨r, ⟨k.1 + 1, by have := k.2; have := hK r; omega⟩⟩ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [D, Matrix.mulVec_diagonal, eZ]
      rw [hdiag, ← mul_neg]; congr 1; linarith [hsum]
    · rw [Matrix.blockZeroSumEquiv_apply_of_ne_zero _ hK _ r ha]
      simp only [D, Matrix.mulVec_diagonal, Matrix.blockZeroSumEquiv_symm_apply, eZ]
      rw [show (⟨a.1 - 1 + 1, by have := a.2; omega⟩ : Fin K) = a from
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha))]
  have hdiag : (∏ i : Σ _ : ZMod p, Fin (K - 1),
      (Polynomial.X - Polynomial.C (if i.1 = 0 then μ0 else μ1))) =
      ∏ r : ZMod p, (Polynomial.X - Polynomial.C (if r = 0 then μ0 else μ1)) ^ (K - 1) := by
    rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    exact (show ∏ _ : Fin (K - 1), (Polynomial.X - Polynomial.C (if r = 0 then μ0 else μ1)) =
        _ from by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal,
    hdiag, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [↓reduceIte]
  rw [Finset.prod_congr rfl fun r hr ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hr).1], Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
    ← pow_mul, mul_comm (K - 1) (p - 1)]

private noncomputable def blockConstQuotientMap (p m : ℕ) [NeZero p] (α : ℝ) :
    Module.End ℝ (ZMod p → ℝ) where
  toFun g r :=
    (if r = 0 then α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ))
      else α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)) - 1) * g r +
      (1 - α) * (p ^ (m - 1) : ℝ) * ∑ s ∈ Finset.univ.erase (-r), g s
  map_add' _ _ := funext fun r ↦ by
    by_cases hr : r = 0 <;> simp [hr, Finset.sum_add_distrib] <;> ring
  map_smul' _ _ := funext fun r ↦ by
    by_cases hr : r = 0 <;> · simp only [hr, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, ← Finset.mul_sum]; ring

private lemma blockConstQuotientMap_apply (p m : ℕ) [NeZero p] (α : ℝ) (g : ZMod p → ℝ)
    (r : ZMod p) :
    blockConstQuotientMap p m α g r =
      (if r = 0 then α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ))
        else α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)) - 1) * g r +
        (1 - α) * (p ^ (m - 1) : ℝ) * ∑ s ∈ Finset.univ.erase (-r), g s := rfl

private def oddZModSubmodule (p : ℕ) : Submodule ℝ (ZMod p → ℝ) where
  carrier := {g | ∀ r : ZMod p, g (-r) = -g r}
  zero_mem' _ := by simp
  add_mem' hx hy r := by simp [hx r, hy r]; ring
  smul_mem' _ _ hx r := by simp [hx r]

private def oddZModEquiv (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) [NeZero p] :
    (Fin ((p - 1) / 2) → ℝ) ≃ₗ[ℝ] oddZModSubmodule p :=
  have hhalf : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
  { toFun := fun f ↦
      ⟨fun r ↦ if hr0 : r = 0 then 0 else if h : r.val ≤ (p - 1) / 2 then
          f ⟨r.val - 1, by have := (ZMod.val_eq_zero r).not.mpr hr0; omega⟩
        else -f ⟨p - r.val - 1, by have := ZMod.val_lt r; omega⟩,
        fun r ↦ by
          by_cases hr : r = 0
          · subst hr; simp
          · have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
            have hr0 := (ZMod.val_eq_zero r).not.mpr hr; have hrlt := ZMod.val_lt r
            have hnval : (-r).val = p - r.val := by
              rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
            by_cases hle : r.val ≤ (p - 1) / 2
            · have hnle : ¬ (-r).val ≤ (p - 1) / 2 := by omega
              simp only [hr, hnr, hle, hnle, ↓reduceDIte]; congr 2; ext; dsimp only; omega
            · have hnle : (-r).val ≤ (p - 1) / 2 := by omega
              simp only [hr, hnr, hle, hnle, ↓reduceDIte, neg_neg]
              congr 1; ext; dsimp only; omega⟩
    invFun := fun y k ↦ y.1 ((k.1 + 1 : ℕ) : ZMod p)
    map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp; split_ifs <;> ring
    map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp
    left_inv := fun _ ↦ funext fun k ↦ by
      have hval : (((k.1 + 1 : ℕ) : ZMod p)).val = k.1 + 1 := ZMod.val_natCast_of_lt (by omega)
      have hne : (((k.1 + 1 : ℕ) : ZMod p)) ≠ 0 := fun h0 ↦ by
        have := congrArg ZMod.val h0; rw [hval, ZMod.val_zero] at this; omega
      simp only [hne, show (((k.1 + 1 : ℕ) : ZMod p)).val ≤ (p - 1) / 2 by omega, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    right_inv := fun y ↦ Subtype.ext <| funext fun r ↦ by
      by_cases hr : r = 0
      · subst hr; simp [show y.1 0 = 0 by have := y.2 0; rw [neg_zero] at this; linarith]
      · have hr0 := (ZMod.val_eq_zero r).not.mpr hr; have hrlt := ZMod.val_lt r
        by_cases hle : r.val ≤ (p - 1) / 2 <;> simp only [hr, hle, ↓reduceDIte]
        · rw [show ((r.val - 1 + 1 : ℕ) : ZMod p) = r by
            rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]]
        · rw [show ((p - r.val - 1 + 1 : ℕ) : ZMod p) = -r by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ p - r.val), Nat.cast_sub hrlt.le,
              ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub], y.2 r, neg_neg] }

private lemma charpoly_blockConstQuotient_uacg {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) [NeZero p] {α : ℝ} (hα : α ≤ 1) :
    (blockConstQuotientMap p m α).charpoly =
      (Polynomial.X - Polynomial.C ((p ^ (m - 1) : ℝ) * ((p : ℝ) * α - 1) - 1)) ^ ((p - 3) / 2) *
        (Polynomial.X - Polynomial.C ((uacgPrimePowX p m α - uacgPrimePowY p m α) / 2)) *
        (Polynomial.X - Polynomial.C ((p ^ (m - 1) : ℝ) * (((p : ℝ) - 2) * α + 1) - 1)) ^
          ((p - 1) / 2) *
        (Polynomial.X - Polynomial.C ((uacgPrimePowX p m α + uacgPrimePowY p m α) / 2)) := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  let K : ℝ := (p ^ (m - 1) : ℝ)
  have hpm : (p : ℝ) * K = (p ^ m : ℝ) := pow_real_eq_mul_pow_pred hm
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
  let Q := blockConstQuotientMap p m α; let S_odd := oddZModSubmodule p
  let S_symZero : Submodule ℝ (ZMod p → ℝ) :=
    { carrier := {g | (∀ r, g (-r) = g r) ∧ g 0 = 0 ∧ ∑ r : ZMod p, g r = 0}
      zero_mem' := ⟨fun _ ↦ rfl, rfl, by simp⟩
      add_mem' := fun x y ↦ ⟨fun r ↦ by simp [x.1 r, y.1 r], by simp [x.2.1, y.2.1],
        by simp [Finset.sum_add_distrib, x.2.2, y.2.2]⟩
      smul_mem' := fun _ _ x ↦ ⟨fun r ↦ by simp [x.1 r], by simp [x.2.1],
        by simp [← Finset.mul_sum, x.2.2]⟩ }
  let S_zeroSum : Submodule ℝ (ZMod p → ℝ) :=
    { carrier := {g | g 0 = 0 ∧ ∑ r : ZMod p, g r = 0}, zero_mem' := ⟨rfl, by simp⟩
      add_mem' := fun x y ↦ ⟨by simp [x.1, y.1], by simp [Finset.sum_add_distrib, x.2, y.2]⟩
      smul_mem' := fun _ _ x ↦ ⟨by simp [x.1], by simp [← Finset.mul_sum, x.2]⟩ }
  let S_two : Submodule ℝ (ZMod p → ℝ) :=
    { carrier := {g | ∀ r : ZMod p, r ≠ 0 → g r = g 1}, zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun x y r hr ↦ by simp [x r hr, y r hr]
      smul_mem' := fun _ _ x r hr ↦ by simp [x r hr] }
  have hsum_split (g : ZMod p → ℝ) (hg : ∀ r ≠ 0, g r = g 1) :
      ∑ r : ZMod p, g r = g 0 + ((p : ℝ) - 1) * g 1 := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : ZMod p)),
      Finset.sum_congr rfl fun r hr ↦ hg r (Finset.mem_erase.mp hr).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_sub hp.pos, Nat.cast_one]
  have hcompl : IsCompl S_zeroSum S_two := ⟨by
    rw [Submodule.disjoint_def]; intro g h1 h2; ext r; simp only [Pi.zero_apply]
    have hg1 : g 1 = 0 :=
      (mul_eq_zero.mp (by linarith [hsum_split g h2, h1.1, h1.2])).resolve_left hp1_ne
    by_cases hr : r = 0 <;> [rw [hr, h1.1]; rw [h2 r hr, hg1]], by
    rw [codisjoint_iff, eq_top_iff]; intro g _
    let gt : ZMod p → ℝ := fun r ↦ if r = 0 then g 0 else (∑ r, g r - g 0) / ((p : ℝ) - 1)
    have hgt : ∑ r : ZMod p, gt r = ∑ r : ZMod p, g r := by
      rw [hsum_split gt fun r hr ↦ by simp [gt, hr, one_ne_zero]]
      simp only [gt, ↓reduceIte, one_ne_zero, mul_div_cancel₀ _ hp1_ne]; ring
    rw [show g = (g - gt) + gt by simp]
    exact Submodule.add_mem_sup ⟨by simp [gt], by simp [Finset.sum_sub_distrib, hgt]⟩
      (fun r hr ↦ by simp [gt, hr, one_ne_zero])⟩
  have her0 {g : ZMod p → ℝ} (hg : ∑ s, g s = 0) (a : ZMod p) : ∑ s ∈ Finset.univ.erase a, g s =
      -g a := by linarith [Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)]
  let μ_odd : ℝ := K * (((p : ℝ) - 2) * α + 1) - 1
  have hOdd_prop : ∀ g ∈ S_odd, g ∈ S_zeroSum ∧ Q g = μ_odd • g := fun g hg ↦ by
    have hg0 : g 0 = 0 := by have := hg 0; rw [neg_zero] at this; linarith
    have hsum : ∑ s : ZMod p, g s = 0 := by
      have heq := Fintype.sum_equiv (Equiv.neg (ZMod p)) (fun s ↦ g (-s)) g fun _ ↦ rfl
      simp_rw [show ∀ s, g (-s) = -g s from hg, Finset.sum_neg_distrib] at heq; linarith
    refine ⟨⟨hg0, hsum⟩, funext fun r ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]; change blockConstQuotientMap p m α g r = μ_odd * g r
    rw [blockConstQuotientMap_apply, her0 hsum (-r), hg r]
    by_cases hr : r = 0 <;>
      [simp [hr, hg0]; (simp only [hr, ↓reduceIte, μ_odd]; dsimp only [K]; rw [← hpm]; ring)]
  let μ_sym : ℝ := K * ((p : ℝ) * α - 1) - 1
  have hSymZero_act : ∀ g ∈ S_symZero, Q g = μ_sym • g := fun g hg ↦ funext fun r ↦ by
    rw [Pi.smul_apply, smul_eq_mul]; change blockConstQuotientMap p m α g r = μ_sym * g r
    rw [blockConstQuotientMap_apply, her0 hg.2.2 (-r), hg.1 r]
    by_cases hr : r = 0 <;>
      [simp [hr, hg.2.1]; (simp only [hr, ↓reduceIte, μ_sym]; dsimp only [K]; rw [← hpm]; ring)]
  have hOddInv : ∀ g ∈ S_odd, Q g ∈ S_odd := fun g hg ↦ (hOdd_prop g hg).2 ▸ S_odd.smul_mem _ hg
  have hSymZeroInv : ∀ g ∈ S_symZero, Q g ∈ S_symZero := fun g hg ↦
    hSymZero_act g hg ▸ S_symZero.smul_mem _ hg
  let eZS : (↥S_odd × ↥S_symZero) ≃ₗ[ℝ] ↥S_zeroSum :=
    { toFun := fun ⟨x, y⟩ ↦
        ⟨x.1 + y.1, S_zeroSum.add_mem (hOdd_prop x.1 x.2).1 ⟨y.2.2.1, y.2.2.2⟩⟩
      invFun := fun g ↦
        (⟨fun r ↦ (g.1 r - g.1 (-r)) / 2, fun r ↦ by simp only [neg_neg]; ring⟩,
         ⟨fun r ↦ (g.1 r + g.1 (-r)) / 2, fun r ↦ by simp only [neg_neg]; ring, by simp [g.2.1],
          by have heq := Fintype.sum_equiv (Equiv.neg (ZMod p)) (fun r ↦ g.1 (-r)) g.1 fun _ ↦ rfl
             simp [← Finset.sum_div, Finset.sum_add_distrib, heq, g.2.2]⟩)
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext
        (Subtype.ext <| funext fun r ↦ by simp [show x.1 (-r) = -x.1 r from x.2 r, y.2.1 r])
        (Subtype.ext <| funext fun r ↦ by
          simp [show x.1 (-r) = -x.1 r from x.2 r, y.2.1 r]; ring)
      right_inv := fun g ↦ Subtype.ext <| funext fun _ ↦ by simp; ring }
  have hZeroSumInv : ∀ g ∈ S_zeroSum, Q g ∈ S_zeroSum := fun g hg ↦ by
    obtain ⟨⟨x, y⟩, hxy⟩ := eZS.surjective ⟨g, hg⟩
    rw [show g = x.1 + y.1 from congrArg Subtype.val hxy.symm, map_add,
      (hOdd_prop x.1 x.2).2, hSymZero_act y.1 y.2]
    exact S_zeroSum.add_mem (S_zeroSum.smul_mem _ (hOdd_prop x.1 x.2).1)
      (S_zeroSum.smul_mem _ ⟨y.2.2.1, y.2.2.2⟩)
  have hZSConj : eZS.conj ((Q.restrict hOddInv).prodMap (Q.restrict hSymZeroInv)) =
      Q.restrict hZeroSumInv := LinearMap.ext fun g ↦ Subtype.ext <| funext fun r ↦ by
    obtain ⟨⟨x, y⟩, hxy⟩ := eZS.surjective g
    rw [← hxy, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      eZS.symm_apply_apply]; simp [eZS, LinearMap.prodMap_apply, map_add]
  have hTwo_erase {g : ZMod p → ℝ} (hg : ∀ r ≠ 0, g r = g 1) {a : ZMod p} (ha : a ≠ 0) :
      ∑ s ∈ Finset.univ.erase a, g s = g 0 + ((p : ℝ) - 2) * g 1 := by
    have ha2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
    rw [hg a ha] at ha2; linarith [hsum_split g hg]
  have hTwoInv : ∀ g ∈ S_two, Q g ∈ S_two := fun g hg r hr ↦ by
    change blockConstQuotientMap p m α g r = blockConstQuotientMap p m α g 1
    rw [blockConstQuotientMap_apply, blockConstQuotientMap_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hr,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, hg r hr,
      hTwo_erase hg (neg_ne_zero.mpr hr), hTwo_erase hg (neg_ne_zero.mpr one_ne_zero)]
  let eTwo : (Fin 2 → ℝ) ≃ₗ[ℝ] S_two :=
    { toFun := fun v ↦ ⟨fun r ↦ if r = 0 then v 0 else v 1, fun r hr ↦ by simp [hr, one_ne_zero]⟩
      invFun := fun g ↦ ![g.1 0, g.1 1]
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp [one_ne_zero]
      right_inv := fun g ↦ Subtype.ext <| funext fun r ↦ by
        by_cases hr : r = 0 <;> simp [hr, g.2 r] }
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![α * ((p ^ m : ℝ) - K), (1 - α) * ((p ^ m : ℝ) - K);
       (1 - α) * K, (p ^ m : ℝ) + (α - 2) * K - 1]
  have hTwoConj : eTwo.conj A.mulVecLin = Q.restrict hTwoInv :=
    LinearMap.ext fun g ↦ Subtype.ext <| funext fun r ↦ by
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply, Matrix.mulVecLin_apply]
    change (if r = 0 then (A *ᵥ ![g.1 0, g.1 1]) 0 else (A *ᵥ ![g.1 0, g.1 1]) 1) =
      blockConstQuotientMap p m α g.1 r
    rw [blockConstQuotientMap_apply]; by_cases hr : r = 0
    · have h0 : ∑ s ∈ Finset.univ.erase (0 : ZMod p), g.1 s = ((p : ℝ) - 1) * g.1 1 := by
        linarith [hsum_split g.1 g.2,
          Finset.add_sum_erase Finset.univ g.1 (Finset.mem_univ (0 : ZMod p))]
      subst hr; rw [neg_zero, h0]; dsimp only [A]; rw [← hpm]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, hTwo_erase g.2 (neg_ne_zero.mpr hr), g.2 r hr]
      dsimp only [A]; rw [← hpm]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hr]; ring
  have hfin_symZero : Module.finrank ℝ S_symZero = (p - 3) / 2 := by
    have hp_mod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    have h2 : Module.finrank ℝ S_odd + Module.finrank ℝ S_symZero =
        Module.finrank ℝ S_zeroSum := by rw [← Module.finrank_prod, eZS.finrank_eq]
    rw [Module.finrank_fintype_fun_eq_card, ZMod.card, ← eTwo.finrank_eq,
      Module.finrank_fin_fun] at h1
    rw [← (oddZModEquiv p hp hp3).finrank_eq, Module.finrank_fin_fun] at h2; omega
  have hOdd_cp : (Q.restrict hOddInv).charpoly =
      (Polynomial.X - Polynomial.C μ_odd) ^ ((p - 1) / 2) := by
    rw [show Q.restrict hOddInv = μ_odd • 1 from LinearMap.ext fun x ↦
        Subtype.ext (hOdd_prop x.1 x.2).2, LinearMap.charpoly_smul_one,
      ← (oddZModEquiv p hp hp3).finrank_eq, Module.finrank_fin_fun]
  have hSymZero_cp : (Q.restrict hSymZeroInv).charpoly =
      (Polynomial.X - Polynomial.C μ_sym) ^ ((p - 3) / 2) := by
    rw [show Q.restrict hSymZeroInv = μ_sym • 1 from LinearMap.ext fun x ↦
        Subtype.ext (hSymZero_act x.1 x.2), LinearMap.charpoly_smul_one, hfin_symZero]
  let r1 := (uacgPrimePowX p m α - uacgPrimePowY p m α) / 2
  let r2 := (uacgPrimePowX p m α + uacgPrimePowY p m α) / 2
  have hA_cp : A.charpoly =
      (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) := by
    have hy_sq : uacgPrimePowY p m α ^ 2 =
        (1 - (p ^ m : ℝ) + α * (p ^ m : ℝ)) ^ 2 + 4 * (1 - α) * K := by
      have h1α := sub_nonneg.mpr hα; rw [uacgPrimePowY_def]; exact Real.sq_sqrt (by positivity)
    have htr : Polynomial.C (A 0 0) + Polynomial.C (A 1 1) =
        Polynomial.C r1 + Polynomial.C r2 := by
      simp only [← map_add]; congr 1; simp [A, r1, r2, uacgPrimePowX_def]; ring
    have hdet : Polynomial.C (A 0 0) * Polynomial.C (A 1 1) - Polynomial.C (A 0 1) *
          Polynomial.C (A 1 0) = Polynomial.C r1 * Polynomial.C r2 := by
      simp only [← map_mul, ← map_sub]; congr 1
      rw [show r1 * r2 = (uacgPrimePowX p m α ^ 2 - uacgPrimePowY p m α ^ 2) / 4 by
          dsimp [r1, r2]; ring, uacgPrimePowX_def, hy_sq]; simp [A]; ring
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), neg_mul_neg]
    linear_combination (-Polynomial.X) * htr + hdet
  rw [LinearMap.charpoly_eq_mul_of_isCompl_invariant Q hcompl hZeroSumInv hTwoInv, ← hZSConj,
    LinearMap.charpoly_eq_of_conj, LinearMap.charpoly_prodMap, hOdd_cp, hSymZero_cp,
    ← hTwoConj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin, hA_cp]
  dsimp only [μ_odd, μ_sym, K, r1, r2]; ring

end PrimePowerSpectrum

/-! ### 2. Proposition 3.1: $A_\alpha$-Characteristic Polynomial and Spectrum of $G_{p^m}$ -/

/-- **Proposition 3.1**: Exact $A_\alpha$-characteristic polynomial of
`unitaryAdditionCayleyGraph (p ^ m)` for an odd prime `p ≥ 3`, `m ≥ 1`, and `α ≤ 1`. -/
theorem convexAdjCharpoly_uacg_primePow {p m : ℕ} [NeZero (p ^ m)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) {α : ℝ} (hα : α ≤ 1) :
    (unitaryAdditionCayleyGraph (p ^ m)).convexAdjCharpoly α =
      (Polynomial.X - Polynomial.C ((p ^ (m - 1) : ℝ) * ((p : ℝ) * α - 1) - 1)) ^ ((p - 3) / 2) *
        (Polynomial.X - Polynomial.C ((uacgPrimePowX p m α - uacgPrimePowY p m α) / 2)) *
        (Polynomial.X - Polynomial.C ((p ^ (m - 1) : ℝ) * ((p : ℝ) - 1) * α - 1)) ^
          ((p - 1) * (p ^ (m - 1) - 1)) *
        (Polynomial.X - Polynomial.C (α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)))) ^
          (p ^ (m - 1) - 1) *
        (Polynomial.X - Polynomial.C ((p ^ (m - 1) : ℝ) * (((p : ℝ) - 2) * α + 1) - 1)) ^
          ((p - 1) / 2) *
        (Polynomial.X - Polynomial.C ((uacgPrimePowX p m α + uacgPrimePowY p m α) / 2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let K := p ^ (m - 1); have hK : ∀ _ : ZMod p, 1 ≤ K := fun _ ↦ Nat.one_le_pow _ _ hp.pos
  let M := reindexedUACGMx p m hp hm α
  have hConstInv : ∀ x ∈ Matrix.blockConstSubspace (fun _ : ZMod p ↦ K),
      M.mulVecLin x ∈ Matrix.blockConstSubspace (fun _ : ZMod p ↦ K) := fun x hx r a a' ↦ by
    simp only [M, Matrix.mulVecLin_apply]
    rw [mulVec_reindexedUACGMx hp hp3 hm α x r a, mulVec_reindexedUACGMx hp hp3 hm α x r a',
      hx r a a']
  have hZeroInv : ∀ x ∈ Matrix.blockZeroSumSubspace (fun _ : ZMod p ↦ K),
      M.mulVecLin x ∈ Matrix.blockZeroSumSubspace (fun _ : ZMod p ↦ K) := fun x hx r ↦ by
    simp only [M, Matrix.mulVecLin_apply]
    trans ∑ a : Fin K, (if r = 0 then α * ((p ^ m : ℝ) - (K : ℝ))
        else α * ((p ^ m : ℝ) - (K : ℝ)) - 1) * x ⟨r, a⟩
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mulVec_reindexedUACGMx hp hp3 hm α x r a, Finset.sum_eq_zero fun s _ ↦ hx s,
        mul_zero, add_zero]; simp only [K, Nat.cast_pow]
    · rw [← Finset.mul_sum, hx r, mul_zero]
  let eConst := Matrix.blockConstEquiv (fun _ : ZMod p ↦ K) hK
  have hConstConj : eConst.conj (blockConstQuotientMap p m α) = M.mulVecLin.restrict hConstInv :=
    LinearMap.ext fun x ↦ Subtype.ext <| funext fun ⟨r, a⟩ ↦ by
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply, Matrix.mulVecLin_apply]
    have hx_eq (s) (b : Fin K) : x.1 ⟨s, b⟩ = eConst.symm x s :=
      (Matrix.blockConstEquiv_symm_apply_eq _ hK x s b).symm
    change blockConstQuotientMap p m α (eConst.symm x) r = (M *ᵥ x.1) ⟨r, a⟩
    rw [blockConstQuotientMap_apply, mulVec_reindexedUACGMx hp hp3 hm α x.1 r a, hx_eq r a]
    simp only [hx_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, K, Nat.cast_pow]; ring
  rw [SimpleGraph.convexAdjCharpoly_def, ← Matrix.charpoly_reindex
    (zmodPrimePowEquiv p m hp hm).symm]; change M.charpoly = _
  rw [← Matrix.charpoly_mulVecLin M, LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace (fun _ : ZMod p ↦ K) hK)
      hConstInv hZeroInv,
    show (M.mulVecLin.restrict hConstInv).charpoly = (blockConstQuotientMap p m α).charpoly from
      by rw [← hConstConj, LinearMap.charpoly_eq_of_conj],
    charpoly_blockConstQuotient_uacg hp hp3 hm hα, charpoly_zeroSumSubspace_uacg hp hp3 hm α _]
  ring

/-- **Proposition 3.1 (spectrum multiset)**: Exact $A_\alpha$-spectrum of
`unitaryAdditionCayleyGraph (p ^ m)` for an odd prime `p ≥ 3`, `m ≥ 1`, and `α ≤ 1`. -/
theorem convexAdjSpectrum_uacg_primePow {p m : ℕ} [NeZero (p ^ m)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) {α : ℝ} (hα : α ≤ 1) :
    (unitaryAdditionCayleyGraph (p ^ m)).convexAdjSpectrum α =
      Multiset.replicate ((p - 3) / 2) ((p ^ (m - 1) : ℝ) * ((p : ℝ) * α - 1) - 1) +
        {(uacgPrimePowX p m α - uacgPrimePowY p m α) / 2} +
        Multiset.replicate ((p - 1) * (p ^ (m - 1) - 1))
          ((p ^ (m - 1) : ℝ) * ((p : ℝ) - 1) * α - 1) +
        Multiset.replicate (p ^ (m - 1) - 1) (α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ))) +
        Multiset.replicate ((p - 1) / 2) ((p ^ (m - 1) : ℝ) * (((p : ℝ) - 2) * α + 1) - 1) +
        {(uacgPrimePowX p m α + uacgPrimePowY p m α) / 2} := by
  have hm_pow : ∀ (c : ℝ) (k : ℕ), (Polynomial.X - Polynomial.C c) ^ k ≠ 0 :=
    fun c k ↦ pow_ne_zero k (Polynomial.X_sub_C_ne_zero c)
  rw [SimpleGraph.convexAdjSpectrum_def, convexAdjCharpoly_uacg_primePow hp hp3 hm hα]
  repeat rw [Polynomial.roots_mul (by simp only [ne_eq, mul_eq_zero, hm_pow,
    Polynomial.X_sub_C_ne_zero, or_self, not_false_eq_true])]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-! ### 3. Corollary 3.1: $A_\alpha$-Energy of $G_{p^m}$ and Eigenvalue Shift Bounds -/

section PrimePowerEnergy

/-- Exact expression for the average-degree shift $2\alpha |E(G_{p^m})| / p^m$ for odd prime
`p ≥ 3` and `m ≥ 1`. -/
theorem uacgPrimePow_shift_eq {p m : ℕ} [NeZero (p ^ m)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) (α : ℝ) :
    2 * α * ((unitaryAdditionCayleyGraph (p ^ m)).edgeFinset.card : ℝ) /
        (Fintype.card (ZMod (p ^ m)) : ℝ) =
      α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ) := by
  have hne : ¬ Even (p ^ m) := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega)).pow
  have hpm2 : 2 ≤ p ^ m := le_trans (by omega) (Nat.le_self_pow (by omega) p)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [ZMod.card, card_edgeFinset_uacg_real hpm2, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    Nat.totient_prime_pow hp hm]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [← pow_real_eq_mul_pow_pred (p := p) hm]; field_simp

/-- Sign bound: `p ^ (m - 1) * (p * α - 1) - 1 ≤ α * (p ^ m - 1) * (p - 1) / p`
for `p ≥ 3`, `m ≥ 1`, and `α ∈ [0, 1]`. -/
theorem uacgPrimePow_eig1_sub_shift_le_zero {p m : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (p ^ (m - 1) : ℝ) * ((p : ℝ) * α - 1) - 1 -
        α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ) ≤ 0 := by
  have ⟨hp_pos, h1α⟩ : (0 : ℝ) < p ∧ 0 ≤ 1 - α := ⟨by positivity, sub_nonneg.mpr hα1⟩
  field_simp; rw [← pow_real_eq_mul_pow_pred (p := p) hm]
  linear_combination neg_nonpos.mpr (by positivity :
    0 ≤ (p : ℝ) * (p ^ (m - 1) : ℝ) * (1 - α) + (p : ℝ) * (1 - α) + α)

/-- Sign bound: `p ^ (m - 1) * (p - 1) * α - 1 ≤ α * (p ^ m - 1) * (p - 1) / p`
for `p ≥ 3`, `m ≥ 1`, and `α ∈ [0, 1]`. -/
theorem uacgPrimePow_eig3_sub_shift_le_zero {p m : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (p ^ (m - 1) : ℝ) * ((p : ℝ) - 1) * α - 1 -
        α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ) ≤ 0 := by
  have ⟨hp_pos, h1α⟩ : (0 : ℝ) < p ∧ 0 ≤ 1 - α := ⟨by positivity, sub_nonneg.mpr hα1⟩
  field_simp; rw [← pow_real_eq_mul_pow_pred (p := p) hm]
  linear_combination neg_nonpos.mpr (by positivity : 0 ≤ (p : ℝ) * (1 - α) + α)

/-- Sign bound: `0 ≤ α * (p ^ m - p ^ (m - 1)) - α * (p ^ m - 1) * (p - 1) / p`
for `p ≥ 3`, `m ≥ 1`, and `0 ≤ α`. -/
theorem uacgPrimePow_zero_le_eig4_sub_shift {p m : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    {α : ℝ} (hα0 : 0 ≤ α) :
    0 ≤ α * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)) -
        α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ p by exact_mod_cast hp3]
  field_simp; rw [← pow_real_eq_mul_pow_pred (p := p) hm]
  linear_combination mul_nonneg hα0 hp1

/-- Strict positivity of `uacgPrimePowY p m α` for `p ≥ 3` and `α ≤ 1`. -/
theorem uacgPrimePowY_pos {p m : ℕ} (hp3 : 3 ≤ p) {α : ℝ} (hα : α ≤ 1) :
    0 < uacgPrimePowY p m α := by
  rw [uacgPrimePowY_def, Real.sqrt_pos]; by_cases h1 : α = 1
  · subst h1; norm_num
  · have := lt_of_le_of_ne hα h1; have : (0 : ℝ) < p ^ (m - 1) := by positivity
    nlinarith [sq_nonneg (1 - (p ^ m : ℝ) + α * (p ^ m : ℝ))]

/-- Sign bound: `(uacgPrimePowX p m α + uacgPrimePowY p m α) / 2` strictly exceeds the shift
`α * (p ^ m - 1) * (p - 1) / p` for `p ≥ 3`, `m ≥ 1`, and `α ∈ [0, 1]`. -/
theorem uacgPrimePow_shift_lt_posRoot {p m : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ) <
      (uacgPrimePowX p m α + uacgPrimePowY p m α) / 2 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have ⟨hp3_real, h1α⟩ : (3 : ℝ) ≤ p ∧ 0 ≤ 1 - α := ⟨by exact_mod_cast hp3, sub_nonneg.mpr hα1⟩
  have hle_pm : (p : ℝ) ≤ (p ^ m : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) p
  have hnum : (uacgPrimePowX p m α - 2 * (α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ))) *
      (p : ℝ) = (((p : ℝ) - 2) * (p ^ m : ℝ) - (p : ℝ)) * (1 - α) + α * ((p : ℝ) - 2) := by
    rw [uacgPrimePowX_def]; field_simp; rw [← pow_real_eq_mul_pow_pred (p := p) hm]; ring
  have hcoeff1 : 0 ≤ ((p : ℝ) - 2) * (p ^ m : ℝ) - (p : ℝ) := by nlinarith
  have hx_ge : 2 * (α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ)) ≤ uacgPrimePowX p m α :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left (hnum ▸ by nlinarith) hp_pos)
  linarith [uacgPrimePowY_pos hp3 hα1 (m := m)]

/-- For `p = 3`, `m ≥ 1`, and `α ≤ 1`, `(uacgPrimePowX 3 m α - uacgPrimePowY 3 m α) / 2` is
strictly below the shift `α * (3 ^ m - 1) * 2 / 3`. -/
theorem uacgPrimePow_negRoot_lt_shift_of_three {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ≤ 1) :
    (uacgPrimePowX 3 m α - uacgPrimePowY 3 m α) / 2 <
      α * ((3 ^ m : ℝ) - 1) * ((3 : ℝ) - 1) / (3 : ℝ) := by
  have hy_pos : 0 < uacgPrimePowY 3 m α := uacgPrimePowY_pos (by decide) hα
  have h3pm : (3 : ℝ) * (3 : ℝ) ^ (m - 1) = (3 : ℝ) ^ m := by
    simpa using pow_real_eq_mul_pow_pred (p := 3) hm
  have h3m_ge : (3 : ℝ) ≤ (3 ^ m : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) 3
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hy_sq : uacgPrimePowY 3 m α ^ 2 =
      (1 - (3 : ℝ) ^ m + α * (3 : ℝ) ^ m) ^ 2 + 4 * (1 - α) * (3 : ℝ) ^ (m - 1) := by
    rw [uacgPrimePowY_def]; simpa [Nat.cast_ofNat] using Real.sq_sqrt (by positivity)
  let s : ℝ := α * ((3 ^ m : ℝ) - 1) * ((3 : ℝ) - 1) / (3 : ℝ)
  have hcomp : (9 * (uacgPrimePowY 3 m α ^ 2 - (uacgPrimePowX 3 m α - 2 * s) ^ 2)) *
      ((3 ^ m : ℝ) + 2) / 2 =
      ((3 ^ m : ℝ) - 1) * (2 * ((3 ^ m : ℝ) + 2) * (1 - α) - 1) ^ 2 + (3 * (3 ^ m : ℝ) + 9) := by
    rw [uacgPrimePowX_def, hy_sq]; dsimp only [s]; simp only [Nat.cast_ofNat]; rw [← h3pm]
    generalize (3 : ℝ) ^ (m - 1) = K; field_simp; ring
  have hsq := sq_nonneg (2 * ((3 ^ m : ℝ) + 2) * (1 - α) - 1)
  have hpos_rhs : 0 < ((3 ^ m : ℝ) - 1) * (2 * ((3 ^ m : ℝ) + 2) * (1 - α) - 1) ^ 2 +
      (3 * (3 ^ m : ℝ) + 9) := by nlinarith
  have hdiff_pos : 0 < uacgPrimePowY 3 m α ^ 2 - (uacgPrimePowX 3 m α - 2 * s) ^ 2 := by nlinarith
  have hlt : uacgPrimePowX 3 m α - 2 * s < uacgPrimePowY 3 m α := by nlinarith
  dsimp only [s] at hlt; linarith

/-- At `α = 0`, `(uacgPrimePowX p m 0 - uacgPrimePowY p m 0) / 2 < 0` for all `p ≥ 3`, `m ≥ 1`. -/
theorem uacgPrimePow_negRoot_lt_zero_of_alpha_zero {p m : ℕ} (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    (uacgPrimePowX p m 0 - uacgPrimePowY p m 0) / 2 < 0 := by
  have hy_pos : 0 < uacgPrimePowY p m 0 := uacgPrimePowY_pos hp3 (by norm_num)
  have hpm := pow_real_eq_mul_pow_pred (p := p) hm
  have hp3_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hy_sq : uacgPrimePowY p m 0 ^ 2 = (1 - (p ^ m : ℝ)) ^ 2 + 4 * (p ^ (m - 1) : ℝ) := by
    rw [uacgPrimePowY_def]; simpa using Real.sq_sqrt (by positivity)
  have hdiff : uacgPrimePowY p m 0 ^ 2 - uacgPrimePowX p m 0 ^ 2 =
      4 * (p ^ (m - 1) : ℝ) * ((p ^ m : ℝ) - (p ^ (m - 1) : ℝ)) := by
    rw [hy_sq, uacgPrimePowX_def]; ring
  have hK_pos : (0 : ℝ) < p ^ (m - 1) := by positivity
  have hsub_pos : 0 < (p ^ m : ℝ) - (p ^ (m - 1) : ℝ) := by nlinarith [hpm]
  have hdiff_pos : 0 < uacgPrimePowY p m 0 ^ 2 - uacgPrimePowX p m 0 ^ 2 := hdiff ▸ by positivity
  nlinarith

/-- **Corollary 3.1**: Exact $A_\alpha$-energy of `unitaryAdditionCayleyGraph (p ^ m)` for
odd prime `p ≥ 3`, `m ≥ 1`, and `α ∈ [0, 1)`. -/
theorem alphaEnergy_uacg_primePow {p m : ℕ} [NeZero (p ^ m)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy (unitaryAdditionCayleyGraph (p ^ m)) α =
      (3 * (p ^ m : ℝ) - 5 * (p ^ (m - 1) : ℝ) - (p : ℝ) - 1) / 2 + (α / (2 * (p : ℝ))) *
          (-3 * (p ^ (m + 1) : ℝ) + 9 * (p ^ m : ℝ) - 4 * (p ^ (m - 1) : ℝ) +
            (p : ℝ) ^ 2 - 2 * (p : ℝ) + 1) +
        (((p : ℝ) - 1) / (2 * (p : ℝ))) * |((p ^ m : ℝ) - (p : ℝ)) * (1 - α) - α| +
        |(uacgPrimePowX p m α - uacgPrimePowY p m α) / 2 -
          α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ)| +
        |(uacgPrimePowX p m α + uacgPrimePowY p m α) / 2 -
          α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) / (p : ℝ)| := by
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpm := pow_real_eq_mul_pow_pred (p := p) hm
  have hK1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp.pos
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, uacgPrimePow_shift_eq hp hp3 hm α,
    convexAdjSpectrum_uacg_primePow hp hp3 hm hα.2.le]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    nsmul_eq_mul, Multiset.map_singleton, Multiset.sum_singleton]
  have hhalf (k : ℕ) (hk : 2 * ((p - k) / 2) + k = p) :
      (((p - k) / 2 : ℕ) : ℝ) = ((p : ℝ) - k) / 2 := by
    linarith [show (2 : ℝ) * (((p - k) / 2 : ℕ) : ℝ) + k = p by exact_mod_cast hk]
  rw [hhalf 3 (by omega), hhalf 1 (by omega), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_sub hK1, Nat.cast_pow, Nat.cast_one,
    abs_of_nonpos (uacgPrimePow_eig1_sub_shift_le_zero hp3 hm hα.1 hα.2.le),
    abs_of_nonpos (uacgPrimePow_eig3_sub_shift_le_zero hp3 hm hα.1 hα.2.le),
    abs_of_nonneg (uacgPrimePow_zero_le_eig4_sub_shift hp3 hm hα.1),
    show (p ^ (m - 1) : ℝ) * (((p : ℝ) - 2) * α + 1) - 1 - α * ((p ^ m : ℝ) - 1) * ((p : ℝ) - 1) /
        (p : ℝ) = (((p ^ m : ℝ) - (p : ℝ)) * (1 - α) - α) / (p : ℝ) by
      field_simp; rw [← hpm]; ring, abs_div, abs_of_pos hp_pos]
  field_simp; rw [show (p ^ (m + 1) : ℝ) = (p : ℝ) * (p ^ m : ℝ) by rw [pow_succ'], ← hpm]; ring

/-- Simplified $A_\alpha$-energy of `unitaryAdditionCayleyGraph (3 ^ m)` (`m ≥ 1`, `α ∈ [0, 1)`),
where the two quadratic eigenvalues straddle the average-degree shift. -/
theorem alphaEnergy_uacg_three_pow {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy (unitaryAdditionCayleyGraph (3 ^ m)) α =
      2 * (3 ^ (m - 1) : ℝ) - 2 + (α / 6) * (4 - 4 * (3 ^ (m - 1) : ℝ)) +
        (1 / 3 : ℝ) * |((3 ^ m : ℝ) - 3) * (1 - α) - α| + uacgPrimePowY 3 m α := by
  have hmain := alphaEnergy_uacg_primePow (by decide : Nat.Prime 3) (by decide) hm hα
  have hneg := abs_of_neg (sub_neg.mpr (uacgPrimePow_negRoot_lt_shift_of_three hm hα.2.le))
  have hpos := abs_of_pos (sub_pos.mpr
    (uacgPrimePow_shift_lt_posRoot (p := 3) (by decide) hm hα.1 hα.2.le))
  simp only [Nat.cast_ofNat] at hmain hpos
  have h3m : (3 : ℝ) * (3 : ℝ) ^ (m - 1) = (3 : ℝ) ^ m := by
    simpa using pow_real_eq_mul_pow_pred (p := 3) hm
  rw [hmain, hneg, hpos, show (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m by rw [pow_succ'], ← h3m]; ring

/-- Exact adjacency energy (`α = 0`) of `unitaryAdditionCayleyGraph (p ^ m)` for odd prime
`p ≥ 3` and `m ≥ 1`. -/
theorem alphaEnergy_uacg_primePow_zero {p m : ℕ} [NeZero (p ^ m)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hm : 1 ≤ m) :
    alphaEnergy (unitaryAdditionCayleyGraph (p ^ m)) 0 =
      (3 * (p ^ m : ℝ) - 5 * (p ^ (m - 1) : ℝ) - (p : ℝ) - 1) / 2 +
        (((p : ℝ) - 1) / (2 * (p : ℝ))) * ((p ^ m : ℝ) - (p : ℝ)) + uacgPrimePowY p m 0 := by
  have hmain := alphaEnergy_uacg_primePow hp hp3 hm (by simp : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
  have hneg := abs_of_neg (uacgPrimePow_negRoot_lt_zero_of_alpha_zero hp3 hm)
  have hpos : 0 < (uacgPrimePowX p m 0 + uacgPrimePowY p m 0) / 2 := by
    simpa using uacgPrimePow_shift_lt_posRoot hp3 hm (le_refl 0) (by norm_num)
  have hpm_le : (p : ℝ) ≤ (p ^ m : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) p
  rw [hmain]; simp only [zero_mul, zero_div, sub_zero, mul_one, add_zero,
    abs_of_nonneg (sub_nonneg.mpr hpm_le), hneg, abs_of_pos hpos]; ring

end PrimePowerEnergy

/-! ### 4. Remark 3.1: $A_\alpha$-Spectrum and $A_\alpha$-Energy of $G_n$ for Even $n$ -/

section EvenOrder

/-- Characteristic polynomial of `(SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ` factored over
`ZMod n` into Ramanujan-sum linear factors `X - C (c_n(a.val))`. -/
theorem unitaryCayleyGraph_adjMatrix_charpoly {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ).charpoly =
      ∏ a : ZMod n, (Polynomial.X - Polynomial.C (ZMod.intRamanujanSum n a.val : ℝ)) := by
  let c : Fin n → ℝ := fun j ↦ if IsUnit ((j : ℕ) : ZMod n) then 1 else 0
  have hcomp : Complex.ofReal ∘ c =
      fun j : Fin n ↦ if IsUnit ((j : ℕ) : ZMod n) then (1 : ℂ) else 0 := by
    ext j; simp only [Function.comp_apply, c]; split_ifs <;> simp
  have hrc : (Matrix.rowCirculant c).charpoly = ∏ r : Fin n,
      (Polynomial.X - Polynomial.C (ZMod.intRamanujanSum n (ZMod.finEquiv n r).val : ℝ)) := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [← Matrix.charpoly_map (Matrix.rowCirculant c) Complex.ofRealHom]
    change ((Matrix.rowCirculant c).map Complex.ofReal).charpoly = _
    rw [Matrix.rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mul,
      Matrix.charpoly_diagonal, Polynomial.map_prod]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [hcomp, unitaryCayleyGraph_eigenvalues_eq_ramanujanSum_val, show (ZMod.finEquiv n r).val =
      r.val by rw [ZMod.finEquiv_apply, ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]]; simp
  rw [← Matrix.charpoly_reindex (ZMod.finEquiv n).toEquiv.symm,
    unitaryCayleyGraph_adjMatrix_eq_rowCirculant hn ℝ, hrc]
  exact Fintype.prod_equiv (ZMod.finEquiv n).toEquiv _ _ fun _ ↦ rfl

/-- The multiset of eigenvalues of `(SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ` equals
the multiset of Ramanujan sums `(ZMod.intRamanujanSum n a.val : ℝ)` over `a : ZMod n`. -/
theorem unitaryCayleyGraph_adjMatrix_roots {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ).charpoly.roots =
      Finset.univ.val.map (fun a : ZMod n ↦ (ZMod.intRamanujanSum n a.val : ℝ)) := by
  rw [unitaryCayleyGraph_adjMatrix_charpoly hn, Polynomial.roots_prod _ _
      (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦
        Polynomial.monic_X_sub_C _).ne_zero]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- **Remark 3.1 (spectrum)**: For even `n ≥ 2`, `convexAdjSpectrum` of
`unitaryAdditionCayleyGraph n` maps `unitaryCayleyGraph n` eigenvalues by `α*φ(n) + (1-α)*μ`. -/
theorem convexAdjSpectrum_uacg_of_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    (α : ℝ) : (unitaryAdditionCayleyGraph n).convexAdjSpectrum α =
      ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℝ).charpoly.roots.map
        (fun μ ↦ α * (n.totient : ℝ) + (1 - α) * μ) := by
  rw [isRegularOfDegree_convexAdjSpectrum_eq (isRegularOfDegree_uacg_of_even hn heven) α,
    (uacgIsoUnitaryCayleyOfEven hn heven).charpoly_adjMatrix_eq ℝ]

/-- **Remark 3.1 (Ramanujan-sum form)**: For even `n ≥ 2`, `convexAdjSpectrum` of
`unitaryAdditionCayleyGraph n` maps `a : ZMod n` to `α * n.totient + (1 - α) * c_n(a.val)`. -/
theorem convexAdjSpectrum_uacg_of_even_eq_ramanujanSum {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (heven : Even n) (α : ℝ) :
    (unitaryAdditionCayleyGraph n).convexAdjSpectrum α = Finset.univ.val.map (fun a : ZMod n ↦
        α * (n.totient : ℝ) + (1 - α) * (ZMod.intRamanujanSum n a.val : ℝ)) := by
  rw [convexAdjSpectrum_uacg_of_even hn heven α, unitaryCayleyGraph_adjMatrix_roots hn,
    Multiset.map_map]; rfl

/-- **Remark 3.1 (energy)**: For even `n ≥ 2` and `α ∈ [0, 1)`, the $A_\alpha$-energy of
`unitaryAdditionCayleyGraph n` equals `2 ^ n.primeFactors.card * (1 - α) * n.totient`. -/
theorem alphaEnergy_uacg_of_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy (unitaryAdditionCayleyGraph n) α =
      (2 : ℝ) ^ n.primeFactors.card * (1 - α) * (n.totient : ℝ) := by
  rw [iso_alphaEnergy_eq (uacgIsoUnitaryCayleyOfEven hn heven) α,
    isRegularOfDegree_alphaEnergy_eq (isRegularOfDegree_unitaryCayleyGraph hn) hα.2.le,
    unitaryCayleyGraph_energy_eq hn]; ring

end EvenOrder

end Papers.arxiv_2304_02905
