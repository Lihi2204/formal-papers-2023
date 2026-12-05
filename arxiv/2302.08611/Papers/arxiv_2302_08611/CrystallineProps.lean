module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08611.Crystalline

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Ring

/-!
# Degree Bounds and Frobenius Invariance for Crystalline Characteristic Polynomials

This module proves two fundamental algebraic properties of `charpolyLPoly φ u` from
`Papers.arxiv_2302_08611.Crystalline`:

* **Pink's coefficient degree bound** (`natDegree_coeff_charpolyLPoly_le`, `main.tex:365`):
  every coefficient `a_t` satisfies `r * deg_y(a_t) ≤ deg_τ(u) * (r - t)`.
* **Frobenius invariance** (`polyFrob_charpolyLPoly`): left multiplication by `τ` on `L{τ} τ`
  yields `P * M^{[1]} = M * P` with `det P ≠ 0`, implying `charpolyLPoly φ u ∈ F[y][Z]`.
* The canonical pullback `crysCharpolyA φ u ∈ F[x][Z]`, which is monic of degree `r` and maps to
  `charpolyW φ u` and `charpolyWk φ k u` under `ι` and `ι_k`.
-/

public section

noncomputable section

open Polynomial TauCeti

namespace Papers.arxiv_2302_08611

section CrystallineProperties

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-! ### Pink's Coefficient Degree Bound on `charpolyLPoly` -/

/-- Entry-wise degree bound for the matrix of `u^*` on `ℬ`:
whenever `M j i ≠ 0`, `j + 1 + r * deg(M j i) ≤ i + 1 + deg_τ(u)`. -/
theorem endoMatrix_natDegree_bound (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (i j : Fin r) (hji : endoMatrix φ u j i ≠ 0) :
    j.1 + 1 + (endoMatrix φ u j i).natDegree * r ≤ i.1 + 1 + skewNatDegree u.1 := by
  have hexp : endoSkewMod φ u (tauBasisElem φ i) =
      ∑ k : Fin r, endoMatrix φ u k i • tauBasisElem φ k := by
    have hrepr := (canonicalBasisSkew φ).sum_repr (endoSkewMod φ u (tauBasisElem φ i))
    rw [← hrepr]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [canonicalBasisSkew_apply, endoMatrix_apply]
  have hval : tau ^ (i.1 + 1) * u.1 =
      ∑ k : Fin r, (endoMatrix φ u k i • tauBasisElem φ k).val := by
    have := congrArg SkewTauMod.val hexp
    simpa only [endoSkewMod_apply_val, tauBasisElem_val, SkewTauMod.val_finsetSum] using this
  classical
  set S : Finset (Fin r) := Finset.univ.filter (fun k => endoMatrix φ u k i ≠ 0)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
  set degFn : Fin r → ℕ := fun k => k.1 + 1 + (endoMatrix φ u k i).natDegree * r
  obtain ⟨k₀, hk₀S, hk₀max⟩ := Finset.exists_max_image S degFn ⟨j, hjS⟩
  have hk₀ne : endoMatrix φ u k₀ i ≠ 0 := (Finset.mem_filter.mp hk₀S).2
  have hdeg_strict : ∀ k ∈ S, k ≠ k₀ → degFn k < degFn k₀ := by
    intro k hk hne_k
    refine lt_of_le_of_ne (hk₀max k hk) fun heq => hne_k ?_
    have hsub : k.1 + (endoMatrix φ u k i).natDegree * r =
        k₀.1 + (endoMatrix φ u k₀ i).natDegree * r := by
      dsimp [degFn] at heq; omega
    have hmod := congrArg (· % r) hsub
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k₀.2] at hmod
    exact Fin.ext hmod
  have hcoeff : (tau ^ (i.1 + 1) * u.1).coeff (degFn k₀) ≠ 0 := by
    rw [hval, OreExtension.finsetSum_coeff, Finset.sum_eq_single k₀]
    · have hne0 : (endoMatrix φ u k₀ i • tauBasisElem φ k₀).val ≠ 0 := by
        intro hz
        have hd := skewNatDegree_smul_tauBasisElem φ k₀ hk₀ne
        rw [hz, skewNatDegree_zero] at hd
        omega
      have hdeg0 : skewNatDegree (endoMatrix φ u k₀ i • tauBasisElem φ k₀).val = degFn k₀ :=
        skewNatDegree_smul_tauBasisElem φ k₀ hk₀ne
      rw [← hdeg0, ← skewLeadingCoeff_eq]
      exact skewLeadingCoeff_eq_zero.not.mpr hne0
    · intro k _ hne_k
      by_cases hki : endoMatrix φ u k i = 0
      · simp [hki]
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
        have hlt : skewNatDegree (endoMatrix φ u k i • tauBasisElem φ k).val < degFn k₀ := by
          rw [skewNatDegree_smul_tauBasisElem φ k hki]
          exact hdeg_strict k hkS hne_k
        exact coeff_eq_zero_of_skewNatDegree_lt hlt
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle1 : degFn j ≤ degFn k₀ := hk₀max j hjS
  have hle2 : degFn k₀ ≤ skewNatDegree (tau ^ (i.1 + 1) * u.1) :=
    le_skewNatDegree_of_ne_zero hcoeff
  have hle3 : skewNatDegree (tau ^ (i.1 + 1) * u.1) ≤ i.1 + 1 + skewNatDegree u.1 :=
    skewNatDegree_tau_pow_mul_le u.1 (i.1 + 1)
  exact le_trans hle1 (le_trans hle2 hle3)

private theorem charmatrix_prod_coeff_deg_bound (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (σ : Equiv.Perm (Fin r)) (s : Finset (Fin r)) :
    ∀ t : ℕ, ((∏ i ∈ s, Matrix.charmatrix (endoMatrix φ u) (σ i) i).coeff t ≠ 0) →
      t ≤ s.card ∧
        ((∏ i ∈ s, Matrix.charmatrix (endoMatrix φ u) (σ i) i).coeff t).natDegree * r +
          ∑ i ∈ s, (σ i).1 ≤ skewNatDegree u.1 * (s.card - t) + ∑ i ∈ s, i.1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t ht
    rw [Finset.prod_empty] at ht ⊢
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · simp only [Polynomial.coeff_one, ht0, ↓reduceIte] at ht
      exact absurd rfl ht
  | insert a s ha ih =>
    intro t ht
    rw [Finset.prod_insert ha] at ht ⊢
    set Q : L[X][X] := ∏ i ∈ s, Matrix.charmatrix (endoMatrix φ u) (σ i) i
    by_cases hfix : σ a = a
    · have hch : Matrix.charmatrix (endoMatrix φ u) (σ a) a =
          Polynomial.X - Polynomial.C (endoMatrix φ u a a) := by
        rw [hfix, Matrix.charmatrix_apply_eq]
      rw [hch, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at ht ⊢
      have hX : (Polynomial.X * Q).coeff t = if t = 0 then 0 else Q.coeff (t - 1) := by
        cases t with
        | zero => simp
        | succ t' => simp
      rw [hX] at ht ⊢
      have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hsum_σ : ∑ i ∈ insert a s, (σ i).1 = a.1 + ∑ i ∈ s, (σ i).1 := by
        rw [Finset.sum_insert ha, hfix]
      have hsum_id : ∑ i ∈ insert a s, i.1 = a.1 + ∑ i ∈ s, i.1 := Finset.sum_insert ha
      have hcases :
          (∃ ht1 : 1 ≤ t, Q.coeff (t - 1) ≠ 0) ∨
          (endoMatrix φ u a a ≠ 0 ∧ Q.coeff t ≠ 0) := by
        by_cases h2 : endoMatrix φ u a a * Q.coeff t = 0
        · left
          rw [h2, sub_zero] at ht
          cases t with
          | zero => simp at ht
          | succ t' => exact ⟨Nat.succ_pos _, by simpa using ht⟩
        · right
          exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
      have ht_le : t ≤ s.card + 1 := by
        rcases hcases with ⟨ht1, hq⟩ | ⟨_, hq⟩
        · have := (ih (t - 1) hq).1; omega
        · have := (ih t hq).1; omega
      refine ⟨by omega, ?_⟩
      rw [hcard, hsum_σ, hsum_id]
      have hsub_le :
          ((if t = 0 then 0 else Q.coeff (t - 1)) - endoMatrix φ u a a * Q.coeff t).natDegree ≤
          max (if t = 0 then 0 else Q.coeff (t - 1)).natDegree
              (endoMatrix φ u a a * Q.coeff t).natDegree :=
        Polynomial.natDegree_sub_le _ _
      have hdeg1 : (if t = 0 then (0 : L[X]) else Q.coeff (t - 1)).natDegree * r +
          (a.1 + ∑ i ∈ s, (σ i).1) ≤
          skewNatDegree u.1 * (s.card + 1 - t) + (a.1 + ∑ i ∈ s, i.1) := by
        split_ifs with ht0
        · simp only [Polynomial.natDegree_zero, zero_mul, zero_add]
          rcases hcases with ⟨ht1, _⟩ | ⟨_, hq⟩
          · omega
          · have hih := (ih t hq).2
            have : s.card - t ≤ s.card + 1 - t := by omega
            have := Nat.mul_le_mul_left (skewNatDegree u.1) this
            omega
        · by_cases hq : Q.coeff (t - 1) = 0
          · rw [hq, Polynomial.natDegree_zero, zero_mul, zero_add]
            rcases hcases with ⟨_, hq'⟩ | ⟨_, hq'⟩
            · exact absurd hq hq'
            · have hih := (ih t hq').2
              have : s.card - t ≤ s.card + 1 - t := by omega
              have := Nat.mul_le_mul_left (skewNatDegree u.1) this
              omega
          · have hih := (ih (t - 1) hq).2
            have heq : s.card + 1 - t = s.card - (t - 1) := by omega
            rw [heq]
            omega
      have hdeg2 : (endoMatrix φ u a a * Q.coeff t).natDegree * r +
          (a.1 + ∑ i ∈ s, (σ i).1) ≤
          skewNatDegree u.1 * (s.card + 1 - t) + (a.1 + ∑ i ∈ s, i.1) := by
        by_cases h2 : endoMatrix φ u a a * Q.coeff t = 0
        · rw [h2, Polynomial.natDegree_zero, zero_mul, zero_add]
          rcases hcases with ⟨ht1, hq⟩ | ⟨hm, hq⟩
          · have hih := (ih (t - 1) hq).2
            have heq : s.card + 1 - t = s.card - (t - 1) := by omega
            rw [heq]
            omega
          · exact absurd (mul_ne_zero hm hq) (not_not.mpr h2)
        · have hm : endoMatrix φ u a a ≠ 0 := left_ne_zero_of_mul h2
          have hq : Q.coeff t ≠ 0 := right_ne_zero_of_mul h2
          have hih := ih t hq
          have hentry := endoMatrix_natDegree_bound φ u a a hm
          have hmul : (endoMatrix φ u a a * Q.coeff t).natDegree ≤
              (endoMatrix φ u a a).natDegree + (Q.coeff t).natDegree :=
            Polynomial.natDegree_mul_le
          have hmul_r := Nat.mul_le_mul_right r hmul
          rw [add_mul] at hmul_r
          have hstep : s.card + 1 - t = (s.card - t) + 1 := by omega
          rw [hstep, mul_add, mul_one]
          omega
      rcases le_total (if t = 0 then (0 : L[X]) else Q.coeff (t - 1)).natDegree
          (endoMatrix φ u a a * Q.coeff t).natDegree with hmax | hmax
      · rw [max_eq_right hmax] at hsub_le
        have := Nat.mul_le_mul_right r hsub_le
        omega
      · rw [max_eq_left hmax] at hsub_le
        have := Nat.mul_le_mul_right r hsub_le
        omega
    · have hch : Matrix.charmatrix (endoMatrix φ u) (σ a) a =
          -Polynomial.C (endoMatrix φ u (σ a) a) :=
        Matrix.charmatrix_apply_ne (endoMatrix φ u) (σ a) a hfix
      rw [hch, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul] at ht ⊢
      have h2 : endoMatrix φ u (σ a) a * Q.coeff t ≠ 0 := neg_ne_zero.mp ht
      have hm : endoMatrix φ u (σ a) a ≠ 0 := left_ne_zero_of_mul h2
      have hq : Q.coeff t ≠ 0 := right_ne_zero_of_mul h2
      have hih := ih t hq
      have hentry := endoMatrix_natDegree_bound φ u a (σ a) hm
      have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      refine ⟨by omega, ?_⟩
      rw [hcard, Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.natDegree_neg]
      have hmul : (endoMatrix φ u (σ a) a * Q.coeff t).natDegree ≤
          (endoMatrix φ u (σ a) a).natDegree + (Q.coeff t).natDegree :=
        Polynomial.natDegree_mul_le
      have hmul_r := Nat.mul_le_mul_right r hmul
      rw [add_mul] at hmul_r
      have hstep : s.card + 1 - t = (s.card - t) + 1 := by omega
      rw [hstep, mul_add, mul_one]
      omega

/-- **Pink's coefficient degree bound** (`main.tex:365`, citing `[endomorphismpink, Prop. 4.3]`):
every coefficient `a_t` of `charpolyLPoly φ u` satisfies `r * deg_y(a_t) ≤ deg_τ(u) * (r - t)`. -/
theorem natDegree_coeff_charpolyLPoly_le (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (t : ℕ) :
    ((charpolyLPoly φ u).coeff t).natDegree * r ≤ skewNatDegree u.1 * (r - t) := by
  classical
  rw [charpolyLPoly_eq, Matrix.charpoly, Matrix.det_apply]
  change ((Polynomial.lcoeff L[X] t)
    (∑ x : Equiv.Perm (Fin r),
      Equiv.Perm.sign x • ∏ i : Fin r, Matrix.charmatrix (endoMatrix φ u) (x i) i)).natDegree * r
    ≤ skewNatDegree u.1 * (r - t)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hbound : ∀ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ •
          ∏ i : Fin r, Matrix.charmatrix (endoMatrix φ u) (σ i) i).coeff t).natDegree * r ≤
        skewNatDegree u.1 * (r - t) := by
    intro σ
    rw [AddMonoidAlgebra.coeff_smul_apply]
    have hsign : (Equiv.Perm.sign σ •
        (∏ i : Fin r, Matrix.charmatrix (endoMatrix φ u) (σ i) i).coeff t).natDegree =
        ((∏ i : Fin r, Matrix.charmatrix (endoMatrix φ u) (σ i) i).coeff t).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign]
    by_cases h0 : (∏ i : Fin r, Matrix.charmatrix (endoMatrix φ u) (σ i) i).coeff t = 0
    · simp [h0]
    · have h := (charmatrix_prod_coeff_deg_bound φ u σ Finset.univ t h0).2
      have hsum : ∑ i : Fin r, (σ i).1 = ∑ i : Fin r, i.1 :=
        Equiv.sum_comp σ (fun i : Fin r => i.1)
      rw [Finset.card_univ, Fintype.card_fin, hsum] at h
      omega
  have hsum_deg : ∀ (S : Finset (Equiv.Perm (Fin r))) (f : Equiv.Perm (Fin r) → L[X]),
      (∀ σ ∈ S, (f σ).natDegree * r ≤ skewNatDegree u.1 * (r - t)) →
      (∑ σ ∈ S, f σ).natDegree * r ≤ skewNatDegree u.1 * (r - t) := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | insert σ S hσ ihS =>
      rw [Finset.sum_insert hσ]
      have hadd := Polynomial.natDegree_add_le (f σ) (∑ τ ∈ S, f τ)
      have h1 := hf σ (Finset.mem_insert_self _ _)
      have h2 := ihS fun τ hτ => hf τ (Finset.mem_insert_of_mem hτ)
      rcases le_total (f σ).natDegree (∑ τ ∈ S, f τ).natDegree with hm | hm
      · rw [max_eq_right hm] at hadd
        exact le_trans (Nat.mul_le_mul_right r hadd) h2
      · rw [max_eq_left hm] at hadd
        exact le_trans (Nat.mul_le_mul_right r hadd) h1
  exact hsum_deg Finset.univ _ fun σ _ => hbound σ

/-! ### Frobenius Invariance of `charpolyLPoly` (`charpolyLPoly φ u ∈ F[y][Z]`) -/

/-- Left multiplication by `τ` on `L{τ} τ`: a `polyFrob F L 1`-semilinear map commuting with
every `u^*`. -/
def leftMulTau (φ : DrinfeldModule F L γ r) (v : SkewTauMod φ) : SkewTauMod φ where
  val := tau * v.val
  coeff_zero := by
    rw [OreExtension.coeff_X_mul_zero, SigmaDerivation.coe_zero, Pi.zero_apply]

@[simp]
theorem leftMulTau_val (φ : DrinfeldModule F L γ r) (v : SkewTauMod φ) :
    (leftMulTau φ v).val = tau * v.val := by
  rfl

theorem leftMulTau_add (φ : DrinfeldModule F L γ r) (v w : SkewTauMod φ) :
    leftMulTau φ (v + w) = leftMulTau φ v + leftMulTau φ w := by
  apply SkewTauMod.ext
  simp [mul_add]

theorem leftMulTau_sum (φ : DrinfeldModule F L γ r) {ι : Type*} (s : Finset ι)
    (f : ι → SkewTauMod φ) :
    leftMulTau φ (∑ i ∈ s, f i) = ∑ i ∈ s, leftMulTau φ (f i) := by
  apply SkewTauMod.ext
  simp [SkewTauMod.val_finsetSum, Finset.mul_sum]

theorem leftMulTau_smul [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (f : L[X]) (v : SkewTauMod φ) :
    leftMulTau φ (f • v) = polyFrob F L 1 f • leftMulTau φ v := by
  apply SkewTauMod.ext
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_smul, map_add, add_smul, leftMulTau_add]
    simp only [SkewTauMod.val_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | monomial k c =>
    rw [leftMulTau_val, SkewTauMod.val_smul_monomial, ← mul_assoc, ← mul_assoc,
      tau_mul_C, mul_assoc, mul_assoc]
    have hpf : polyFrob F L 1 (Polynomial.monomial k c) =
        Polynomial.monomial k (c ^ Fintype.card F) := by
      ext j
      rw [coeff_polyFrob, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases hkj : k = j
      · subst hkj
        simp [frobZPow_one, frobEquiv_apply]
      · simp [hkj]
    rw [hpf, SkewTauMod.val_smul_monomial, leftMulTau_val]
    simp only [mul_assoc]

theorem leftMulTau_endo (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (v : SkewTauMod φ) :
    leftMulTau φ (endoSkewMod φ u v) = endoSkewMod φ u (leftMulTau φ v) := by
  apply SkewTauMod.ext
  simp [mul_assoc]

private theorem X_smul_tau_eq [FiniteDimensional F L] (φ : DrinfeldModule F L γ r) :
    ((Polynomial.X : L[X]) • tauBasisElem φ ⟨0, φ.rank_pos⟩).val =
      ∑ i ∈ Finset.range (r + 1),
        (OreExtension.C (frobZPow F L 1 (φ.coeff i)) : SkewRing F L) * tau ^ (i + 1) := by
  rw [SkewTauMod.val_smul_X, tauBasisElem_val, zero_add, pow_one, φ.phiX_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc, tau_mul_C, mul_assoc, ← pow_succ',
    frobZPow_one, frobEquiv_apply]

private theorem finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

private def leftMulTauMatrix (φ : DrinfeldModule F L γ r) : Matrix (Fin r) (Fin r) L[X] :=
  Matrix.of fun i j => (canonicalBasisSkew φ).repr (leftMulTau φ (tauBasisElem φ j)) i

private theorem leftMulTauMatrix_mul_matFrob [FiniteDimensional F L]
    (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    leftMulTauMatrix φ * matFrob F L 1 (endoMatrix φ u) =
      endoMatrix φ u * leftMulTauMatrix φ := by
  apply Matrix.ext; intro i j
  have hcomm := congrArg (fun v => (canonicalBasisSkew φ).repr v i)
    (leftMulTau_endo φ u (tauBasisElem φ j))
  have hlhs : leftMulTau φ (endoSkewMod φ u (tauBasisElem φ j)) =
      ∑ k : Fin r, (polyFrob F L 1 (endoMatrix φ u k j)) • leftMulTau φ (tauBasisElem φ k) := by
    have hrepr := (canonicalBasisSkew φ).sum_repr (endoSkewMod φ u (tauBasisElem φ j))
    conv_lhs => rw [← hrepr]
    rw [leftMulTau_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [canonicalBasisSkew_apply, leftMulTau_smul, endoMatrix_apply]
  have hrhs : endoSkewMod φ u (leftMulTau φ (tauBasisElem φ j)) =
      ∑ k : Fin r, leftMulTauMatrix φ k j • endoSkewMod φ u (tauBasisElem φ k) := by
    have hrepr := (canonicalBasisSkew φ).sum_repr (leftMulTau φ (tauBasisElem φ j))
    conv_lhs => rw [← hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, canonicalBasisSkew_apply]
    rfl
  rw [hlhs, hrhs, map_sum, map_sum, finsupp_sum_apply, finsupp_sum_apply] at hcomm
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcomm
  simp only [Matrix.mul_apply, matFrob_apply]
  convert hcomm using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]; rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, endoMatrix_apply]

private theorem leftMulTauMatrix_col_lt (φ : DrinfeldModule F L γ r)
    (j : Fin r) (hj : j.1 + 1 < r) (i : Fin r) :
    leftMulTauMatrix φ i j = if i = ⟨j.1 + 1, hj⟩ then 1 else 0 := by
  have hlt : leftMulTau φ (tauBasisElem φ j) = tauBasisElem φ ⟨j.1 + 1, hj⟩ := by
    apply SkewTauMod.ext
    simp [pow_succ']
  change (canonicalBasisSkew φ).repr (leftMulTau φ (tauBasisElem φ j)) i = _
  rw [hlt, ← canonicalBasisSkew_apply φ ⟨j.1 + 1, hj⟩, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h : i = ⟨j.1 + 1, hj⟩
  · subst h; simp
  · have h' : ⟨j.1 + 1, hj⟩ ≠ i := Ne.symm h
    simp [h, h']

private theorem leftMulTauMatrix_top_right [FiniteDimensional F L]
    (φ : DrinfeldModule F L γ r) :
    leftMulTauMatrix φ ⟨0, φ.rank_pos⟩ ⟨r - 1, Nat.sub_lt φ.rank_pos Nat.one_pos⟩ =
      Polynomial.C ((frobZPow F L 1 (φ.coeff r))⁻¹) *
        (Polynomial.X - Polynomial.C (frobZPow F L 1 (φ.coeff 0))) := by
  set invDr : L := (frobZPow F L 1 (φ.coeff r))⁻¹
  have hDr : frobZPow F L 1 (φ.coeff r) ≠ 0 := fun hz =>
    φ.leadingCoeff_ne_zero ((frobZPow F L 1).injective (hz.trans (map_zero _).symm))
  set cvec : Fin r → L[X] := fun i =>
    if i.1 = 0 then
      Polynomial.C invDr * (Polynomial.X - Polynomial.C (frobZPow F L 1 (φ.coeff 0)))
    else
      -Polynomial.C (invDr * frobZPow F L 1 (φ.coeff i.1))
  have hexp : leftMulTau φ (tauBasisElem φ ⟨r - 1, Nat.sub_lt φ.rank_pos Nat.one_pos⟩) =
      ∑ i : Fin r, cvec i • canonicalBasisSkew φ i := by
    apply SkewTauMod.ext
    rw [SkewTauMod.val_finsetSum, leftMulTau_val, tauBasisElem_val,
      Nat.sub_add_cancel φ.rank_pos, ← pow_succ']
    have hx := X_smul_tau_eq φ
    rw [Finset.sum_range_succ] at hx
    have hmul : (OreExtension.C (frobZPow F L 1 (φ.coeff r)) : SkewRing F L) * tau ^ (r + 1) =
        ((Polynomial.X : L[X]) • tauBasisElem φ ⟨0, φ.rank_pos⟩).val -
          ∑ i : Fin r,
            (OreExtension.C (frobZPow F L 1 (φ.coeff i.1)) : SkewRing F L) * tau ^ (i.1 + 1) := by
      rw [hx, Fin.sum_univ_eq_sum_range (fun i =>
        (OreExtension.C (frobZPow F L 1 (φ.coeff i)) : SkewRing F L) * tau ^ (i + 1)) r,
        add_sub_cancel_left]
    have htau : (tau : SkewRing F L) ^ (r + 1) =
        OreExtension.C invDr * (((Polynomial.X : L[X]) • tauBasisElem φ ⟨0, φ.rank_pos⟩).val -
          ∑ i : Fin r,
            (OreExtension.C (frobZPow F L 1 (φ.coeff i.1)) : SkewRing F L) * tau ^ (i.1 + 1)) := by
      rw [← hmul, ← mul_assoc, ← OreExtension.C_mul, inv_mul_cancel₀ hDr, OreExtension.C_one,
        one_mul]
    rw [htau, mul_sub, Finset.mul_sum]
    have hsplit : ∑ i : Fin r, (cvec i • canonicalBasisSkew φ i).val =
        (cvec ⟨0, φ.rank_pos⟩ • tauBasisElem φ ⟨0, φ.rank_pos⟩).val +
          ∑ i ∈ Finset.univ.erase ⟨0, φ.rank_pos⟩, (cvec i • tauBasisElem φ i).val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, φ.rank_pos⟩)]
      simp only [canonicalBasisSkew_apply]
    rw [hsplit]
    have hterm0 : (cvec ⟨0, φ.rank_pos⟩ • tauBasisElem φ ⟨0, φ.rank_pos⟩).val =
        OreExtension.C invDr * ((Polynomial.X : L[X]) • tauBasisElem φ ⟨0, φ.rank_pos⟩).val -
          OreExtension.C invDr *
            (OreExtension.C (frobZPow F L 1 (φ.coeff 0)) * tau ^ (0 + 1)) := by
      simp only [cvec, ↓reduceIte, mul_sub, sub_smul, SkewTauMod.val_sub, mul_smul,
        SkewTauMod.val_smul_C, tauBasisElem_val]
    have hrest : ∑ i : Fin r, (OreExtension.C invDr : SkewRing F L) *
          (OreExtension.C (frobZPow F L 1 (φ.coeff i.1)) * tau ^ (i.1 + 1)) =
        OreExtension.C invDr * (OreExtension.C (frobZPow F L 1 (φ.coeff 0)) * tau ^ (0 + 1)) +
          ∑ i ∈ Finset.univ.erase (⟨0, φ.rank_pos⟩ : Fin r),
            (OreExtension.C invDr : SkewRing F L) *
              (OreExtension.C (frobZPow F L 1 (φ.coeff i.1)) * tau ^ (i.1 + 1)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, φ.rank_pos⟩ : Fin r))).symm
    rw [hterm0, hrest, sub_add_eq_sub_sub, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp only [cvec, hi0, ↓reduceIte, neg_smul, SkewTauMod.val_neg, SkewTauMod.val_smul_C,
      tauBasisElem_val, OreExtension.C_mul, mul_assoc]
  change (canonicalBasisSkew φ).repr _ ⟨0, φ.rank_pos⟩ = _
  rw [hexp, map_sum, finsupp_sum_apply, Finset.sum_eq_single ⟨0, φ.rank_pos⟩]
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
    simp [cvec]
  · intro i _ hi
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hi.symm, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem leftMulTauMatrix_det_ne_zero [FiniteDimensional F L]
    (φ : DrinfeldModule F L γ r) : (leftMulTauMatrix φ).det ≠ 0 := by
  classical
  have hr : 0 < r := φ.rank_pos
  let σ₀ : Equiv.Perm (Fin r) :=
    { toFun := fun j => if h : j.1 + 1 < r then ⟨j.1 + 1, h⟩ else ⟨0, hr⟩
      invFun := fun i =>
        if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
      left_inv := fun j => by
        ext
        by_cases h : j.1 + 1 < r
        · simp [h]
        · have hj : j.1 = r - 1 := by omega
          have hnot : ¬ (r - 1 + 1 < r) := by omega
          simp [hj, hnot]
      right_inv := fun i => by
        ext
        by_cases h : 0 < i.1
        · have hlt : i.1 - 1 + 1 < r := by omega
          simp [h, hlt]; omega
        · have hi : i.1 = 0 := by omega
          have hnot : ¬ (r - 1 + 1 < r) := by omega
          simp [hnot, hi] }
  rw [Matrix.det_apply, Finset.sum_eq_single σ₀]
  · have hprod : ∏ j : Fin r, leftMulTauMatrix φ (σ₀ j) j =
        leftMulTauMatrix φ ⟨0, hr⟩ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
      rw [Finset.prod_eq_single ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]
      · have hnot : ¬ (r - 1 + 1 < r) := by omega
        simp [σ₀, hnot]
      · intro j _ hj
        have hlt : j.1 + 1 < r := by
          have := j.2
          have : j.1 ≠ r - 1 := fun h => hj (Fin.ext h)
          omega
        have hσ : σ₀ j = ⟨j.1 + 1, hlt⟩ := by simp [σ₀, hlt]
        rw [hσ, leftMulTauMatrix_col_lt φ j hlt]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, leftMulTauMatrix_top_right]
    have hsign_ne : ∀ (p : L[X]), p ≠ 0 → Equiv.Perm.sign σ₀ • p ≠ 0 := by
      intro p hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h, hp]
    apply hsign_ne
    have hDr : frobZPow F L 1 (φ.coeff r) ≠ 0 := fun hz =>
      φ.leadingCoeff_ne_zero ((frobZPow F L 1).injective (hz.trans (map_zero _).symm))
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hDr)) (Polynomial.X_sub_C_ne_zero _)
  · intro σ _ hσne
    have hzero : ∏ j : Fin r, leftMulTauMatrix φ (σ j) j = 0 := by
      by_contra hprod_ne
      apply hσne
      ext j
      by_cases hlt : j.1 + 1 < r
      · have hj_ne : leftMulTauMatrix φ (σ j) j ≠ 0 :=
          fun hz => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) hz)
        rw [leftMulTauMatrix_col_lt φ j hlt] at hj_ne
        have heq : σ j = ⟨j.1 + 1, hlt⟩ := by
          by_contra hc
          simp only [hc, ↓reduceIte] at hj_ne
          exact hj_ne rfl
        simp [σ₀, hlt, heq]
      · have hj_val : j.1 = r - 1 := by omega
        have hj : j = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := Fin.ext hj_val
        have hzero_val : σ j = ⟨0, hr⟩ := by
          by_contra h0
          have hpos : 0 < (σ j).1 := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
          set k : Fin r := ⟨(σ j).1 - 1, by omega⟩
          have hklt : k.1 + 1 < r := by dsimp [k]; omega
          have hk_ne : leftMulTauMatrix φ (σ k) k ≠ 0 :=
            fun hz => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ k) hz)
          rw [leftMulTauMatrix_col_lt φ k hklt] at hk_ne
          have hσk : σ k = ⟨k.1 + 1, hklt⟩ := by
            by_contra hc
            simp only [hc, ↓reduceIte] at hk_ne
            exact hk_ne rfl
          have heq : σ k = σ j := Fin.ext (by rw [hσk]; dsimp [k]; omega)
          have hkj : k = j := σ.injective heq
          have hk_eq : k.1 = r - 1 := by rw [hkj, hj]
          omega
        simp [σ₀, hlt, hzero_val]
    rw [hzero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Frobenius invariance of `charpolyLPoly`**: applying `y`-coefficientwise `q`-Frobenius fixes
`charpolyLPoly φ u`. -/
theorem polyFrob_charpolyLPoly [FiniteDimensional F L]
    (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (charpolyLPoly φ u).map (polyFrob F L 1).toRingHom = charpolyLPoly φ u := by
  have hconj := leftMulTauMatrix_mul_matFrob φ u
  have hcm := Matrix.charmatrix_mul_map_C_of_mul_eq_mul hconj.symm
  have hdet := congrArg Matrix.det hcm
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hPdet : ((leftMulTauMatrix φ).map Polynomial.C).det =
      Polynomial.C (leftMulTauMatrix φ).det :=
    ((Polynomial.C : L[X] →+* L[X][X]).map_det (leftMulTauMatrix φ)).symm
  rw [hPdet] at hdet
  have hCne : (Polynomial.C (leftMulTauMatrix φ).det : L[X][X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (leftMulTauMatrix_det_ne_zero φ)
  have hcp : (endoMatrix φ u).charpoly = (matFrob F L 1 (endoMatrix φ u)).charpoly := by
    apply mul_right_cancel₀ hCne
    calc (endoMatrix φ u).charpoly * Polynomial.C (leftMulTauMatrix φ).det
        = Polynomial.C (leftMulTauMatrix φ).det * (matFrob F L 1 (endoMatrix φ u)).charpoly := hdet
      _ = (matFrob F L 1 (endoMatrix φ u)).charpoly * Polynomial.C (leftMulTauMatrix φ).det :=
          mul_comm _ _
  have hmat : matFrob F L 1 (endoMatrix φ u) =
      (endoMatrix φ u).map (polyFrob F L 1).toRingHom := by
    apply Matrix.ext; intro i j
    rw [Matrix.map_apply, matFrob_apply]
    rfl
  rw [charpolyLPoly_eq, ← Matrix.charpoly_map, ← hmat, ← hcp]

/-- Every coefficient of `charpolyLPoly φ u` belongs to `F[y] = range (embedAtoLPoly F L)`. -/
theorem coeff_charpolyLPoly_mem_range [FiniteDimensional F L]
    (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (k : ℕ) :
    (charpolyLPoly φ u).coeff k ∈ Set.range (embedAtoLPoly F L) := by
  have hfix : polyFrob F L 1 ((charpolyLPoly φ u).coeff k) = (charpolyLPoly φ u).coeff k := by
    have h := congrArg (fun P : L[X][X] => P.coeff k) (polyFrob_charpolyLPoly φ u)
    rw [Polynomial.coeff_map] at h
    exact h
  set f : L[X] := (charpolyLPoly φ u).coeff k
  have hcoeff : ∀ j : ℕ, ∃ a : F, algebraMap F L a = f.coeff j := by
    intro j
    have hj : frobZPow F L 1 (f.coeff j) = f.coeff j := by
      have := congrArg (fun g : L[X] => g.coeff j) hfix
      simpa only [coeff_polyFrob] using this
    exact (frobZPow_eq_self_iff (f.coeff j)).mp hj
  choose a ha using hcoeff
  refine ⟨∑ j ∈ f.support, Polynomial.monomial j (a j), ?_⟩
  ext j
  rw [coeff_embedAtoLPoly]
  have hsum : (∑ i ∈ f.support, Polynomial.monomial i (a i)).coeff j =
      ∑ i ∈ f.support, (Polynomial.monomial i (a i)).coeff j := by
    simpa only [Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff F j) (fun i => Polynomial.monomial i (a i)) f.support
  rw [hsum]
  by_cases hj : j ∈ f.support
  · rw [Finset.sum_eq_single j]
    · simp [ha j]
    · intro i _ hij
      rw [Polynomial.coeff_monomial]
      exact Finsupp.single_eq_of_ne hij.symm
    · intro h; exact absurd hj h
  · have hf0 : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [hf0]
    have hsum0 : (∑ i ∈ f.support, (Polynomial.monomial i (a i)).coeff j) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne fun h => hj (h ▸ hi)
    rw [hsum0, map_zero]

private def pullCharpolyCoeff [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (u : DrinfeldEnd φ) (k : ℕ) : F[X] :=
  Classical.choose (Set.mem_range.mp (coeff_charpolyLPoly_mem_range φ u k))

private theorem pullCharpolyCoeff_spec [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (u : DrinfeldEnd φ) (k : ℕ) :
    embedAtoLPoly F L (pullCharpolyCoeff φ u k) = (charpolyLPoly φ u).coeff k :=
  Classical.choose_spec (Set.mem_range.mp (coeff_charpolyLPoly_mem_range φ u k))

/-- The unique pullback of `charpolyLPoly φ u` to `F[x][Z]`, proved equal to the reduced
characteristic polynomial `drinfeldCharpoly φ u` in `ReducedCharpoly.lean`
(Theorem 3, `main.tex:729-732`). -/
def crysCharpolyA [FiniteDimensional F L] (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    F[X][X] :=
  ∑ k ∈ (charpolyLPoly φ u).support, Polynomial.monomial k (pullCharpolyCoeff φ u k)

theorem map_crysCharpolyA [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (u : DrinfeldEnd φ) :
    (crysCharpolyA φ u).map (embedAtoLPoly F L).toRingHom = charpolyLPoly φ u := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  change ((crysCharpolyA φ u).map (embedAtoLPoly F L).toRingHom).coeff k =
    (charpolyLPoly φ u).coeff k
  rw [Polynomial.coeff_map, crysCharpolyA]
  have hsum : (∑ i ∈ (charpolyLPoly φ u).support,
      Polynomial.monomial i (pullCharpolyCoeff φ u i)).coeff k =
      ∑ i ∈ (charpolyLPoly φ u).support,
        (Polynomial.monomial i (pullCharpolyCoeff φ u i)).coeff k := by
    simpa only [Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff F[X] k)
        (fun i => Polynomial.monomial i (pullCharpolyCoeff φ u i))
        (charpolyLPoly φ u).support
  rw [hsum]
  by_cases hk : k ∈ (charpolyLPoly φ u).support
  · rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      exact pullCharpolyCoeff_spec φ u k
    · intro i _ hik
      rw [Polynomial.coeff_monomial]
      exact Finsupp.single_eq_of_ne hik.symm
    · intro h; exact absurd hk h
  · have h0 : (charpolyLPoly φ u).coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [h0]
    have hsum0 : (∑ i ∈ (charpolyLPoly φ u).support,
        (Polynomial.monomial i (pullCharpolyCoeff φ u i)).coeff k) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne fun h => hk (h ▸ hi)
    rw [hsum0, map_zero]

theorem crysCharpolyA_monic [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (u : DrinfeldEnd φ) : (crysCharpolyA φ u).Monic := by
  have hmon : ((crysCharpolyA φ u).map (embedAtoLPoly F L).toRingHom).Monic := by
    rw [map_crysCharpolyA, charpolyLPoly_eq]
    exact Matrix.charpoly_monic _
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  apply embedAtoLPoly_injective (F := F) (L := L)
  rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, map_one,
    ← Polynomial.natDegree_map_eq_of_injective (embedAtoLPoly_injective (F := F) (L := L))]
  exact hmon.leadingCoeff

theorem crysCharpolyA_natDegree [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (u : DrinfeldEnd φ) : (crysCharpolyA φ u).natDegree = r := by
  have hdeg : ((crysCharpolyA φ u).map (embedAtoLPoly F L).toRingHom).natDegree = r := by
    rw [map_crysCharpolyA, charpolyLPoly_eq, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rwa [Polynomial.natDegree_map_eq_of_injective (embedAtoLPoly_injective (F := F) (L := L))] at hdeg

theorem map_iotaW_crysCharpolyA [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (u : DrinfeldEnd φ) :
    (crysCharpolyA φ u).map (iotaW γ).toRingHom = charpolyW φ u := by
  rw [charpolyW_eq_map_charpolyLPoly, ← map_crysCharpolyA, Polynomial.map_map, iotaW_toRingHom]

theorem map_iotaK_crysCharpolyA [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (k : ℕ) (u : DrinfeldEnd φ) :
    (crysCharpolyA φ u).map (iotaK γ k).toRingHom = charpolyWk φ k u := by
  rw [charpolyWk_eq_map_charpolyLPoly, ← map_crysCharpolyA, Polynomial.map_map, iotaK_toRingHom]

theorem natDegree_coeff_crysCharpolyA_le [FiniteDimensional F L] (φ : DrinfeldModule F L γ r)
    (u : DrinfeldEnd φ) (t : ℕ) :
    ((crysCharpolyA φ u).coeff t).natDegree * r ≤ skewNatDegree u.1 * (r - t) := by
  have h : ((charpolyLPoly φ u).coeff t).natDegree = ((crysCharpolyA φ u).coeff t).natDegree := by
    rw [← map_crysCharpolyA, Polynomial.coeff_map]
    change (embedAtoLPoly F L ((crysCharpolyA φ u).coeff t)).natDegree = _
    rw [embedAtoLPoly_apply]
    exact Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective _
  rw [← h]
  exact natDegree_coeff_charpolyLPoly_le φ u t

end CrystallineProperties

end Papers.arxiv_2302_08611
