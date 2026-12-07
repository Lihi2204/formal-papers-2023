module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v2),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Papers.arxiv_2305_19794.Defs
public import Papers.arxiv_2305_19794.BlockBridge
public import Papers.arxiv_2305_19794.AlgebraicLaws
public import Papers.arxiv_2305_19794.NonSquareRingDefs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# DK-STP Block-Constant Homomorphisms and Scaling Non-Isomorphism

Formalizes Sections 4.3–4.4 of Daizhan Cheng, *From DK-STP to Non-square General Linear Algebras
and General Linear Groups*, `arXiv:2305.19794v2` (`DKSTP-2.tex`,
lines 900–1014), under standard Lean axioms.

## Main declarations

* `pi1Hom`, `pi2Hom`, `pi1Hom_injective`, `pi2Hom_injective`, `pi1RangeEquivPi2Range`:
  block-constant embeddings `A ↦ J_s ⊗ A` and `A ↦ A ⊗ J_s` on `NonSquareRing m n F` and their
  range isomorphism.
* `rightPi1Hom`, `rightPi2Hom`, `rightPi1Hom_injective`, `rightPi2Hom_injective`,
  `rightPi1RangeEquivPi2Range`: right unweighted counterparts.
* `weightedPi1Hom`, `weightedPi1Hom_injective`, `weightedRightPi2Hom`,
  `weightedRightPi2Hom_injective`: surviving weighted block-constant homomorphisms.
* `exists_weighted_pi2_not_mul`, `exists_weightedRight_pi1_not_mul`, `isEmpty_ringEquiv_scale`:
  positive-weight non-multiplicativity witnesses and scaling non-isomorphism disproof.

## Source correspondence

* Section 4: `pi1Hom`, `pi2Hom`, `pi1RangeEquivPi2Range`,
  `isEmpty_ringEquiv_scale`.
* Section 4: `rightPi1Hom`, `rightPi2Hom`, `rightPi1RangeEquivPi2Range`,
  `weightedPi1Hom`, `weightedRightPi2Hom`, `exists_weighted_pi2_not_mul`,
  `exists_weightedRight_pi1_not_mul`.

## Formalization Notes

* In `DKSTP-2.tex` line 958, the concluding claim
  `R(m × n, F) ≃ R(sm × sn, F)` is false when `1 ≤ m`, `1 ≤ n`, `2 ≤ s`
  (`isEmpty_ringEquiv_scale`).
* In line 1013, the claim that all parts of Theorem `\label{t4.7}` hold for
  `R^w_{\ttimes}` and `R^w_{\btimes}` fails for `\pi_2` on `WeightedNonSquareRing w`
  (`exists_weighted_pi2_not_mul`) and `\pi_1` on `WeightedRightNonSquareRing w`
  (`exists_weightedRight_pi1_not_mul`).
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix

/-! ### 1. Block-constant homomorphisms, weighted failures, and non-isomorphism -/

section BlockConstantHoms

private lemma val_finProdFinEquiv {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b) : ℕ) = a.1 * n + b.1 := by simp [finProdFinEquiv]; ring

private lemma add_mul_div_left_assoc {u n a r : ℕ} (ha : 0 < a) :
    (u * (n * a) + r) / a = u * n + r / a := by
  rw [show u * (n * a) + r = r + a * (u * n) by ring, Nat.add_mul_div_left _ _ ha]; ring

private lemma add_mul_mod_left_assoc {u n a r : ℕ} : (u * (n * a) + r) % a = r % a := by
  rw [show u * (n * a) + r = r + a * (u * n) by ring, Nat.add_mul_mod_self_left]

private lemma sum_ite_mul_add_fin {F : Type*} [Semiring F] {s : ℕ} (hs : 0 < s) (x k : ℕ) :
    (∑ v : Fin s, if x = k * s + v.1 then (1 : F) else 0) = if x / s = k then 1 else 0 := by
  by_cases h : x / s = k
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]
    let v₀ : Fin s := ⟨x % s, Nat.mod_lt x hs⟩
    rw [Finset.sum_eq_single v₀]
    · have hx : x = k * s + v₀.1 := by
        dsimp [v₀]; conv_lhs => rw [← Nat.div_add_mod x s, h, mul_comm s k]
      exact ite_eq_left_iff.mpr fun h' ↦ (h' hx).elim
    · intro v _ hv; refine ite_eq_right_iff.mpr fun hx ↦ (hv (Fin.ext ?_)).elim
      have h1 : x = k * s + v₀.1 := by
        dsimp [v₀]; conv_lhs => rw [← Nat.div_add_mod x s, h, mul_comm s k]
      exact Nat.add_left_cancel (hx.symm.trans h1)
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun hx ↦ (h ?_).elim
    rw [hx, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt v.isLt, zero_add]

private lemma sum_ite_fin_mul_add {F : Type*} [Semiring F] {s n : ℕ} (hn : 0 < n) {x k : ℕ}
    (hx : x < s * n) (hk : k < n) :
    (∑ v : Fin s, if x = v.1 * n + k then (1 : F) else 0) = if x % n = k then 1 else 0 := by
  by_cases h : x % n = k
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]
    let v₀ : Fin s := ⟨x / n, (Nat.div_lt_iff_lt_mul hn).mpr (by linarith)⟩
    rw [Finset.sum_eq_single v₀]
    · have hx' : x = v₀.1 * n + k := by
        dsimp [v₀]; conv_lhs => rw [← Nat.div_add_mod x n, h, mul_comm n (x / n)]
      exact ite_eq_left_iff.mpr fun h' ↦ (h' hx').elim
    · intro v _ hv; refine ite_eq_right_iff.mpr fun hx' ↦ (hv (Fin.ext ?_)).elim
      have h1 : x = v₀.1 * n + k := by
        dsimp [v₀]; conv_lhs => rw [← Nat.div_add_mod x n, h, mul_comm n (x / n)]
      exact Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel (hx'.symm.trans h1))
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun hx' ↦ (h ?_).elim
    rw [hx', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Scaling identity for `weightedBridgeLeft`:
`weightedBridgeLeft w (s * n) (s * p) = I_s ⊗ weightedBridgeLeft w n p`. -/
theorem weightedBridgeLeft_mul_left {R : Type*} [Semiring R] (w : WeightFamily R)
    (s n p : ℕ) [NeZero s] :
    weightedBridgeLeft w (s * n) (s * p) =
      kroneckerReindex (1 : Matrix (Fin s) (Fin s) R) (weightedBridgeLeft w n p) := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hlcm : Nat.lcm (s * n) (s * p) = s * Nat.lcm n p := Nat.lcm_mul_left s n p
  have ha : Nat.lcm (s * n) (s * p) / (s * n) = Nat.lcm n p / n := by
    rw [hlcm, Nat.mul_div_mul_left _ _ hs]
  have hb : Nat.lcm (s * n) (s * p) / (s * p) = Nat.lcm n p / p := by
    rw [hlcm, Nat.mul_div_mul_left _ _ hs]
  have hdim : s * n * (Nat.lcm (s * n) (s * p) / (s * n)) = s * (n * (Nat.lcm n p / n)) := by
    rw [ha, mul_assoc]
  ext i j
  obtain ⟨⟨u₁, i₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨u₂, j₁⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, weightedBridgeLeft_apply,
    ← (finCongr hdim.symm).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hcast : ∀ (u : Fin s) (r : Fin (n * (Nat.lcm n p / n))),
      (finCongr hdim.symm (finProdFinEquiv (u, r))).divNat = finProdFinEquiv (u, r.divNat) ∧
      (Fin.cast (lcm_mul_div_eq (s * n) (s * p))
        (finCongr hdim.symm (finProdFinEquiv (u, r)))).divNat =
        finProdFinEquiv (u, (Fin.cast (lcm_mul_div_eq n p) r).divNat) ∧
      Fin.cast ha (finCongr hdim.symm (finProdFinEquiv (u, r))).modNat = r.modNat ∧
      Fin.cast hb (Fin.cast (lcm_mul_div_eq (s * n) (s * p))
        (finCongr hdim.symm (finProdFinEquiv (u, r)))).modNat =
        (Fin.cast (lcm_mul_div_eq n p) r).modNat := by
    intro u r
    have hr := r.isLt; have hlt : r.1 < p * (Nat.lcm n p / p) := (lcm_mul_div_eq n p) ▸ hr
    have hpa : 0 < Nat.lcm n p / n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
    have hpb : 0 < Nat.lcm n p / p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
    have hv : (finProdFinEquiv (u, r) : ℕ) = u.1 * (n * (Nat.lcm n p / n)) + r.1 :=
      val_finProdFinEquiv u r
    have hv' : (finProdFinEquiv (u, r) : ℕ) = u.1 * (p * (Nat.lcm n p / p)) + r.1 := by
      rw [hv]; exact congrArg (fun t ↦ u.1 * t + r.1) (lcm_mul_div_eq n p)
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext; simp only [Fin.divNat, finCongr_apply, Fin.val_cast, ha, hv, val_finProdFinEquiv]
      exact add_mul_div_left_assoc hpa
    · ext; simp only [Fin.divNat, finCongr_apply, Fin.val_cast, hb, hv', val_finProdFinEquiv]
      exact add_mul_div_left_assoc hpb
    · ext; simp only [Fin.modNat, finCongr_apply, Fin.val_cast, ha, hv]
      exact add_mul_mod_left_assoc
    · ext; simp only [Fin.modNat, finCongr_apply, Fin.val_cast, hb, hv']
      exact add_mul_mod_left_assoc
  have hrew : ∀ (u : Fin s) (r : Fin (n * (Nat.lcm n p / n))),
      (if (finCongr hdim.symm (finProdFinEquiv (u, r))).divNat = finProdFinEquiv (u₁, i₁) then
        w.vec (Nat.lcm (s * n) (s * p) / (s * n))
          (finCongr hdim.symm (finProdFinEquiv (u, r))).modNat else 0) *
      (if (Fin.cast (lcm_mul_div_eq (s * n) (s * p))
          (finCongr hdim.symm (finProdFinEquiv (u, r)))).divNat = finProdFinEquiv (u₂, j₁) then
        w.vec (Nat.lcm (s * n) (s * p) / (s * p))
          (Fin.cast (lcm_mul_div_eq (s * n) (s * p))
            (finCongr hdim.symm (finProdFinEquiv (u, r)))).modNat else 0) =
      if u = u₁ ∧ u = u₂ then
        (if r.divNat = i₁ then w.vec (Nat.lcm n p / n) r.modNat else 0) *
        (if (Fin.cast (lcm_mul_div_eq n p) r).divNat = j₁ then
          w.vec (Nat.lcm n p / p) (Fin.cast (lcm_mul_div_eq n p) r).modNat else 0)
      else 0 := by
    intro u r; obtain ⟨hd1, hd2, hm1, hm2⟩ := hcast u r
    rw [hd1, hd2, ← hm1, ← hm2, w.vec_cast ha, w.vec_cast hb]
    by_cases h12 : u = u₁ ∧ u = u₂
    · rcases h12 with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (h12 h).elim]
      simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hu1 : u = u₁
      · have hu2 : u ≠ u₂ := fun h ↦ h12 ⟨hu1, h⟩; simp [hu2]
      · simp [hu1]
  simp_rw [hrew]; by_cases hu : u₁ = u₂
  · subst hu; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, one_mul, weightedBridgeLeft_apply]
    rw [Finset.sum_eq_single u₁]
    · simp
    · intro u _ hu'; refine Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun h ↦ (hu' h.1).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, zero_mul]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun r _ ↦
      ite_eq_right_iff.mpr fun h ↦ (hu (h.1.symm.trans h.2)).elim

/-- Scaling identity for `weightedBridgeRight`:
`weightedBridgeRight w (n * s) (p * s) = weightedBridgeRight w n p ⊗ I_s`. -/
theorem weightedBridgeRight_mul_right {R : Type*} [Semiring R] (w : WeightFamily R)
    (s n p : ℕ) [NeZero s] :
    weightedBridgeRight w (n * s) (p * s) =
      kroneckerReindex (weightedBridgeRight w n p) (1 : Matrix (Fin s) (Fin s) R) := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hlcm : Nat.lcm (n * s) (p * s) = Nat.lcm n p * s := Nat.lcm_mul_right n s p
  have ha : Nat.lcm (n * s) (p * s) / (n * s) = Nat.lcm n p / n := by
    rw [hlcm, Nat.mul_div_mul_right _ _ hs]
  have hb : Nat.lcm (n * s) (p * s) / (p * s) = Nat.lcm n p / p := by
    rw [hlcm, Nat.mul_div_mul_right _ _ hs]
  have hdim : Nat.lcm (n * s) (p * s) / (n * s) * (n * s) = Nat.lcm n p / n * n * s := by
    rw [ha, mul_assoc]
  ext i j
  obtain ⟨⟨i₁, u₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, weightedBridgeRight_apply,
    ← (finCongr hdim.symm).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hcast : ∀ (r : Fin (Nat.lcm n p / n * n)) (u : Fin s),
      (finCongr hdim.symm (finProdFinEquiv (r, u))).modNat = finProdFinEquiv (r.modNat, u) ∧
      (Fin.cast (lcm_div_mul_eq (n * s) (p * s))
        (finCongr hdim.symm (finProdFinEquiv (r, u)))).modNat =
        finProdFinEquiv ((Fin.cast (lcm_div_mul_eq n p) r).modNat, u) ∧
      Fin.cast ha (finCongr hdim.symm (finProdFinEquiv (r, u))).divNat = r.divNat ∧
      Fin.cast hb (Fin.cast (lcm_div_mul_eq (n * s) (p * s))
        (finCongr hdim.symm (finProdFinEquiv (r, u)))).divNat =
        (Fin.cast (lcm_div_mul_eq n p) r).divNat := by
    intro r u
    have hr := r.isLt; have hlt : r.1 < Nat.lcm n p / p * p := (lcm_div_mul_eq n p) ▸ hr
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
    have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
    have hv : (finProdFinEquiv (r, u) : ℕ) = r.1 * s + u.1 := val_finProdFinEquiv r u
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext; simp only [Fin.modNat, finCongr_apply, Fin.val_cast, hv, val_finProdFinEquiv]
      have h1 : r.1 * s + u.1 = (r.1 % n * s + u.1) + n * s * (r.1 / n) := by
        conv_lhs => rw [← Nat.div_add_mod r.1 n]
        ring
      rw [h1, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by have := Nat.mod_lt r.1 hn; nlinarith [u.isLt])]
    · ext; simp only [Fin.modNat, finCongr_apply, Fin.val_cast, hv, val_finProdFinEquiv]
      have h1 : r.1 * s + u.1 = (r.1 % p * s + u.1) + p * s * (r.1 / p) := by
        conv_lhs => rw [← Nat.div_add_mod r.1 p]
        ring
      rw [h1, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by have := Nat.mod_lt r.1 hp; nlinarith [u.isLt])]
    · ext; simp only [Fin.divNat, finCongr_apply, Fin.val_cast, hv]
      rw [mul_comm n s, ← Nat.div_div_eq_div_mul, Nat.add_comm,
        Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt u.isLt, zero_add]
    · ext; simp only [Fin.divNat, finCongr_apply, Fin.val_cast, hv]
      rw [mul_comm p s, ← Nat.div_div_eq_div_mul, Nat.add_comm,
        Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt u.isLt, zero_add]
  have hrew : ∀ (r : Fin (Nat.lcm n p / n * n)) (u : Fin s),
      (if (finCongr hdim.symm (finProdFinEquiv (r, u))).modNat = finProdFinEquiv (i₁, u₁) then
        w.vec (Nat.lcm (n * s) (p * s) / (n * s))
          (finCongr hdim.symm (finProdFinEquiv (r, u))).divNat else 0) *
      (if (Fin.cast (lcm_div_mul_eq (n * s) (p * s))
          (finCongr hdim.symm (finProdFinEquiv (r, u)))).modNat = finProdFinEquiv (j₁, u₂) then
        w.vec (Nat.lcm (n * s) (p * s) / (p * s))
          (Fin.cast (lcm_div_mul_eq (n * s) (p * s))
            (finCongr hdim.symm (finProdFinEquiv (r, u)))).divNat else 0) =
      if u = u₁ ∧ u = u₂ then
        (if r.modNat = i₁ then w.vec (Nat.lcm n p / n) r.divNat else 0) *
        (if (Fin.cast (lcm_div_mul_eq n p) r).modNat = j₁ then
          w.vec (Nat.lcm n p / p) (Fin.cast (lcm_div_mul_eq n p) r).divNat else 0)
      else 0 := by
    intro r u; obtain ⟨hm1, hm2, hd1, hd2⟩ := hcast r u
    rw [hm1, hm2, ← hd1, ← hd2, w.vec_cast ha, w.vec_cast hb]
    by_cases h12 : u = u₁ ∧ u = u₂
    · rcases h12 with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (h12 h).elim]
      simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hu1 : u = u₁
      · have hu2 : u ≠ u₂ := fun h ↦ h12 ⟨hu1, h⟩; simp [hu2]
      · simp [hu1]
  simp_rw [hrew]; by_cases hu : u₁ = u₂
  · subst hu; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one, weightedBridgeRight_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_eq_single u₁]
    · simp
    · intro u _ hu'; exact ite_eq_right_iff.mpr fun h ↦ (hu' h.1).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, mul_zero]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun u _ ↦
      ite_eq_right_iff.mpr fun h ↦ (hu (h.1.symm.trans h.2)).elim

private lemma bridgeLeft_apply_eq_sum {F : Type*} [Semiring F] (n p : ℕ) (i : Fin n) (j : Fin p) :
    bridgeLeft n p F i j = ∑ r : Fin (Nat.lcm n p),
      if r.1 / (Nat.lcm n p / n) = i.1 ∧ r.1 / (Nat.lcm n p / p) = j.1 then (1 : F) else 0 := by
  rw [bridgeLeft_apply_eq_card, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

private lemma bridgeRight_apply_eq_sum {F : Type*} [Semiring F] (n p : ℕ) (i : Fin n) (j : Fin p) :
    bridgeRight n p F i j = ∑ r : Fin (Nat.lcm n p),
      if r.1 % n = i.1 ∧ r.1 % p = j.1 then (1 : F) else 0 := by
  rw [bridgeRight_def, weightedBridgeRight_apply]
  have hn : Nat.lcm n p / n * n = Nat.lcm n p := Nat.div_mul_cancel (Nat.dvd_lcm_left n p)
  rw [← (finCongr hn.symm).sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hm1 : (finCongr hn.symm r).modNat = i ↔ r.1 % n = i.1 := by simp [Fin.ext_iff, Fin.modNat]
  have hm2 : (Fin.cast (lcm_div_mul_eq n p) (finCongr hn.symm r)).modNat = j ↔ r.1 % p = j.1 := by
    simp [Fin.ext_iff, Fin.modNat]
  simp only [onesWeightFamily_vec, onesVec_apply, hm1, hm2]; split_ifs <;> simp_all

private lemma sum_bridgeLeft_mul_right {F : Type*} [Field F] (s n p : ℕ) [NeZero s]
    (k : Fin n) (ℓ : Fin p) :
    (∑ v₁ : Fin s, ∑ v₂ : Fin s,
      bridgeLeft (n * s) (p * s) F (finProdFinEquiv (k, v₁)) (finProdFinEquiv (ℓ, v₂))) =
      (s : F) * bridgeLeft n p F k ℓ := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hlcm : Nat.lcm (n * s) (p * s) = Nat.lcm n p * s := Nat.lcm_mul_right n s p
  have ha : Nat.lcm (n * s) (p * s) / (n * s) = Nat.lcm n p / n := by
    rw [hlcm, Nat.mul_div_mul_right _ _ hs]
  have hb : Nat.lcm (n * s) (p * s) / (p * s) = Nat.lcm n p / p := by
    rw [hlcm, Nat.mul_div_mul_right _ _ hs]
  simp_rw [bridgeLeft_apply_eq_sum]
  calc
    (∑ v₁ : Fin s, ∑ v₂ : Fin s, ∑ r : Fin (Nat.lcm (n * s) (p * s)),
        if r.1 / (Nat.lcm (n * s) (p * s) / (n * s)) = (finProdFinEquiv (k, v₁)).1 ∧
            r.1 / (Nat.lcm (n * s) (p * s) / (p * s)) = (finProdFinEquiv (ℓ, v₂)).1
        then (1 : F) else 0)
      = ∑ r : Fin (Nat.lcm (n * s) (p * s)), ∑ v₁ : Fin s, ∑ v₂ : Fin s,
          if r.1 / (Nat.lcm (n * s) (p * s) / (n * s)) = (finProdFinEquiv (k, v₁)).1 ∧
              r.1 / (Nat.lcm (n * s) (p * s) / (p * s)) = (finProdFinEquiv (ℓ, v₂)).1
          then (1 : F) else 0 := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ = ∑ r₀ : Fin (Nat.lcm n p), ∑ c : Fin s, ∑ v₁ : Fin s, ∑ v₂ : Fin s,
          if (finCongr hlcm.symm (finProdFinEquiv (r₀, c))).1 / (Nat.lcm n p / n) =
              (finProdFinEquiv (k, v₁)).1 ∧
            (finCongr hlcm.symm (finProdFinEquiv (r₀, c))).1 / (Nat.lcm n p / p) =
              (finProdFinEquiv (ℓ, v₂)).1 then (1 : F) else 0 := by
        rw [← (finCongr hlcm.symm).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp_rw [ha, hb]
    _ = ∑ r₀ : Fin (Nat.lcm n p), ∑ _c : Fin s,
          if r₀.1 / (Nat.lcm n p / n) = k.1 ∧ r₀.1 / (Nat.lcm n p / p) = ℓ.1
          then (1 : F) else 0 := by
        refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have hv : (finCongr hlcm.symm (finProdFinEquiv (r₀, c)) : ℕ) = r₀.1 * s + c.1 := by
          simp only [finCongr_apply, Fin.val_cast, val_finProdFinEquiv]
        have hq1 : (r₀.1 * s + c.1) / (Nat.lcm n p / n) / s = r₀.1 / (Nat.lcm n p / n) := by
          rw [Nat.div_div_eq_div_mul, mul_comm (Nat.lcm n p / n) s, ← Nat.div_div_eq_div_mul,
            add_comm (r₀.1 * s) c.1, Nat.add_mul_div_right _ _ hs,
            Nat.div_eq_of_lt c.isLt, zero_add]
        have hq2 : (r₀.1 * s + c.1) / (Nat.lcm n p / p) / s = r₀.1 / (Nat.lcm n p / p) := by
          rw [Nat.div_div_eq_div_mul, mul_comm (Nat.lcm n p / p) s, ← Nat.div_div_eq_div_mul,
            add_comm (r₀.1 * s) c.1, Nat.add_mul_div_right _ _ hs,
            Nat.div_eq_of_lt c.isLt, zero_add]
        have hsplit : ∀ v₁ v₂ : Fin s,
            (if (r₀.1 * s + c.1) / (Nat.lcm n p / n) = k.1 * s + v₁.1 ∧
                (r₀.1 * s + c.1) / (Nat.lcm n p / p) = ℓ.1 * s + v₂.1
              then (1 : F) else 0) =
              (if (r₀.1 * s + c.1) / (Nat.lcm n p / n) = k.1 * s + v₁.1 then 1 else 0) *
              (if (r₀.1 * s + c.1) / (Nat.lcm n p / p) = ℓ.1 * s + v₂.1 then 1 else 0) := by
          intro v₁ v₂; split_ifs <;> simp_all
        simp_rw [hv, val_finProdFinEquiv, hsplit, ← Finset.sum_mul_sum,
          sum_ite_mul_add_fin hs, hq1, hq2]
        split_ifs <;> simp_all
    _ = (s : F) * ∑ r₀ : Fin (Nat.lcm n p),
          if r₀.1 / (Nat.lcm n p / n) = k.1 ∧ r₀.1 / (Nat.lcm n p / p) = ℓ.1
          then (1 : F) else 0 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]

private lemma sum_bridgeRight_mul_left {F : Type*} [Field F] (s n p : ℕ) [NeZero s]
    (k : Fin n) (ℓ : Fin p) :
    (∑ v₁ : Fin s, ∑ v₂ : Fin s,
      bridgeRight (s * n) (s * p) F (finProdFinEquiv (v₁, k)) (finProdFinEquiv (v₂, ℓ))) =
      (s : F) * bridgeRight n p F k ℓ := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hlcm : Nat.lcm (s * n) (s * p) = s * Nat.lcm n p := Nat.lcm_mul_left s n p
  simp_rw [bridgeRight_apply_eq_sum]
  calc
    (∑ v₁ : Fin s, ∑ v₂ : Fin s, ∑ r : Fin (Nat.lcm (s * n) (s * p)),
        if r.1 % (s * n) = (finProdFinEquiv (v₁, k)).1 ∧
            r.1 % (s * p) = (finProdFinEquiv (v₂, ℓ)).1 then (1 : F) else 0)
      = ∑ r : Fin (Nat.lcm (s * n) (s * p)), ∑ v₁ : Fin s, ∑ v₂ : Fin s,
          if r.1 % (s * n) = (finProdFinEquiv (v₁, k)).1 ∧
              r.1 % (s * p) = (finProdFinEquiv (v₂, ℓ)).1 then (1 : F) else 0 := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ = ∑ c : Fin s, ∑ r₀ : Fin (Nat.lcm n p), ∑ v₁ : Fin s, ∑ v₂ : Fin s,
          if (finCongr hlcm.symm (finProdFinEquiv (c, r₀))).1 % (s * n) =
              (finProdFinEquiv (v₁, k)).1 ∧
            (finCongr hlcm.symm (finProdFinEquiv (c, r₀))).1 % (s * p) =
              (finProdFinEquiv (v₂, ℓ)).1 then (1 : F) else 0 := by
        rw [← (finCongr hlcm.symm).sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    _ = ∑ _c : Fin s, ∑ r₀ : Fin (Nat.lcm n p),
          if r₀.1 % n = k.1 ∧ r₀.1 % p = ℓ.1 then (1 : F) else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r₀ _ ↦ ?_
        have hn : 0 < n := Fin.pos k
        have hp : 0 < p := Fin.pos ℓ
        have hv : (finCongr hlcm.symm (finProdFinEquiv (c, r₀)) : ℕ) =
            c.1 * Nat.lcm n p + r₀.1 := by
          simp only [finCongr_apply, Fin.val_cast, val_finProdFinEquiv]
        have hm1 : (c.1 * Nat.lcm n p + r₀.1) % (s * n) % n = r₀.1 % n := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n s)]
          obtain ⟨q, hq⟩ := Nat.dvd_lcm_left n p
          have hmul : c.1 * Nat.lcm n p = n * (c.1 * q) := by rw [hq]; ring
          rw [hmul, add_comm, Nat.add_mul_mod_self_left]
        have hm2 : (c.1 * Nat.lcm n p + r₀.1) % (s * p) % p = r₀.1 % p := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p s)]
          obtain ⟨q, hq⟩ := Nat.dvd_lcm_right n p
          have hmul : c.1 * Nat.lcm n p = p * (c.1 * q) := by rw [hq]; ring
          rw [hmul, add_comm, Nat.add_mul_mod_self_left]
        have hsplit : ∀ v₁ v₂ : Fin s,
            (if (c.1 * Nat.lcm n p + r₀.1) % (s * n) = v₁.1 * n + k.1 ∧
                (c.1 * Nat.lcm n p + r₀.1) % (s * p) = v₂.1 * p + ℓ.1 then (1 : F) else 0) =
              (if (c.1 * Nat.lcm n p + r₀.1) % (s * n) = v₁.1 * n + k.1 then 1 else 0) *
              (if (c.1 * Nat.lcm n p + r₀.1) % (s * p) = v₂.1 * p + ℓ.1 then 1 else 0) := by
          intro v₁ v₂; split_ifs <;> simp_all
        simp_rw [hv, val_finProdFinEquiv, hsplit, ← Finset.sum_mul_sum]
        rw [sum_ite_fin_mul_add hn (Nat.mod_lt _ (mul_pos hs hn)) k.isLt,
          sum_ite_fin_mul_add hp (Nat.mod_lt _ (mul_pos hs hp)) ℓ.isLt, hm1, hm2]
        split_ifs <;> simp_all
    _ = (s : F) * ∑ r₀ : Fin (Nat.lcm n p),
          if r₀.1 % n = k.1 ∧ r₀.1 % p = ℓ.1 then (1 : F) else 0 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

section HomDefs
variable {m n s : ℕ} {F : Type*} [Field F] [CharZero F] [NeZero s]

private lemma dkStp_kronecker_avgLeft (A B : Matrix (Fin m) (Fin n) F) :
    dkStp (kroneckerReindex (avgOnesMat s F) A) (kroneckerReindex (avgOnesMat s F) B) =
      kroneckerReindex (avgOnesMat s F) (dkStp A B) := by
  rw [dkStp_eq_mul_bridgeLeft_mul, dkStp_eq_mul_bridgeLeft_mul, bridgeLeft_def, bridgeLeft_def,
    weightedBridgeLeft_mul_left, ← kroneckerReindex_mul, ← kroneckerReindex_mul, Matrix.mul_one,
    avgOnesMat_sq (Nat.cast_ne_zero.mpr (NeZero.ne s)), Matrix.mul_assoc]

private lemma weightedDkStp_kronecker_avgLeft (w : WeightFamily F)
    (A B : Matrix (Fin m) (Fin n) F) :
    weightedDkStp w (kroneckerReindex (avgOnesMat s F) A)
        (kroneckerReindex (avgOnesMat s F) B) =
      kroneckerReindex (avgOnesMat s F) (weightedDkStp w A B) := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul, weightedDkStp_eq_mul_weightedBridgeLeft_mul,
    weightedBridgeLeft_mul_left, ← kroneckerReindex_mul, ← kroneckerReindex_mul, Matrix.mul_one,
    avgOnesMat_sq (Nat.cast_ne_zero.mpr (NeZero.ne s)), Matrix.mul_assoc]

private lemma rightDkStp_kronecker_avgRight (A B : Matrix (Fin m) (Fin n) F) :
    rightDkStp (kroneckerReindex A (avgOnesMat s F)) (kroneckerReindex B (avgOnesMat s F)) =
      kroneckerReindex (rightDkStp A B) (avgOnesMat s F) := by
  rw [rightDkStp_eq_mul_bridgeRight_mul, rightDkStp_eq_mul_bridgeRight_mul, bridgeRight_def,
    bridgeRight_def, weightedBridgeRight_mul_right, ← kroneckerReindex_mul,
    ← kroneckerReindex_mul, Matrix.mul_one, avgOnesMat_sq (Nat.cast_ne_zero.mpr (NeZero.ne s)),
    Matrix.mul_assoc]

private lemma weightedRightDkStp_kronecker_avgRight (w : WeightFamily F)
    (A B : Matrix (Fin m) (Fin n) F) :
    weightedRightDkStp w (kroneckerReindex A (avgOnesMat s F))
        (kroneckerReindex B (avgOnesMat s F)) =
      kroneckerReindex (weightedRightDkStp w A B) (avgOnesMat s F) := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    weightedRightDkStp_eq_mul_weightedBridgeRight_mul, weightedBridgeRight_mul_right,
    ← kroneckerReindex_mul, ← kroneckerReindex_mul, Matrix.mul_one,
    avgOnesMat_sq (Nat.cast_ne_zero.mpr (NeZero.ne s)), Matrix.mul_assoc]

private lemma dkStp_kronecker_avgRight (A B : Matrix (Fin m) (Fin n) F) :
    dkStp (kroneckerReindex A (avgOnesMat s F)) (kroneckerReindex B (avgOnesMat s F)) =
      kroneckerReindex (dkStp A B) (avgOnesMat s F) := by
  have hs : (s : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [dkStp_eq_mul_bridgeLeft_mul, dkStp_eq_mul_bridgeLeft_mul]
  ext i j
  obtain ⟨⟨i₁, u₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [kroneckerReindex_apply_finProdFinEquiv, avgOnesMat_apply, Matrix.mul_apply,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have h1 : ∀ (k : Fin m) (ℓ : Fin n),
      (∑ v₁ : Fin s, ∑ u₂ : Fin s, A i₁ ℓ * (s : F)⁻¹ *
        bridgeLeft (n * s) (m * s) F (finProdFinEquiv (ℓ, u₂)) (finProdFinEquiv (k, v₁)) *
        (B k j₁ * (s : F)⁻¹)) =
      A i₁ ℓ * (s : F)⁻¹ * ((s : F) * bridgeLeft n m F ℓ k) * (B k j₁ * (s : F)⁻¹) := by
    intro k ℓ
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), sum_bridgeLeft_mul_right]
  calc
    ∑ k : Fin m, ∑ v₁ : Fin s, (∑ ℓ : Fin n, ∑ u₂ : Fin s, A i₁ ℓ * (s : F)⁻¹ *
        bridgeLeft (n * s) (m * s) F (finProdFinEquiv (ℓ, u₂)) (finProdFinEquiv (k, v₁))) *
        (B k j₁ * (s : F)⁻¹)
      = ∑ k : Fin m, ∑ ℓ : Fin n, ∑ v₁ : Fin s, ∑ u₂ : Fin s, A i₁ ℓ * (s : F)⁻¹ *
          bridgeLeft (n * s) (m * s) F (finProdFinEquiv (ℓ, u₂)) (finProdFinEquiv (k, v₁)) *
          (B k j₁ * (s : F)⁻¹) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ k : Fin m, ∑ ℓ : Fin n,
          A i₁ ℓ * (s : F)⁻¹ * ((s : F) * bridgeLeft n m F ℓ k) * (B k j₁ * (s : F)⁻¹) := by
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ h1 k ℓ
    _ = (∑ k, (∑ ℓ, A i₁ ℓ * bridgeLeft n m F ℓ k) * B k j₁) * (s : F)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hinv : (s : F)⁻¹ * (s : F) = 1 := inv_mul_cancel₀ hs
        calc A i₁ ℓ * (s : F)⁻¹ * ((s : F) * bridgeLeft n m F ℓ k) * (B k j₁ * (s : F)⁻¹)
            = A i₁ ℓ * ((s : F)⁻¹ * (s : F)) * bridgeLeft n m F ℓ k * B k j₁ * (s : F)⁻¹ := by
              ring
          _ = A i₁ ℓ * bridgeLeft n m F ℓ k * B k j₁ * (s : F)⁻¹ := by rw [hinv, mul_one]

private lemma rightDkStp_kronecker_avgLeft (A B : Matrix (Fin m) (Fin n) F) :
    rightDkStp (kroneckerReindex (avgOnesMat s F) A) (kroneckerReindex (avgOnesMat s F) B) =
      kroneckerReindex (avgOnesMat s F) (rightDkStp A B) := by
  have hs : (s : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [rightDkStp_eq_mul_bridgeRight_mul, rightDkStp_eq_mul_bridgeRight_mul]
  ext i j
  obtain ⟨⟨u₁, i₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨v₂, j₁⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [kroneckerReindex_apply_finProdFinEquiv, avgOnesMat_apply, Matrix.mul_apply,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have h1 : ∀ (k : Fin m) (ℓ : Fin n),
      (∑ v₁ : Fin s, ∑ u₂ : Fin s, (s : F)⁻¹ * A i₁ ℓ *
        bridgeRight (s * n) (s * m) F (finProdFinEquiv (u₂, ℓ)) (finProdFinEquiv (v₁, k)) *
        ((s : F)⁻¹ * B k j₁)) =
      (s : F)⁻¹ * A i₁ ℓ * ((s : F) * bridgeRight n m F ℓ k) * ((s : F)⁻¹ * B k j₁) := by
    intro k ℓ
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), sum_bridgeRight_mul_left]
  calc
    ∑ v₁ : Fin s, ∑ k : Fin m, (∑ u₂ : Fin s, ∑ ℓ : Fin n, (s : F)⁻¹ * A i₁ ℓ *
        bridgeRight (s * n) (s * m) F (finProdFinEquiv (u₂, ℓ)) (finProdFinEquiv (v₁, k))) *
        ((s : F)⁻¹ * B k j₁)
      = ∑ k : Fin m, ∑ ℓ : Fin n, ∑ v₁ : Fin s, ∑ u₂ : Fin s, (s : F)⁻¹ * A i₁ ℓ *
          bridgeRight (s * n) (s * m) F (finProdFinEquiv (u₂, ℓ)) (finProdFinEquiv (v₁, k)) *
          ((s : F)⁻¹ * B k j₁) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.sum_mul]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ k : Fin m, ∑ ℓ : Fin n, (s : F)⁻¹ * A i₁ ℓ * ((s : F) * bridgeRight n m F ℓ k) *
          ((s : F)⁻¹ * B k j₁) := by
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ h1 k ℓ
    _ = (s : F)⁻¹ * ∑ k, (∑ ℓ, A i₁ ℓ * bridgeRight n m F ℓ k) * B k j₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hinv : (s : F) * (s : F)⁻¹ = 1 := mul_inv_cancel₀ hs
        calc (s : F)⁻¹ * A i₁ ℓ * ((s : F) * bridgeRight n m F ℓ k) * ((s : F)⁻¹ * B k j₁)
            = (s : F)⁻¹ * A i₁ ℓ * ((s : F) * (s : F)⁻¹) * bridgeRight n m F ℓ k * B k j₁ := by
              ring
          _ = (s : F)⁻¹ * (A i₁ ℓ * bridgeRight n m F ℓ k * B k j₁) := by
              rw [hinv, mul_one]; ring

private lemma dkStp_reindex {m₁ m₂ n₁ n₂ : ℕ} {R : Type*} [Semiring R]
    (hm : m₁ = m₂) (hn : n₁ = n₂) (A B : Matrix (Fin m₁) (Fin n₁) R) :
    dkStp (reindex (finCongr hm) (finCongr hn) A) (reindex (finCongr hm) (finCongr hn) B) =
      reindex (finCongr hm) (finCongr hn) (dkStp A B) := by subst hm hn; rfl

private lemma rightDkStp_reindex {m₁ m₂ n₁ n₂ : ℕ} {R : Type*} [Semiring R]
    (hm : m₁ = m₂) (hn : n₁ = n₂) (A B : Matrix (Fin m₁) (Fin n₁) R) :
    rightDkStp (reindex (finCongr hm) (finCongr hn) A)
        (reindex (finCongr hm) (finCongr hn) B) =
      reindex (finCongr hm) (finCongr hn) (rightDkStp A B) := by subst hm hn; rfl

private lemma weightedRightDkStp_reindex {m₁ m₂ n₁ n₂ : ℕ} {R : Type*} [Semiring R]
    (w : WeightFamily R) (hm : m₁ = m₂) (hn : n₁ = n₂) (A B : Matrix (Fin m₁) (Fin n₁) R) :
    weightedRightDkStp w (reindex (finCongr hm) (finCongr hn) A)
        (reindex (finCongr hm) (finCongr hn) B) =
      reindex (finCongr hm) (finCongr hn) (weightedRightDkStp w A B) := by subst hm hn; rfl

private lemma kron_avgLeft_inj {A B : Matrix (Fin m) (Fin n) F}
    (h : kroneckerReindex (avgOnesMat s F) A = kroneckerReindex (avgOnesMat s F) B) : A = B := by
  ext i j
  have h0 := congrFun (congrFun h (finProdFinEquiv (0, i))) (finProdFinEquiv (0, j))
  simp only [kroneckerReindex_apply_finProdFinEquiv, avgOnesMat_apply] at h0
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne s))) h0

private lemma kron_avgRight_inj {A B : Matrix (Fin m) (Fin n) F}
    (h : reindex (finCongr (Nat.mul_comm m s)) (finCongr (Nat.mul_comm n s))
        (kroneckerReindex A (avgOnesMat s F)) =
      reindex (finCongr (Nat.mul_comm m s)) (finCongr (Nat.mul_comm n s))
        (kroneckerReindex B (avgOnesMat s F))) : A = B := by
  ext i j
  have h0 := congrFun (congrFun h (Fin.cast (Nat.mul_comm m s) (finProdFinEquiv (i, 0))))
    (Fin.cast (Nat.mul_comm n s) (finProdFinEquiv (j, 0)))
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_cast,
    Fin.cast_refl, id_eq, kroneckerReindex_apply_finProdFinEquiv, avgOnesMat_apply] at h0
  exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne s))) h0

private noncomputable def rangeEquivOfInj {R₁ R₂ : Type*} [NonUnitalRing R₁]
    [NonUnitalRing R₂] (f : R₁ →ₙ+* R₂) (hf : Function.Injective f) : R₁ ≃+* f.range :=
  { Equiv.ofBijective (fun x : R₁ ↦ (⟨f x, f.mem_range_self x⟩ : f.range))
      ⟨fun _ _ h ↦ hf (Subtype.ext_iff.mp h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩ with
    map_mul' a b := Subtype.ext (map_mul f a b)
    map_add' a b := Subtype.ext (map_add f a b) }

private lemma rangeEquivOfInj_apply {R₁ R₂ : Type*} [NonUnitalRing R₁] [NonUnitalRing R₂]
    (f : R₁ →ₙ+* R₂) (hf : Function.Injective f) (x : R₁) :
    rangeEquivOfInj f hf x = ⟨f x, f.mem_range_self x⟩ := by rfl

private lemma rangeEquivOfInj_symm_apply {R₁ R₂ : Type*} [NonUnitalRing R₁] [NonUnitalRing R₂]
    (f : R₁ →ₙ+* R₂) (hf : Function.Injective f) (x : R₁) (hx : f x ∈ f.range) :
    (rangeEquivOfInj f hf).symm ⟨f x, hx⟩ = x :=
  (rangeEquivOfInj f hf).symm_apply_eq.mpr rfl

/-- Block-constant embedding `\pi_1 : A \mapsto J_s \otimes A` on `NonSquareRing m n F`. -/
def pi1Hom : NonSquareRing m n F →ₙ+* NonSquareRing (s * m) (s * n) F where
  toFun A := ⟨kroneckerReindex (avgOnesMat s F) A.toMatrix⟩
  map_zero' := NonSquareRing.ext (by
    rw [NonSquareRing.toMatrix_zero, NonSquareRing.toMatrix_zero, kroneckerReindex_zero_right])
  map_add' A B := NonSquareRing.ext (by
    rw [NonSquareRing.toMatrix_add, NonSquareRing.toMatrix_add, kroneckerReindex_add_right])
  map_mul' A B := NonSquareRing.ext (by
    rw [NonSquareRing.toMatrix_mul, NonSquareRing.toMatrix_mul, dkStp_kronecker_avgLeft])

/-- Block-constant embedding `\pi_2 : A \mapsto A \otimes J_s` on `NonSquareRing m n F`. -/
def pi2Hom : NonSquareRing m n F →ₙ+* NonSquareRing (s * m) (s * n) F where
  toFun A := ⟨reindex (finCongr (Nat.mul_comm m s)) (finCongr (Nat.mul_comm n s))
    (kroneckerReindex A.toMatrix (avgOnesMat s F))⟩
  map_zero' := NonSquareRing.ext (by simp)
  map_add' A B := NonSquareRing.ext (by
    rw [NonSquareRing.toMatrix_add, NonSquareRing.toMatrix_add, kroneckerReindex_add_left]
    ext i j; simp)
  map_mul' A B := NonSquareRing.ext (by
    rw [NonSquareRing.toMatrix_mul, NonSquareRing.toMatrix_mul, dkStp_reindex,
      dkStp_kronecker_avgRight])

@[simp, grind =] theorem pi1Hom_apply (A : NonSquareRing m n F) :
    (pi1Hom (s := s) A).toMatrix = kroneckerReindex (avgOnesMat s F) A.toMatrix := by rfl

@[simp, grind =] theorem pi2Hom_apply (A : NonSquareRing m n F) :
    (pi2Hom (s := s) A).toMatrix = reindex (finCongr (Nat.mul_comm m s))
      (finCongr (Nat.mul_comm n s)) (kroneckerReindex A.toMatrix (avgOnesMat s F)) := by rfl

/-- Injectivity of the block-constant embedding `pi1Hom`. -/
theorem pi1Hom_injective :
    Function.Injective (pi1Hom (m := m) (n := n) (s := s) (F := F)) := fun _ _ h ↦
  NonSquareRing.ext (kron_avgLeft_inj (congrArg NonSquareRing.toMatrix h))

/-- Injectivity of the block-constant embedding `pi2Hom`. -/
theorem pi2Hom_injective :
    Function.Injective (pi2Hom (m := m) (n := n) (s := s) (F := F)) := fun _ _ h ↦
  NonSquareRing.ext (kron_avgRight_inj (congrArg NonSquareRing.toMatrix h))

/-- Ring isomorphism between `pi1Hom.range` and `pi2Hom.range` (`\label{t4.7}`(iii)). -/
noncomputable def pi1RangeEquivPi2Range :
    (pi1Hom (m := m) (n := n) (s := s) (F := F)).range ≃+*
      (pi2Hom (m := m) (n := n) (s := s) (F := F)).range :=
  (rangeEquivOfInj pi1Hom pi1Hom_injective).symm.trans
    (rangeEquivOfInj pi2Hom pi2Hom_injective)

@[simp, grind =] theorem pi1RangeEquivPi2Range_apply (A : NonSquareRing m n F)
    (h : pi1Hom (s := s) A ∈ (pi1Hom (m := m) (n := n) (s := s) (F := F)).range) :
    (pi1RangeEquivPi2Range ⟨pi1Hom A, h⟩).1 = pi2Hom A := by
  dsimp [pi1RangeEquivPi2Range]
  rw [rangeEquivOfInj_symm_apply, rangeEquivOfInj_apply]

@[simp, grind =] theorem pi1RangeEquivPi2Range_symm_apply (A : NonSquareRing m n F)
    (h : pi2Hom (s := s) A ∈ (pi2Hom (m := m) (n := n) (s := s) (F := F)).range) :
    (pi1RangeEquivPi2Range.symm ⟨pi2Hom A, h⟩).1 = pi1Hom A := by
  have heq :
      (pi1RangeEquivPi2Range (m := m) (n := n) (s := s) (F := F)).symm ⟨pi2Hom A, h⟩ =
        ⟨pi1Hom A, pi1Hom.mem_range_self A⟩ :=
    (pi1RangeEquivPi2Range (m := m) (n := n) (s := s) (F := F)).symm_apply_eq.mpr
      (Subtype.ext (pi1RangeEquivPi2Range_apply A (pi1Hom.mem_range_self A)).symm)
  exact congrArg Subtype.val heq

/-- Block-constant embedding `\pi_1 : A \mapsto J_s \otimes A` on `RightNonSquareRing m n F`. -/
def rightPi1Hom : RightNonSquareRing m n F →ₙ+* RightNonSquareRing (s * m) (s * n) F where
  toFun A := ⟨kroneckerReindex (avgOnesMat s F) A.toMatrix⟩
  map_zero' := RightNonSquareRing.ext (by
    rw [RightNonSquareRing.toMatrix_zero, RightNonSquareRing.toMatrix_zero,
      kroneckerReindex_zero_right])
  map_add' A B := RightNonSquareRing.ext (by
    rw [RightNonSquareRing.toMatrix_add, RightNonSquareRing.toMatrix_add,
      kroneckerReindex_add_right])
  map_mul' A B := RightNonSquareRing.ext (by
    rw [RightNonSquareRing.toMatrix_mul, RightNonSquareRing.toMatrix_mul,
      rightDkStp_kronecker_avgLeft])

/-- Block-constant embedding `\pi_2 : A \mapsto A \otimes J_s` on `RightNonSquareRing m n F`. -/
def rightPi2Hom : RightNonSquareRing m n F →ₙ+* RightNonSquareRing (s * m) (s * n) F where
  toFun A := ⟨reindex (finCongr (Nat.mul_comm m s)) (finCongr (Nat.mul_comm n s))
    (kroneckerReindex A.toMatrix (avgOnesMat s F))⟩
  map_zero' := RightNonSquareRing.ext (by simp)
  map_add' A B := RightNonSquareRing.ext (by
    rw [RightNonSquareRing.toMatrix_add, RightNonSquareRing.toMatrix_add,
      kroneckerReindex_add_left]
    ext i j; simp)
  map_mul' A B := RightNonSquareRing.ext (by
    rw [RightNonSquareRing.toMatrix_mul, RightNonSquareRing.toMatrix_mul, rightDkStp_reindex,
      rightDkStp_kronecker_avgRight])

@[simp, grind =] theorem rightPi1Hom_apply (A : RightNonSquareRing m n F) :
    (rightPi1Hom (s := s) A).toMatrix = kroneckerReindex (avgOnesMat s F) A.toMatrix := by rfl

@[simp, grind =] theorem rightPi2Hom_apply (A : RightNonSquareRing m n F) :
    (rightPi2Hom (s := s) A).toMatrix = reindex (finCongr (Nat.mul_comm m s))
      (finCongr (Nat.mul_comm n s)) (kroneckerReindex A.toMatrix (avgOnesMat s F)) := by rfl

/-- Injectivity of `rightPi1Hom`. -/
theorem rightPi1Hom_injective :
    Function.Injective (rightPi1Hom (m := m) (n := n) (s := s) (F := F)) := fun _ _ h ↦
  RightNonSquareRing.ext (kron_avgLeft_inj (congrArg RightNonSquareRing.toMatrix h))

/-- Injectivity of `rightPi2Hom`. -/
theorem rightPi2Hom_injective :
    Function.Injective (rightPi2Hom (m := m) (n := n) (s := s) (F := F)) := fun _ _ h ↦
  RightNonSquareRing.ext (kron_avgRight_inj (congrArg RightNonSquareRing.toMatrix h))

/-- Range isomorphism `rightPi1Hom.range ≃+* rightPi2Hom.range`. -/
noncomputable def rightPi1RangeEquivPi2Range :
    (rightPi1Hom (m := m) (n := n) (s := s) (F := F)).range ≃+*
      (rightPi2Hom (m := m) (n := n) (s := s) (F := F)).range :=
  (rangeEquivOfInj rightPi1Hom rightPi1Hom_injective).symm.trans
    (rangeEquivOfInj rightPi2Hom rightPi2Hom_injective)

@[simp, grind =] theorem rightPi1RangeEquivPi2Range_apply (A : RightNonSquareRing m n F)
    (h : rightPi1Hom (s := s) A ∈ (rightPi1Hom (m := m) (n := n) (s := s) (F := F)).range) :
    (rightPi1RangeEquivPi2Range ⟨rightPi1Hom A, h⟩).1 = rightPi2Hom A := by
  dsimp [rightPi1RangeEquivPi2Range]
  rw [rangeEquivOfInj_symm_apply, rangeEquivOfInj_apply]

@[simp, grind =] theorem rightPi1RangeEquivPi2Range_symm_apply (A : RightNonSquareRing m n F)
    (h : rightPi2Hom (s := s) A ∈ (rightPi2Hom (m := m) (n := n) (s := s) (F := F)).range) :
    (rightPi1RangeEquivPi2Range.symm ⟨rightPi2Hom A, h⟩).1 = rightPi1Hom A := by
  have heq :
      (rightPi1RangeEquivPi2Range (m := m) (n := n) (s := s) (F := F)).symm ⟨rightPi2Hom A, h⟩ =
        ⟨rightPi1Hom A, rightPi1Hom.mem_range_self A⟩ :=
    (rightPi1RangeEquivPi2Range (m := m) (n := n) (s := s) (F := F)).symm_apply_eq.mpr
      (Subtype.ext (rightPi1RangeEquivPi2Range_apply A (rightPi1Hom.mem_range_self A)).symm)
  exact congrArg Subtype.val heq

/-- Block-constant embedding `\pi_1 : A \mapsto J_s \otimes A` on `WeightedNonSquareRing w`. -/
def weightedPi1Hom (w : WeightFamily F) :
    WeightedNonSquareRing w m n →ₙ+* WeightedNonSquareRing w (s * m) (s * n) where
  toFun A := ⟨kroneckerReindex (avgOnesMat s F) A.toMatrix⟩
  map_zero' := WeightedNonSquareRing.ext (by
    rw [WeightedNonSquareRing.toMatrix_zero, WeightedNonSquareRing.toMatrix_zero,
      kroneckerReindex_zero_right])
  map_add' A B := WeightedNonSquareRing.ext (by
    rw [WeightedNonSquareRing.toMatrix_add, WeightedNonSquareRing.toMatrix_add,
      kroneckerReindex_add_right])
  map_mul' A B := WeightedNonSquareRing.ext (by
    rw [WeightedNonSquareRing.toMatrix_mul, WeightedNonSquareRing.toMatrix_mul,
      weightedDkStp_kronecker_avgLeft])

@[simp, grind =] theorem weightedPi1Hom_apply (w : WeightFamily F)
    (A : WeightedNonSquareRing w m n) :
    (weightedPi1Hom (s := s) w A).toMatrix = kroneckerReindex (avgOnesMat s F) A.toMatrix := by
  rfl

/-- Injectivity of `weightedPi1Hom`. -/
theorem weightedPi1Hom_injective (w : WeightFamily F) :
    Function.Injective (weightedPi1Hom (m := m) (n := n) (s := s) (F := F) w) := fun _ _ h ↦
  WeightedNonSquareRing.ext (kron_avgLeft_inj (congrArg WeightedNonSquareRing.toMatrix h))

/-- Block-constant embedding `\pi_2 : A \mapsto A \otimes J_s` on `WeightedRightNonSquareRing w`.
-/
def weightedRightPi2Hom (w : WeightFamily F) :
    WeightedRightNonSquareRing w m n →ₙ+* WeightedRightNonSquareRing w (s * m) (s * n) where
  toFun A := ⟨reindex (finCongr (Nat.mul_comm m s)) (finCongr (Nat.mul_comm n s))
    (kroneckerReindex A.toMatrix (avgOnesMat s F))⟩
  map_zero' := WeightedRightNonSquareRing.ext (by simp)
  map_add' A B := WeightedRightNonSquareRing.ext (by
    rw [WeightedRightNonSquareRing.toMatrix_add, WeightedRightNonSquareRing.toMatrix_add,
      kroneckerReindex_add_left]
    ext i j; simp)
  map_mul' A B := WeightedRightNonSquareRing.ext (by
    rw [WeightedRightNonSquareRing.toMatrix_mul, WeightedRightNonSquareRing.toMatrix_mul,
      weightedRightDkStp_reindex, weightedRightDkStp_kronecker_avgRight])

@[simp, grind =] theorem weightedRightPi2Hom_apply (w : WeightFamily F)
    (A : WeightedRightNonSquareRing w m n) :
    (weightedRightPi2Hom (s := s) w A).toMatrix = reindex (finCongr (Nat.mul_comm m s))
      (finCongr (Nat.mul_comm n s)) (kroneckerReindex A.toMatrix (avgOnesMat s F)) := by rfl

/-- Injectivity of `weightedRightPi2Hom`. -/
theorem weightedRightPi2Hom_injective (w : WeightFamily F) :
    Function.Injective (weightedRightPi2Hom (m := m) (n := n) (s := s) (F := F) w) := fun _ _ h ↦
  WeightedRightNonSquareRing.ext
    (kron_avgRight_inj (congrArg WeightedRightNonSquareRing.toMatrix h))

end HomDefs

section Section4Errata
private def cexWeightFamily : WeightFamily ℝ where
  vec k i := if k = 2 ∧ i.1 = 1 then 2 else 1
  vec_one := by simp

private lemma cexWeightFamily_pos : IsPositiveWeightFamily cexWeightFamily := by
  rw [isPositiveWeightFamily_iff]; intro k i; dsimp [cexWeightFamily]
  split_ifs <;> norm_num

/-- Erratum witness for `\label{r4.701}`: `\pi_2` fails multiplicativity on
`WeightedNonSquareRing w` even for a strictly positive weight family (`3/4 ≠ 1/2`). -/
theorem exists_weighted_pi2_not_mul :
    ∃ (w : WeightFamily ℝ) (_ : IsPositiveWeightFamily w)
      (A B : WeightedNonSquareRing w 1 2),
      weightedDkStp w (kroneckerReindex A.toMatrix (avgOnesMat 2 ℝ))
          (kroneckerReindex B.toMatrix (avgOnesMat 2 ℝ)) ≠
        kroneckerReindex (A * B).toMatrix (avgOnesMat 2 ℝ) := by
  let A : WeightedNonSquareRing cexWeightFamily 1 2 := ⟨!![1, 0]⟩
  let B : WeightedNonSquareRing cexWeightFamily 1 2 := ⟨!![1, 0]⟩
  refine ⟨cexWeightFamily, cexWeightFamily_pos, A, B, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  rw [weightedDkStp_apply_eq_weightedVvStp, weightedVvStp_def, dotProduct,
    kroneckerReindex_apply, WeightedNonSquareRing.toMatrix_mul,
    weightedDkStp_apply_eq_weightedVvStp, weightedVvStp_def, dotProduct] at h00
  have h4 : (2 * 2) * (Nat.lcm (2 * 2) (1 * 2) / (2 * 2)) = 4 := by decide
  have h2 : 2 * (Nat.lcm 2 1 / 2) = 2 := by decide
  rw [← (finCongr h4.symm).sum_comp, Fin.sum_univ_four] at h00
  rw [← (finCongr h2.symm).sum_comp, Fin.sum_univ_two] at h00
  simp only [Function.comp_apply, vecKronecker_apply, kroneckerReindex_apply, avgOnesMat_apply,
    finCongr_apply, Fin.cast_cast, Fin.divNat, Fin.modNat, A, B, cexWeightFamily] at h00
  norm_num [Fin.divNat, Fin.modNat] at h00

/-- Erratum witness for `\label{r4.701}`: `\pi_1` fails multiplicativity on
`WeightedRightNonSquareRing w` even for a strictly positive weight family (`3/4 ≠ 1/2`). -/
theorem exists_weightedRight_pi1_not_mul :
    ∃ (w : WeightFamily ℝ) (_ : IsPositiveWeightFamily w)
      (A B : WeightedRightNonSquareRing w 1 2),
      weightedRightDkStp w (kroneckerReindex (avgOnesMat 2 ℝ) A.toMatrix)
          (kroneckerReindex (avgOnesMat 2 ℝ) B.toMatrix) ≠
        kroneckerReindex (avgOnesMat 2 ℝ) (A * B).toMatrix := by
  let A : WeightedRightNonSquareRing cexWeightFamily 1 2 := ⟨!![1, 0]⟩
  let B : WeightedRightNonSquareRing cexWeightFamily 1 2 := ⟨!![1, 0]⟩
  refine ⟨cexWeightFamily, cexWeightFamily_pos, A, B, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  rw [weightedRightDkStp_apply_eq_weightedRightVvStp, weightedRightVvStp_def, dotProduct,
    kroneckerReindex_apply, WeightedRightNonSquareRing.toMatrix_mul,
    weightedRightDkStp_apply_eq_weightedRightVvStp, weightedRightVvStp_def, dotProduct] at h00
  have h4 : (Nat.lcm (2 * 2) (2 * 1) / (2 * 2)) * (2 * 2) = 4 := by decide
  have h2 : (Nat.lcm 2 1 / 2) * 2 = 2 := by decide
  rw [← (finCongr h4.symm).sum_comp, Fin.sum_univ_four] at h00
  rw [← (finCongr h2.symm).sum_comp, Fin.sum_univ_two] at h00
  simp only [Function.comp_apply, vecKronecker_apply, kroneckerReindex_apply, avgOnesMat_apply,
    finCongr_apply, Fin.cast_cast, Fin.divNat, Fin.modNat, A, B, cexWeightFamily] at h00
  norm_num [Fin.divNat, Fin.modNat] at h00

private def HasOrthIdemps (R : Type*) [Mul R] [Zero R] (k : ℕ) : Prop :=
  ∃ e : Fin k → R, (∀ i, e i ≠ 0) ∧ (∀ i, e i * e i = e i) ∧ (∀ i j, i ≠ j → e i * e j = 0)

private lemma hasOrthIdemps_map {R₁ R₂ : Type*} [NonUnitalRing R₁] [NonUnitalRing R₂]
    (φ : R₁ ≃+* R₂) {k : ℕ} (h : HasOrthIdemps R₁ k) : HasOrthIdemps R₂ k := by
  rcases h with ⟨e, hne, hid, horth⟩
  refine ⟨fun i ↦ φ (e i), fun i h0 ↦ hne i (φ.injective (h0.trans (map_zero φ).symm)),
    fun i ↦ by rw [← map_mul, hid], fun i j hij ↦ by rw [← map_mul, horth i j hij, map_zero]⟩

private lemma square_hasOrthIdemps_le {F : Type*} [Field F] {m k : ℕ}
    (B : Fin k → Matrix (Fin m) (Fin m) F) (hne : ∀ i, B i ≠ 0)
    (hid : ∀ i, B i * B i = B i) (horth : ∀ i j, i ≠ j → B i * B j = 0) : k ≤ m := by
  have hv : ∀ i : Fin k, ∃ v : Fin m → F, B i *ᵥ v ≠ 0 := by
    intro i; obtain ⟨r, c, hrc⟩ : ∃ r c, B i r c ≠ 0 := by
      by_contra hall; push Not at hall; exact hne i (Matrix.ext hall)
    exact ⟨Pi.single c 1, fun h0 ↦ hrc (by
      simpa [mulVec, dotProduct, Pi.single_apply] using congrFun h0 r)⟩
  choose v hv using hv
  let u : Fin k → (Fin m → F) := fun i ↦ B i *ᵥ v i
  have hli : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have hap := congrArg (B i *ᵥ ·) ha
    have hsum : B i *ᵥ ∑ j : Fin k, a j • u j = a i • u i := by
      rw [mulVec_sum, Finset.sum_eq_single i]
      · simp [u, mulVec_smul, mulVec_mulVec, hid i]
      · intro j _ hji; simp [u, mulVec_smul, mulVec_mulVec, horth i j hji.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsum, mulVec_zero] at hap
    exact (smul_eq_zero.mp hap).resolve_right (hv i)
  simpa [Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank

private lemma nonSquareRing_hasOrthIdemps_le {F : Type*} [Field F] {m n k : ℕ}
    (h : HasOrthIdemps (NonSquareRing m n F) k) : k ≤ min m n := by
  rcases h with ⟨e, hne, hid, horth⟩
  have hne' : ∀ i, (e i).toMatrix ≠ 0 := fun i h0 ↦ hne i (NonSquareRing.ext h0)
  have hid' : ∀ i, (e i).toMatrix * bridgeLeft n m F * (e i).toMatrix = (e i).toMatrix := fun i ↦ by
    simpa [← dkStp_eq_mul_bridgeLeft_mul, NonSquareRing.ext_iff] using hid i
  have horth' : ∀ i j, i ≠ j →
      (e i).toMatrix * bridgeLeft n m F * (e j).toMatrix = 0 := fun i j hij ↦ by
    simpa [← dkStp_eq_mul_bridgeLeft_mul, NonSquareRing.ext_iff] using horth i j hij
  refine le_min ?_ ?_
  · refine square_hasOrthIdemps_le (fun i ↦ (e i).toMatrix * bridgeLeft n m F)
      (fun i h0 ↦ hne' i (by rw [← hid' i, h0, Matrix.zero_mul]))
      (fun i ↦ by
        calc (e i).toMatrix * bridgeLeft n m F * ((e i).toMatrix * bridgeLeft n m F)
            = (e i).toMatrix * bridgeLeft n m F * (e i).toMatrix * bridgeLeft n m F := by
              simp only [Matrix.mul_assoc]
          _ = (e i).toMatrix * bridgeLeft n m F := by rw [hid' i])
      (fun i j hij ↦ by
        calc (e i).toMatrix * bridgeLeft n m F * ((e j).toMatrix * bridgeLeft n m F)
            = (e i).toMatrix * bridgeLeft n m F * (e j).toMatrix * bridgeLeft n m F := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [horth' i j hij, Matrix.zero_mul])
  · refine square_hasOrthIdemps_le (fun i ↦ bridgeLeft n m F * (e i).toMatrix)
      (fun i h0 ↦ hne' i (by rw [← hid' i, Matrix.mul_assoc, h0, Matrix.mul_zero]))
      (fun i ↦ by
        calc bridgeLeft n m F * (e i).toMatrix * (bridgeLeft n m F * (e i).toMatrix)
            = bridgeLeft n m F * ((e i).toMatrix * bridgeLeft n m F * (e i).toMatrix) := by
              simp only [Matrix.mul_assoc]
          _ = bridgeLeft n m F * (e i).toMatrix := by rw [hid' i])
      (fun i j hij ↦ by
        calc bridgeLeft n m F * (e i).toMatrix * (bridgeLeft n m F * (e j).toMatrix)
            = bridgeLeft n m F * ((e i).toMatrix * bridgeLeft n m F * (e j).toMatrix) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [horth' i j hij, Matrix.mul_zero])

private lemma nonSquareRing_hasOrthIdemps {F : Type*} [Field F] [CharZero F] {m n : ℕ}
    [NeZero m] [NeZero n] : HasOrthIdemps (NonSquareRing m n F) (min m n) := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
    obtain ⟨G, hG⟩ := isUnit_bridgeLeft_mul_self_of_le (F := F) hmn
    let P : Matrix (Fin m) (Fin n) F := (G⁻¹).val * bridgeLeft m n F
    have hP : P * bridgeLeft n m F = 1 := by
      calc (G⁻¹).val * bridgeLeft m n F * bridgeLeft n m F
          = (G⁻¹).val * (bridgeLeft m n F * bridgeLeft n m F) := Matrix.mul_assoc _ _ _
        _ = (G⁻¹).val * G.val := by rw [← hG]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    refine ⟨fun i ↦ ⟨Matrix.single i i (1 : F) * P⟩, fun i h0 ↦ ?_, fun i ↦ ?_,
      fun i j hij ↦ ?_⟩
    · have hm : Matrix.single i i (1 : F) * P = 0 := congrArg NonSquareRing.toMatrix h0
      have h1 : Matrix.single i i (1 : F) * (P * bridgeLeft n m F) = 0 := by
        rw [← Matrix.mul_assoc, hm, Matrix.zero_mul]
      rw [hP, Matrix.mul_one] at h1
      simpa using congrFun (congrFun h1 i) i
    · apply NonSquareRing.ext; simp only [NonSquareRing.toMatrix_mul, dkStp_eq_mul_bridgeLeft_mul]
      calc Matrix.single i i (1 : F) * P * bridgeLeft n m F * (Matrix.single i i (1 : F) * P)
          = Matrix.single i i (1 : F) * (P * bridgeLeft n m F) *
              Matrix.single i i (1 : F) * P := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.single i i (1 : F) * P := by rw [hP, Matrix.mul_one]; simp
    · apply NonSquareRing.ext; simp only [NonSquareRing.toMatrix_mul, dkStp_eq_mul_bridgeLeft_mul]
      calc Matrix.single i i (1 : F) * P * bridgeLeft n m F * (Matrix.single j j (1 : F) * P)
          = Matrix.single i i (1 : F) * (P * bridgeLeft n m F) *
              Matrix.single j j (1 : F) * P := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by
          have h0 : Matrix.single i i (1 : F) * Matrix.single j j (1 : F) = 0 := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
            exact Finset.sum_eq_zero fun r _ ↦ by
              split_ifs with h₁ h₂
              · exact (hij (h₁.2.trans h₂.1.symm)).elim
              · simp
              · simp
              · simp
          rw [hP, Matrix.mul_one, h0, Matrix.zero_mul]
  · rw [min_eq_right hnm]
    obtain ⟨H, hH⟩ := isUnit_bridgeLeft_mul_self_of_le (F := F) hnm
    let Q : Matrix (Fin m) (Fin n) F := bridgeLeft m n F * (H⁻¹).val
    have hQ : bridgeLeft n m F * Q = 1 := by
      calc bridgeLeft n m F * (bridgeLeft m n F * (H⁻¹).val)
          = (bridgeLeft n m F * bridgeLeft m n F) * (H⁻¹).val := (Matrix.mul_assoc _ _ _).symm
        _ = H.val * (H⁻¹).val := by rw [← hH]
        _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨fun i ↦ ⟨Q * Matrix.single i i (1 : F)⟩, fun i h0 ↦ ?_, fun i ↦ ?_,
      fun i j hij ↦ ?_⟩
    · have hm : Q * Matrix.single i i (1 : F) = 0 := congrArg NonSquareRing.toMatrix h0
      have h1 : bridgeLeft n m F * (Q * Matrix.single i i (1 : F)) = 0 := by
        rw [hm, Matrix.mul_zero]
      rw [← Matrix.mul_assoc, hQ, Matrix.one_mul] at h1
      simpa using congrFun (congrFun h1 i) i
    · apply NonSquareRing.ext; simp only [NonSquareRing.toMatrix_mul, dkStp_eq_mul_bridgeLeft_mul]
      calc Q * Matrix.single i i (1 : F) * bridgeLeft n m F * (Q * Matrix.single i i (1 : F))
          = Q * (Matrix.single i i (1 : F) * (bridgeLeft n m F * Q) *
              Matrix.single i i (1 : F)) := by
            simp only [Matrix.mul_assoc]
        _ = Q * Matrix.single i i (1 : F) := by rw [hQ, Matrix.mul_one]; simp
    · apply NonSquareRing.ext; simp only [NonSquareRing.toMatrix_mul, dkStp_eq_mul_bridgeLeft_mul]
      calc Q * Matrix.single i i (1 : F) * bridgeLeft n m F * (Q * Matrix.single j j (1 : F))
          = Q * (Matrix.single i i (1 : F) * (bridgeLeft n m F * Q) *
              Matrix.single j j (1 : F)) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by
          have h0 : Matrix.single i i (1 : F) * Matrix.single j j (1 : F) = 0 := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
            exact Finset.sum_eq_zero fun r _ ↦ by
              split_ifs with h₁ h₂
              · exact (hij (h₁.2.trans h₂.1.symm)).elim
              · simp
              · simp
              · simp
          rw [hQ, Matrix.mul_one, h0, Matrix.mul_zero]

/-- Erratum disproof for `\label{t4.7}` (line 958): `NonSquareRing m n F` is never isomorphic to
`NonSquareRing (s * m) (s * n) F` when `1 ≤ m`, `1 ≤ n`, `2 ≤ s`. -/
theorem isEmpty_ringEquiv_scale {F : Type*} [Field F] [CharZero F] {m n s : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hs : 2 ≤ s) :
    IsEmpty (NonSquareRing m n F ≃+* NonSquareRing (s * m) (s * n) F) := by
  refine ⟨fun φ ↦ ?_⟩
  have : NeZero (s * m) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have : NeZero (s * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hle := nonSquareRing_hasOrthIdemps_le
    (hasOrthIdemps_map φ.symm (nonSquareRing_hasOrthIdemps (F := F) (m := s * m) (n := s * n)))
  have hmul : s * min m n = min (s * m) (s * n) := by
    rcases le_total m n with h | h <;> simp [h, Nat.mul_le_mul_left]
  rw [← hmul] at hle
  nlinarith [le_min hm hn]

end Section4Errata
end BlockConstantHoms

end Papers.arxiv_2305_19794
