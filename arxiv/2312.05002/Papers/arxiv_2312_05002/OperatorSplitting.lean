module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rounak Biswas, Falguni Roy, "Additive and
   multiplicative properties of Drazin inverse under new weakly commutativity condition",
   arXiv:2312.05002, https://arxiv.org/abs/2312.05002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05002.WeaklyCommutative
public import Mathlib.Topology.Algebra.Module.Complement

/-!
# Idempotent Commutation, Peirce Splitting, and Core--Nilpotent Operator Decomposition

This module formalizes the ring-level spectral idempotent commutation results (Theorem 3.1 and
Corollary 3.2), algebraic Peirce idempotent splitting of the Drazin inverse, and the topological
core--nilpotent direct-sum splitting $X = \mathcal{R}(A A^D) \oplus \mathcal{N}(A A^D)$ together
with conjugation helpers along $X \simeq_L \mathcal{R}(A A^D) \times \mathcal{N}(A A^D)$.

## Main declarations

* Idempotent commutation (`commute_mul_drazinInverse_of_eq_mul_of_mul_eq`,
  `drazinInverse_mul_eq_of_eq_mul_of_mul_eq`,
  `commute_mul_drazinInverse_of_isLeftWeaklyCommutative`).
* Ring-level Peirce splitting along a commuting idempotent
  (`isDrazinInverseOf_mul_idempotent`, `idempotent_mul_drazinInverse_eq_of_commute`,
  `isDrazinInvertible_iff_mul_idempotent`, `drazinInverse_mul_idempotent`,
  `drazinInverse_eq_add_of_mul_idempotent`).
* Topological core--nilpotent decomposition (`drazinCoreSubmodule`, `drazinNilSubmodule`,
  `isTopCompl_drazinCore_drazinNil`, `drazinCoreNilpotentEquiv`, `drazinCore_invariant`,
  `drazinNil_invariant`, `isUnit_drazinCore_restrict`, `isNilpotent_drazinNil_restrict`,
  `drazinCore_eq_range_pow`, `drazinNil_eq_ker_pow`, `drazinCoreNilpotentEquiv_conj`).
* Conjugation and block-diagonal splitting helpers (`conjCLMRingEquiv`, `prodMap_add`,
  `prodMap_sub`, `prodMap_mul`, `prodMap_neg`, `prodMap_one`, `prodMap_zero`, `prodMap_pow`,
  `prodMap_sum`, `isNilpotent_prodMap_iff`, `isUnit_prodMap_iff`, `ring_inverse_prodMap`,
  `conjCLMRingEquiv_isUnit_iff`, `conjCLMRingEquiv_isNilpotent_iff`,
  `conjCLMRingEquiv_map_inverse`, `invariant_drazinCore_of_commute`,
  `invariant_drazinNil_of_commute`, `conj_drazinCoreNilpotent_self`,
  `conj_drazinCoreNilpotent_of_commute`, `conj_drazinCoreNilpotent_drazinInverse_self`,
  `isDrazinInvertible_restrict_of_commute`, `conj_drazinCoreNilpotent_drazinInverse_of_commute`,
  `pow_drazinIndex_drazinNil_restrict_eq_zero`, `conj_projCore_projNil`, `conj_one_sub_proj`,
  `isLeftWeaklyCommutative_restrict`, `isRightWeaklyCommutative_restrict`,
  `isWeaklyCommutativePair_restrict`, `isDrazinInvertible_leftProj_mul_add_iff_core`,
  `conj_drazinCoreNilpotent_sum_left`, `conj_drazinCoreNilpotent_sum_right`).

## Source correspondence

* `FIL-template.tex`:
  - Introduction: `drazinCoreNilpotentEquiv`, `drazinCore_eq_range_pow`,
    `drazinNil_eq_ker_pow`, `isUnit_drazinCore_restrict`, `isNilpotent_drazinNil_restrict`.
  - Section 3:
    `commute_mul_drazinInverse_of_eq_mul_of_mul_eq`, `drazinInverse_mul_eq_of_eq_mul_of_mul_eq`,
    `commute_mul_drazinInverse_of_isLeftWeaklyCommutative`.

## Formalization Notes

None for the results formalized in this file.
-/

@[expose] public section

namespace Papers.arxiv_2312_05002

/-! ### 1. Idempotent Commutation and Intertwining Identities -/

section IdempotentCommutation

variable {R : Type*} [Ring R]

private lemma commute_mul_drazinInverse_aux {a b c : R} (ha : IsDrazinInvertible a)
    (hab : a * b = c * a) (hba : b * a = a * c) :
    Commute (a * drazinInverse a) b := by
  set k := drazinIndex a
  let m := 2 * (k + 1)
  have hm_pos : 0 < m := by positivity
  have hm_ge : k ≤ m := by omega
  have hP_pow : a * drazinInverse a = drazinInverse a ^ m * a ^ m := by
    rw [← ((commute_drazinInverse a).pow_pow m m).eq,
      pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse a)
        (drazinInverse_mul_self a) hm_pos]
  have hP_pow' : a * drazinInverse a = a ^ m * drazinInverse a ^ m :=
    (pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse a)
      (drazinInverse_mul_self a) hm_pos).symm
  have hcomm_sq : Commute (a ^ 2) b :=
    IsLeftWeaklyCommutative.commute_sq_left ⟨c, hab, hba⟩
  have hcomm_m : Commute (a ^ m) b := by
    rw [show m = 2 * (k + 1) from rfl, pow_mul]
    exact hcomm_sq.pow_left (k + 1)
  have hD := ha.isDrazinInverseOf_drazinInverse.mono hm_ge
  have hm_nil : a ^ m * (1 - a * drazinInverse a) = 0 := by
    rw [mul_sub, mul_one, (commute_drazinInverse a).eq, ← mul_assoc, hD.pow_mul_self, sub_self]
  have hnil_m : (1 - a * drazinInverse a) * a ^ m = 0 := by
    rw [← drazinSpectralIdempotent_def,
      ((commute_drazinSpectralIdempotent a).pow_left m).symm.eq,
      drazinSpectralIdempotent_def, hm_nil]
  have h1 : a * drazinInverse a * b * (1 - a * drazinInverse a) = 0 := by
    calc a * drazinInverse a * b * (1 - a * drazinInverse a)
        = drazinInverse a ^ m * (a ^ m * b) * (1 - a * drazinInverse a) := by
          rw [hP_pow]; simp only [mul_assoc]
      _ = drazinInverse a ^ m * (b * a ^ m) * (1 - a * drazinInverse a) := by rw [hcomm_m.eq]
      _ = drazinInverse a ^ m * b * (a ^ m * (1 - a * drazinInverse a)) := by
          simp only [mul_assoc]
      _ = 0 := by rw [hm_nil, mul_zero]
  have h2 : (1 - a * drazinInverse a) * b * (a * drazinInverse a) = 0 := by
    calc (1 - a * drazinInverse a) * b * (a * drazinInverse a)
        = (1 - a * drazinInverse a) * (b * a ^ m) * drazinInverse a ^ m := by
          rw [hP_pow']; simp only [mul_assoc]
      _ = (1 - a * drazinInverse a) * (a ^ m * b) * drazinInverse a ^ m := by rw [hcomm_m.eq]
      _ = ((1 - a * drazinInverse a) * a ^ m) * b * drazinInverse a ^ m := by
          simp only [mul_assoc]
      _ = 0 := by rw [hnil_m, zero_mul, zero_mul]
  have hleft : a * drazinInverse a * b = a * drazinInverse a * b * (a * drazinInverse a) := by
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    exact h1
  have hright : b * (a * drazinInverse a) = a * drazinInverse a * b * (a * drazinInverse a) := by
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2
    exact h2
  exact hleft.trans hright.symm

/-- If $a$ is Drazin invertible in a ring $R$ and $a b = c a$, $b a = a c$, then
$a a^D b = b a a^D$ and $a a^D c = c a a^D$. -/
theorem commute_mul_drazinInverse_of_eq_mul_of_mul_eq {a b c : R} (ha : IsDrazinInvertible a)
    (hab : a * b = c * a) (hba : b * a = a * c) :
    Commute (a * drazinInverse a) b ∧ Commute (a * drazinInverse a) c :=
  ⟨commute_mul_drazinInverse_aux ha hab hba,
    commute_mul_drazinInverse_aux ha hba.symm hab.symm⟩

/-- If $a$ is Drazin invertible in a ring $R$ and $a b = c a$, $b a = a c$, then
$a^D b = c a^D$ and $a^D c = b a^D$. -/
theorem drazinInverse_mul_eq_of_eq_mul_of_mul_eq {a b c : R} (ha : IsDrazinInvertible a)
    (hab : a * b = c * a) (hba : b * a = a * c) :
    drazinInverse a * b = c * drazinInverse a ∧ drazinInverse a * c = b * drazinInverse a := by
  have hP := (commute_mul_drazinInverse_of_eq_mul_of_mul_eq ha hab hba).1
  have hP' := (commute_mul_drazinInverse_of_eq_mul_of_mul_eq ha hab hba).2
  have hleft : drazinInverse a * b = c * drazinInverse a := by
    calc drazinInverse a * b
        = (drazinInverse a * a * drazinInverse a) * b := by rw [drazinInverse_mul_self]
      _ = drazinInverse a * (a * drazinInverse a * b) := by simp only [mul_assoc]
      _ = drazinInverse a * (b * (a * drazinInverse a)) := by rw [hP.eq]
      _ = drazinInverse a * (b * a) * drazinInverse a := by simp only [mul_assoc]
      _ = drazinInverse a * (a * c) * drazinInverse a := by rw [hba]
      _ = (drazinInverse a * a) * c * drazinInverse a := by simp only [mul_assoc]
      _ = (a * drazinInverse a) * c * drazinInverse a := by rw [(commute_drazinInverse a).eq]
      _ = c * (a * drazinInverse a) * drazinInverse a := by rw [hP'.eq]
      _ = c * (drazinInverse a * a * drazinInverse a) := by
          rw [mul_assoc, (commute_drazinInverse a).eq]
      _ = c * drazinInverse a := by rw [drazinInverse_mul_self]
  refine ⟨hleft, ?_⟩
  calc drazinInverse a * c
      = (drazinInverse a * a * drazinInverse a) * c := by rw [drazinInverse_mul_self]
    _ = drazinInverse a * (a * drazinInverse a * c) := by simp only [mul_assoc]
    _ = drazinInverse a * (c * (a * drazinInverse a)) := by rw [hP'.eq]
    _ = drazinInverse a * (c * a) * drazinInverse a := by simp only [mul_assoc]
    _ = drazinInverse a * (a * b) * drazinInverse a := by rw [← hab]
    _ = (drazinInverse a * a) * b * drazinInverse a := by simp only [mul_assoc]
    _ = (a * drazinInverse a) * b * drazinInverse a := by rw [(commute_drazinInverse a).eq]
    _ = b * (a * drazinInverse a) * drazinInverse a := by rw [hP.eq]
    _ = b * (drazinInverse a * a * drazinInverse a) := by
        rw [mul_assoc, (commute_drazinInverse a).eq]
    _ = b * drazinInverse a := by rw [drazinInverse_mul_self]

/-- If $a, b$ are $a$-weakly commutative in a ring $R$ and $a$ is Drazin invertible, then
$a a^D b = b a a^D$. -/
theorem commute_mul_drazinInverse_of_isLeftWeaklyCommutative {a b : R}
    (ha : IsDrazinInvertible a) (h : IsLeftWeaklyCommutative a b) :
    Commute (a * drazinInverse a) b :=
  let ⟨_, hab, hba⟩ := h
  (commute_mul_drazinInverse_of_eq_mul_of_mul_eq ha hab hba).1

end IdempotentCommutation

/-! ### 2. Ring-Level Peirce Diagonal Splitting for the Drazin Inverse -/

section PeirceDrazinSplitting

variable {R : Type*} [Ring R]

private lemma pow_mul_idempotent_of_commute {e z : R} (he : IsIdempotentElem e)
    (hce : Commute e z) {n : ℕ} (hn : 1 ≤ n) : (e * z) ^ n = e * z ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero => simp
  | succ m ih =>
    calc (e * z) ^ (m + 2) = (e * z) ^ (m + 1) * (e * z) := pow_succ _ _
      _ = (e * z ^ (m + 1)) * (e * z) := by rw [ih (Nat.succ_pos m)]
      _ = e * (z ^ (m + 1) * e) * z := by simp only [mul_assoc]
      _ = (e * e) * (z ^ (m + 1) * z) := by
          rw [(hce.pow_right (m + 1)).symm.eq]; simp only [mul_assoc]
      _ = e * z ^ (m + 2) := by rw [he.eq, ← pow_succ]

/-- If $p$ is an idempotent commuting with $z$ and $w$ is a Drazin inverse of $z$ of index $k$,
then $p w$ is a Drazin inverse of $p z$ of index $k + 1$. -/
theorem isDrazinInverseOf_mul_idempotent {p z w : R} {k : ℕ} (hp : IsIdempotentElem p)
    (hcp : Commute p z) (hw : IsDrazinInverseOf z w k) :
    IsDrazinInverseOf (p * z) (p * w) (k + 1) := by
  have hwp : Commute w p := hw.commute_of_commute hcp.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy]
    calc (p * z) * (p * w) = p * (z * p) * w := by simp only [mul_assoc]
      _ = (p * p) * (z * w) := by rw [← hcp.eq]; simp only [mul_assoc]
      _ = (p * p) * (w * z) := by rw [hw.commute.eq]
      _ = p * (p * w) * z := by simp only [mul_assoc]
      _ = p * (w * p) * z := by rw [hwp.eq]
      _ = (p * w) * (p * z) := by simp only [mul_assoc]
  · calc (p * w) * (p * z) * (p * w) = p * (w * p) * (z * (p * w)) := by simp only [mul_assoc]
      _ = p * (p * w) * (z * (w * p)) := by rw [hwp.eq]
      _ = (p * p) * (w * z * w) * p := by simp only [mul_assoc]
      _ = p * (w * p) := by rw [hp.eq, hw.mul_self]; simp only [mul_assoc]
      _ = p * w := by rw [hwp.eq, ← mul_assoc, hp.eq]
  · rw [pow_mul_idempotent_of_commute hp hcp (Nat.succ_pos k)]
    have hw_k1 : z ^ (k + 1) * w * z = z ^ (k + 1) := (hw.mono (Nat.le_succ k)).pow_mul_self
    calc (p * z ^ (k + 1)) * (p * w) * (p * z)
        = p * (z ^ (k + 1) * p) * (w * (p * z)) := by simp only [mul_assoc]
      _ = p * (p * z ^ (k + 1)) * (w * (z * p)) := by
          rw [(hcp.pow_right (k + 1)).symm.eq, hcp.eq]
      _ = (p * p) * (z ^ (k + 1) * w * z) * p := by simp only [mul_assoc]
      _ = p * (z ^ (k + 1) * p) := by rw [hp.eq, hw_k1]; simp only [mul_assoc]
      _ = p * (p * z ^ (k + 1)) := by rw [(hcp.pow_right (k + 1)).symm.eq]
      _ = p * z ^ (k + 1) := by rw [← mul_assoc, hp.eq]

/-- If $p$ is an idempotent commuting with $z$ and $p z$ is Drazin invertible, then $p$ absorbs
`drazinInverse (p * z)` on both sides. -/
theorem idempotent_mul_drazinInverse_eq_of_commute {p z : R} (hp : IsIdempotentElem p)
    (hcp : Commute p z) (hz : IsDrazinInvertible (p * z)) :
    p * drazinInverse (p * z) = drazinInverse (p * z) ∧
      drazinInverse (p * z) * p = drazinInverse (p * z) := by
  have hcz : Commute (p * z) p := by
    rw [Commute, SemiconjBy, mul_assoc, ← hcp.eq, ← mul_assoc, hp.eq]
  have hwc : Commute (drazinInverse (p * z)) p := hz.commute_drazinInverse_of_commute hcz
  have hpw : p * drazinInverse (p * z) = drazinInverse (p * z) := calc
    p * drazinInverse (p * z)
        = p * (drazinInverse (p * z) * (p * z) * drazinInverse (p * z)) := by
          rw [drazinInverse_mul_self]
    _ = (p * drazinInverse (p * z)) * (p * z) * drazinInverse (p * z) := by simp only [mul_assoc]
    _ = drazinInverse (p * z) * ((p * p) * z) * drazinInverse (p * z) := by
          rw [← hwc.eq]; simp only [mul_assoc]
    _ = drazinInverse (p * z) := by rw [hp.eq, drazinInverse_mul_self]
  exact ⟨hpw, hwc.eq.trans hpw⟩

/-- **Peirce diagonal splitting for algebraic Drazin invertibility**: if $p \in R$ is an idempotent
commuting with $z \in R$, then $z$ is Drazin invertible if and only if $p z$ and $(1 - p) z$ are
both Drazin invertible. -/
theorem isDrazinInvertible_iff_mul_idempotent {p z : R} (hp : IsIdempotentElem p)
    (hcp : Commute p z) :
    IsDrazinInvertible z ↔ IsDrazinInvertible (p * z) ∧ IsDrazinInvertible ((1 - p) * z) := by
  have h1p := hp.one_sub
  have hc1p : Commute (1 - p) z := (Commute.one_left z).sub_left hcp
  constructor
  · rintro ⟨w, k, hw⟩
    exact ⟨⟨p * w, k + 1, isDrazinInverseOf_mul_idempotent hp hcp hw⟩,
      ⟨(1 - p) * w, k + 1, isDrazinInverseOf_mul_idempotent h1p hc1p hw⟩⟩
  · rintro ⟨hz₁, hz₂⟩
    let w₁ := drazinInverse (p * z)
    let w₂ := drazinInverse ((1 - p) * z)
    let k₁ := drazinIndex (p * z)
    let k₂ := drazinIndex ((1 - p) * z)
    let m := max k₁ k₂ + 1
    have hw₁ : IsDrazinInverseOf (p * z) w₁ m :=
      hz₁.isDrazinInverseOf_drazinInverse.mono (Nat.le_trans (le_max_left k₁ k₂) (Nat.le_succ _))
    have hw₂ : IsDrazinInverseOf ((1 - p) * z) w₂ m :=
      hz₂.isDrazinInverseOf_drazinInverse.mono (Nat.le_trans (le_max_right k₁ k₂) (Nat.le_succ _))
    obtain ⟨hpw₁, hw₁p⟩ := idempotent_mul_drazinInverse_eq_of_commute hp hcp hz₁
    obtain ⟨h1pw₂, hw₂1p⟩ := idempotent_mul_drazinInverse_eq_of_commute h1p hc1p hz₂
    change p * w₁ = w₁ at hpw₁
    change w₁ * p = w₁ at hw₁p
    change (1 - p) * w₂ = w₂ at h1pw₂
    change w₂ * (1 - p) = w₂ at hw₂1p
    have hw₁1p : w₁ * (1 - p) = 0 := by rw [← hw₁p, mul_assoc, hp.mul_one_sub_self, mul_zero]
    have hw₂p : w₂ * p = 0 := by rw [← hw₂1p, mul_assoc, hp.one_sub_mul_self, mul_zero]
    have hzw₁ : z * w₁ = (p * z) * w₁ := by
      nth_rw 1 [← hpw₁]; rw [← mul_assoc, hcp.eq, mul_assoc]
    have hw₁z : w₁ * z = w₁ * (p * z) := by
      nth_rw 1 [← hw₁p]; rw [mul_assoc w₁ p z]
    have hzw₂ : z * w₂ = ((1 - p) * z) * w₂ := by
      nth_rw 1 [← h1pw₂]; rw [← mul_assoc, hc1p.eq, mul_assoc]
    have hw₂z : w₂ * z = w₂ * ((1 - p) * z) := by
      nth_rw 1 [← hw₂1p]; rw [mul_assoc w₂ (1 - p) z]
    refine ⟨w₁ + w₂, m, ?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy, mul_add, add_mul, hzw₁, hw₁.commute.eq, ← hw₁z,
        hzw₂, hw₂.commute.eq, ← hw₂z]
    · calc (w₁ + w₂) * z * (w₁ + w₂)
          = w₁ * z * w₁ + (w₁ * (z * w₂) + w₂ * (z * w₁)) + w₂ * z * w₂ := by noncomm_ring
        _ = w₁ * (p * z) * w₁ + (w₁ * ((1 - p) * z * w₂) + w₂ * (p * z * w₁)) +
              w₂ * ((1 - p) * z) * w₂ := by rw [hw₁z, hw₂z, hzw₂, hzw₁]
        _ = w₁ + (w₁ * (1 - p) * (z * w₂) + w₂ * p * (z * w₁)) + w₂ := by
            rw [hw₁.mul_self, hw₂.mul_self]; simp only [mul_assoc]
        _ = w₁ + w₂ := by rw [hw₁1p, hw₂p]; simp
    · have hm_pos : 1 ≤ m := Nat.succ_pos _
      have hzm : z ^ m = (p * z) ^ m + ((1 - p) * z) ^ m := by
        rw [pow_mul_idempotent_of_commute hp hcp hm_pos,
          pow_mul_idempotent_of_commute h1p hc1p hm_pos, ← add_mul, add_sub_cancel, one_mul]
      have h12 : (p * z) ^ m * w₂ = 0 := by
        rw [pow_mul_idempotent_of_commute hp hcp hm_pos, ← h1pw₂, ← mul_assoc,
          mul_assoc p (z ^ m) (1 - p), (hc1p.symm.pow_left m).eq, ← mul_assoc,
          hp.mul_one_sub_self, zero_mul, zero_mul]
      have h21 : ((1 - p) * z) ^ m * w₁ = 0 := by
        rw [pow_mul_idempotent_of_commute h1p hc1p hm_pos, ← hpw₁, ← mul_assoc,
          mul_assoc (1 - p) (z ^ m) p, (hcp.symm.pow_left m).eq, ← mul_assoc,
          hp.one_sub_mul_self, zero_mul, zero_mul]
      calc z ^ m * (w₁ + w₂) * z
          = ((p * z) ^ m * w₁ + (p * z) ^ m * w₂ + ((1 - p) * z) ^ m * w₁ +
              ((1 - p) * z) ^ m * w₂) * z := by
            nth_rw 1 [hzm]; noncomm_ring
        _ = (p * z) ^ m * (w₁ * z) + ((1 - p) * z) ^ m * (w₂ * z) := by
            rw [h12, h21, add_zero, add_zero, add_mul, mul_assoc, mul_assoc]
        _ = (p * z) ^ m * w₁ * (p * z) + ((1 - p) * z) ^ m * w₂ * ((1 - p) * z) := by
            rw [hw₁z, hw₂z, mul_assoc, mul_assoc]
        _ = z ^ m := by rw [hw₁.pow_mul_self, hw₂.pow_mul_self, ← hzm]

/-- For a Drazin-invertible element $z$ and a commuting idempotent $p$,
$(p z)^D = p z^D$. -/
theorem drazinInverse_mul_idempotent {p z : R} (hp : IsIdempotentElem p) (hcp : Commute p z)
    (hz : IsDrazinInvertible z) :
    drazinInverse (p * z) = p * drazinInverse z :=
  (isDrazinInverseOf_mul_idempotent hp hcp
    hz.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm

/-- Peirce diagonal decomposition $z^D = (p z)^D + ((1 - p) z)^D$ for a commuting idempotent
$p \in R$ when both diagonal blocks are Drazin invertible. -/
theorem drazinInverse_eq_add_of_mul_idempotent {p z : R} (hp : IsIdempotentElem p)
    (hcp : Commute p z) (hz₁ : IsDrazinInvertible (p * z))
    (hz₂ : IsDrazinInvertible ((1 - p) * z)) :
    drazinInverse z = drazinInverse (p * z) + drazinInverse ((1 - p) * z) := by
  have hz : IsDrazinInvertible z := (isDrazinInvertible_iff_mul_idempotent hp hcp).mpr ⟨hz₁, hz₂⟩
  rw [drazinInverse_mul_idempotent hp hcp hz,
    drazinInverse_mul_idempotent hp.one_sub ((Commute.one_left z).sub_left hcp) hz,
    ← add_mul, add_sub_cancel, one_mul]

end PeirceDrazinSplitting

/-! ### 3. Core--Nilpotent Topological Direct-Sum Decomposition -/

section CoreNilpotentSplitting

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The core subspace $\mathcal{R}(A A^D)$ of an operator $A \in \mathcal{B}(X)$. -/
noncomputable def drazinCoreSubmodule (A : X →L[𝕜] X) : Submodule 𝕜 X :=
  LinearMap.range ((A * drazinInverse A : X →L[𝕜] X) : X →ₗ[𝕜] X)

/-- Definitional unfolding of `drazinCoreSubmodule`. -/
theorem drazinCoreSubmodule_def (A : X →L[𝕜] X) :
    drazinCoreSubmodule A = LinearMap.range ((A * drazinInverse A : X →L[𝕜] X) : X →ₗ[𝕜] X) :=
  rfl

/-- The nilpotent defect subspace $\mathcal{N}(A A^D)$ of an operator $A \in \mathcal{B}(X)$. -/
noncomputable def drazinNilSubmodule (A : X →L[𝕜] X) : Submodule 𝕜 X :=
  LinearMap.ker ((A * drazinInverse A : X →L[𝕜] X) : X →ₗ[𝕜] X)

/-- Definitional unfolding of `drazinNilSubmodule`. -/
theorem drazinNilSubmodule_def (A : X →L[𝕜] X) :
    drazinNilSubmodule A = LinearMap.ker ((A * drazinInverse A : X →L[𝕜] X) : X →ₗ[𝕜] X) :=
  rfl

/-- The core and nilpotent subspaces $\mathcal{R}(A A^D)$ and $\mathcal{N}(A A^D)$ are
topological complements in $X$. -/
theorem isTopCompl_drazinCore_drazinNil (A : X →L[𝕜] X) :
    (drazinCoreSubmodule A).IsTopCompl (drazinNilSubmodule A) :=
  ContinuousLinearMap.IsIdempotentElem.isTopCompl
    (isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self A))

/-- Topological direct-sum equivalence
$\mathcal{R}(A A^D) \times \mathcal{N}(A A^D) \simeq_L X$. -/
noncomputable def drazinCoreNilpotentEquiv (A : X →L[𝕜] X) :
    (drazinCoreSubmodule A × drazinNilSubmodule A) ≃L[𝕜] X :=
  Submodule.prodEquivOfIsTopCompl (drazinCoreSubmodule A) (drazinNilSubmodule A)
    (isTopCompl_drazinCore_drazinNil A)

/-- Definitional unfolding of `drazinCoreNilpotentEquiv`. -/
theorem drazinCoreNilpotentEquiv_def (A : X →L[𝕜] X) :
    drazinCoreNilpotentEquiv A =
      Submodule.prodEquivOfIsTopCompl (drazinCoreSubmodule A) (drazinNilSubmodule A)
        (isTopCompl_drazinCore_drazinNil A) := rfl

/-- Evaluation of `drazinCoreNilpotentEquiv` on pairs. -/
@[simp, grind =] theorem drazinCoreNilpotentEquiv_apply (A : X →L[𝕜] X)
    (p : drazinCoreSubmodule A × drazinNilSubmodule A) :
    drazinCoreNilpotentEquiv A p = (p.1 : X) + (p.2 : X) := rfl

/-- The core subspace $\mathcal{R}(A A^D)$ is invariant under $A$. -/
theorem drazinCore_invariant (A : X →L[𝕜] X) :
    ∀ x ∈ drazinCoreSubmodule A, A x ∈ drazinCoreSubmodule A := by
  rintro _ ⟨y, rfl⟩
  refine ⟨A y, ?_⟩
  have h : (A * drazinInverse A) * A = A * (A * drazinInverse A) := by
    rw [mul_assoc, ← (commute_drazinInverse A).eq, ← mul_assoc]
  exact congrArg (fun f : X →L[𝕜] X ↦ f y) h

/-- The nilpotent subspace $\mathcal{N}(A A^D)$ is invariant under $A$. -/
theorem drazinNil_invariant (A : X →L[𝕜] X) :
    ∀ x ∈ drazinNilSubmodule A, A x ∈ drazinNilSubmodule A := by
  intro x hx
  rw [drazinNilSubmodule, LinearMap.mem_ker] at hx ⊢
  have hcomm : (A * drazinInverse A) * A = A * (A * drazinInverse A) := by
    rw [mul_assoc, ← (commute_drazinInverse A).eq, ← mul_assoc]
  change ((A * drazinInverse A) * A) x = 0
  rw [hcomm, mul_apply_eq_comp]
  exact congrArg A hx |>.trans (map_zero A)

/-- For any bounded linear operator $A \in \mathcal{B}(X)$, its restriction to
$\mathcal{R}(A A^D)$ is invertible. -/
theorem isUnit_drazinCore_restrict (A : X →L[𝕜] X) :
    IsUnit (A.restrict (drazinCore_invariant A)) := by
  have hD_inv : ∀ x ∈ drazinCoreSubmodule A, drazinInverse A x ∈ drazinCoreSubmodule A := by
    rintro _ ⟨y, rfl⟩
    refine ⟨drazinInverse A y, ?_⟩
    have hL : (A * drazinInverse A) * drazinInverse A = drazinInverse A := by
      rw [(commute_drazinInverse A).eq, drazinInverse_mul_self]
    have hR : drazinInverse A * (A * drazinInverse A) = drazinInverse A := by
      rw [← mul_assoc, drazinInverse_mul_self]
    exact congrArg (fun f : X →L[𝕜] X ↦ f y) (hL.trans hR.symm)
  have hidem : IsIdempotentElem (A * drazinInverse A) :=
    isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self A)
  refine ⟨⟨A.restrict (drazinCore_invariant A), (drazinInverse A).restrict hD_inv, ?_, ?_⟩, rfl⟩
  · ext ⟨_, ⟨y, rfl⟩⟩
    exact congrArg (fun f : X →L[𝕜] X ↦ f y)
      (show A * (drazinInverse A * (A * drazinInverse A)) = A * drazinInverse A by
        rw [← mul_assoc (drazinInverse A), drazinInverse_mul_self])
  · ext ⟨_, ⟨y, rfl⟩⟩
    exact congrArg (fun f : X →L[𝕜] X ↦ f y)
      (show drazinInverse A * (A * (A * drazinInverse A)) = A * drazinInverse A by
        rw [← mul_assoc, ← (commute_drazinInverse A).eq, hidem.eq])

private lemma coe_pow_restrict {A : X →L[𝕜] X} {p : Submodule 𝕜 X} (hp : ∀ x ∈ p, A x ∈ p)
    (n : ℕ) (x : p) : (((A.restrict hp) ^ n) x : X) = (A ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.coe_restrict_apply, ih]

/-- For a Drazin-invertible operator $A$, its restriction to $\mathcal{N}(A A^D)$ is
nilpotent. -/
theorem isNilpotent_drazinNil_restrict {A : X →L[𝕜] X} (hA : IsDrazinInvertible A) :
    IsNilpotent (A.restrict (drazinNil_invariant A)) := by
  rcases hA.isNilpotent_mul_drazinSpectralIdempotent with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  ext ⟨x, hx⟩
  rw [coe_pow_restrict (drazinNil_invariant A) k ⟨x, hx⟩]
  have hx0 : (A * drazinInverse A) x = 0 := LinearMap.mem_ker.mp hx
  have hpow_eq : ∀ n : ℕ, (A ^ n) x = ((A * drazinSpectralIdempotent A) ^ n) x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      have hx0n : (A * drazinInverse A) ((A ^ n) x) = 0 := by
        have hc : Commute (A ^ n) (A * drazinInverse A) :=
          ((Commute.refl A).mul_right (commute_drazinInverse A)).pow_left n
        change ((A * drazinInverse A) * A ^ n) x = 0
        rw [← hc.eq, mul_apply_eq_comp, hx0, map_zero]
      rw [drazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc, sub_apply,
        show (A * A * drazinInverse A) ((A ^ n) x) = A ((A * drazinInverse A) ((A ^ n) x)) by
          rw [mul_assoc A A]; rfl, hx0n, map_zero, sub_zero]
  simp [hpow_eq k, hk]

/-- For $k \ge \mathrm{ind}(A)$, $\mathcal{R}(A A^D) = \mathcal{R}(A^k)$. -/
theorem drazinCore_eq_range_pow {A : X →L[𝕜] X} (hA : IsDrazinInvertible A) {k : ℕ}
    (hk : drazinIndex A ≤ k) :
    drazinCoreSubmodule A = LinearMap.range ((A ^ k : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
  rcases k with _ | m
  · have hunit : IsUnit A := hA.drazinIndex_eq_zero_iff_isUnit.mp (Nat.eq_zero_of_le_zero hk)
    rw [drazinCoreSubmodule, drazinInverse_of_isUnit hunit, hunit.mul_val_inv, pow_zero]
  · have hD := hA.isDrazinInverseOf_drazinInverse.mono hk
    have hP_pow : A * drazinInverse A = A ^ (m + 1) * drazinInverse A ^ (m + 1) :=
      (pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse A)
        (drazinInverse_mul_self A) (Nat.succ_pos m)).symm
    have hpow_P : (A * drazinInverse A) * A ^ (m + 1) = A ^ (m + 1) := by
      have hcomm_p : Commute (A * drazinInverse A) (A ^ (m + 1)) :=
        ((Commute.refl A).mul_right (commute_drazinInverse A)).symm.pow_right (m + 1)
      rw [hcomm_p.eq, (commute_drazinInverse A).eq, ← mul_assoc, hD.pow_mul_self]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(drazinInverse A ^ (m + 1)) y, congrArg (fun f : X →L[𝕜] X ↦ f y) hP_pow.symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(A ^ (m + 1)) y, congrArg (fun f : X →L[𝕜] X ↦ f y) hpow_P⟩

/-- For $k \ge \mathrm{ind}(A)$, $\mathcal{N}(A A^D) = \mathcal{N}(A^k)$. -/
theorem drazinNil_eq_ker_pow {A : X →L[𝕜] X} (hA : IsDrazinInvertible A) {k : ℕ}
    (hk : drazinIndex A ≤ k) :
    drazinNilSubmodule A = LinearMap.ker ((A ^ k : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
  rcases k with _ | m
  · have hunit : IsUnit A := hA.drazinIndex_eq_zero_iff_isUnit.mp (Nat.eq_zero_of_le_zero hk)
    rw [drazinNilSubmodule, drazinInverse_of_isUnit hunit, hunit.mul_val_inv, pow_zero]
  · have hD := hA.isDrazinInverseOf_drazinInverse.mono hk
    have hP_pow : A * drazinInverse A = drazinInverse A ^ (m + 1) * A ^ (m + 1) := by
      rw [← ((commute_drazinInverse A).pow_pow (m + 1) (m + 1)).eq,
        pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse A)
          (drazinInverse_mul_self A) (Nat.succ_pos m)]
    have hpow_P : A ^ (m + 1) * (A * drazinInverse A) = A ^ (m + 1) := by
      rw [← mul_assoc, ← pow_succ, hD.pow_succ_mul_eq_pow le_rfl]
    ext x
    simp only [drazinNilSubmodule, LinearMap.mem_ker]
    constructor
    · intro hx
      change (A ^ (m + 1)) x = 0
      rw [← hpow_P, mul_apply_eq_comp]
      change (A ^ (m + 1)) (((A * drazinInverse A : X →L[𝕜] X) : X →ₗ[𝕜] X) x) = 0
      rw [hx, map_zero]
    · intro hx
      change (A * drazinInverse A) x = 0
      rw [hP_pow, mul_apply_eq_comp]
      change (drazinInverse A ^ (m + 1)) (((A ^ (m + 1) : X →L[𝕜] X) : X →ₗ[𝕜] X) x) = 0
      rw [hx, map_zero]

/-- Conjugation of $A \in \mathcal{B}(X)$ by `drazinCoreNilpotentEquiv A` gives the block
diagonal operator $A_1 \oplus A_2$ on $\mathcal{R}(A A^D) \times \mathcal{N}(A A^D)$. -/
theorem drazinCoreNilpotentEquiv_conj (A : X →L[𝕜] X) :
    (drazinCoreNilpotentEquiv A).symm.toContinuousLinearMap ∘L A ∘L
        (drazinCoreNilpotentEquiv A).toContinuousLinearMap =
      (A.restrict (drazinCore_invariant A)).prodMap (A.restrict (drazinNil_invariant A)) := by
  apply ContinuousLinearMap.ext
  intro p
  apply (drazinCoreNilpotentEquiv A).injective
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  change A ((p.1 : X) + (p.2 : X)) = (A (p.1 : X) : X) + (A (p.2 : X) : X)
  exact map_add A (p.1 : X) (p.2 : X)

end CoreNilpotentSplitting

/-! ### 4. Conjugation Ring Equivalence and Block Splitting Helpers -/

section SplittingHelpers

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Conjugation by a continuous linear equivalence $e : Y \simeq_L X$ as a ring isomorphism
$(X \to_L X) \simeq+* (Y \to_L Y)$. -/
def conjCLMRingEquiv (e : Y ≃L[𝕜] X) : (X →L[𝕜] X) ≃+* (Y →L[𝕜] Y) where
  toFun T := e.symm.toContinuousLinearMap ∘L T ∘L e.toContinuousLinearMap
  invFun S := e.toContinuousLinearMap ∘L S ∘L e.symm.toContinuousLinearMap
  left_inv T := by apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.comp_apply]
  right_inv S := by apply ContinuousLinearMap.ext; intro y; simp [ContinuousLinearMap.comp_apply]
  map_mul' T₁ T₂ := by apply ContinuousLinearMap.ext; intro y; simp [mul_apply_eq_comp]
  map_add' T₁ T₂ := by apply ContinuousLinearMap.ext; intro y; simp [ContinuousLinearMap.comp_apply]

/-- Definitional unfolding of `conjCLMRingEquiv`. -/
theorem conjCLMRingEquiv_def (e : Y ≃L[𝕜] X) (T : X →L[𝕜] X) :
    conjCLMRingEquiv e T = e.symm.toContinuousLinearMap ∘L T ∘L e.toContinuousLinearMap := rfl

/-- Evaluation of `conjCLMRingEquiv`. -/
@[simp] theorem conjCLMRingEquiv_apply (e : Y ≃L[𝕜] X) (T : X →L[𝕜] X) :
    conjCLMRingEquiv e T = e.symm.toContinuousLinearMap ∘L T ∘L e.toContinuousLinearMap := rfl

private lemma ringEquiv_isUnit_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (a : R) : IsUnit (e a) ↔ IsUnit a :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

private lemma ringEquiv_isNilpotent_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (a : R) : IsNilpotent (e a) ↔ IsNilpotent a :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

private lemma ring_inverse_eq_of_mul {R : Type*} [Ring R] {a b : R}
    (hab : a * b = 1) (hba : b * a = 1) : Ring.inverse a = b :=
  Ring.inverse_unit ⟨a, b, hab, hba⟩

/-- Conjugation preserves unitness of operators. -/
theorem conjCLMRingEquiv_isUnit_iff (e : Y ≃L[𝕜] X) (T : X →L[𝕜] X) :
    IsUnit (conjCLMRingEquiv e T) ↔ IsUnit T :=
  ringEquiv_isUnit_iff (conjCLMRingEquiv e) T

/-- Conjugation preserves nilpotence of operators. -/
theorem conjCLMRingEquiv_isNilpotent_iff (e : Y ≃L[𝕜] X) (T : X →L[𝕜] X) :
    IsNilpotent (conjCLMRingEquiv e T) ↔ IsNilpotent T :=
  ringEquiv_isNilpotent_iff (conjCLMRingEquiv e) T

/-- Conjugation commutes with `Ring.inverse`. -/
theorem conjCLMRingEquiv_map_inverse (e : Y ≃L[𝕜] X) (T : X →L[𝕜] X) :
    conjCLMRingEquiv e (Ring.inverse T) = Ring.inverse (conjCLMRingEquiv e T) := by
  by_cases hT : IsUnit T
  · rcases hT with ⟨u, rfl⟩
    rw [Ring.inverse_unit u]
    exact (ring_inverse_eq_of_mul (by rw [← map_mul, u.mul_inv, map_one])
      (by rw [← map_mul, u.inv_mul, map_one])).symm
  · have hnT : ¬ IsUnit (conjCLMRingEquiv e T) :=
      mt (conjCLMRingEquiv_isUnit_iff e T).mp hT
    rw [Ring.inverse_non_unit T hT, map_zero, Ring.inverse_non_unit _ hnT]

/-- Addition distributes into `ContinuousLinearMap.prodMap`. -/
@[simp] theorem prodMap_add {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (A₁ B₁ : X₁ →L[𝕜] X₁) (A₂ B₂ : X₂ →L[𝕜] X₂) :
    (A₁.prodMap A₂) + (B₁.prodMap B₂) = (A₁ + B₁).prodMap (A₂ + B₂) := by ext p <;> simp

/-- Subtraction distributes into `ContinuousLinearMap.prodMap`. -/
@[simp] theorem prodMap_sub {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (A₁ B₁ : X₁ →L[𝕜] X₁) (A₂ B₂ : X₂ →L[𝕜] X₂) :
    (A₁.prodMap A₂) - (B₁.prodMap B₂) = (A₁ - B₁).prodMap (A₂ - B₂) := by ext p <;> simp

/-- Multiplication distributes into `ContinuousLinearMap.prodMap`. -/
@[simp] theorem prodMap_mul {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (A₁ B₁ : X₁ →L[𝕜] X₁) (A₂ B₂ : X₂ →L[𝕜] X₂) :
    (A₁.prodMap A₂) * (B₁.prodMap B₂) = (A₁ * B₁).prodMap (A₂ * B₂) := by
  ext p <;> simp [mul_apply_eq_comp]

/-- Negation distributes into `ContinuousLinearMap.prodMap`. -/
@[simp] theorem prodMap_neg {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (A₁ : X₁ →L[𝕜] X₁) (A₂ : X₂ →L[𝕜] X₂) :
    -(A₁.prodMap A₂) = (-A₁).prodMap (-A₂) := by ext p <;> simp

/-- Identity as a `ContinuousLinearMap.prodMap`. -/
@[simp] theorem prodMap_one {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] :
    (1 : X₁ →L[𝕜] X₁).prodMap (1 : X₂ →L[𝕜] X₂) = 1 := by ext p <;> simp

/-- Zero as a `ContinuousLinearMap.prodMap`. -/
@[simp] theorem prodMap_zero {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂] :
    (0 : X₁ →L[𝕜] X₁).prodMap (0 : X₂ →L[𝕜] X₂) = 0 := by ext p <;> simp

/-- Powers distribute into `ContinuousLinearMap.prodMap`. -/
theorem prodMap_pow {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (A₁ : X₁ →L[𝕜] X₁) (A₂ : X₂ →L[𝕜] X₂) (n : ℕ) :
    (A₁.prodMap A₂) ^ n = (A₁ ^ n).prodMap (A₂ ^ n) := by
  induction n with
  | zero => simp [prodMap_one]
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ, prodMap_mul]

/-- Finite sums distribute into `ContinuousLinearMap.prodMap`. -/
theorem prodMap_sum {X₁ X₂ ι : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (s : Finset ι) (f₁ : ι → X₁ →L[𝕜] X₁) (f₂ : ι → X₂ →L[𝕜] X₂) :
    (∑ i ∈ s, (f₁ i).prodMap (f₂ i)) = (∑ i ∈ s, f₁ i).prodMap (∑ i ∈ s, f₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prodMap_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, prodMap_add]

/-- A block-diagonal operator `T₁.prodMap T₂` is nilpotent if and only if both blocks are
nilpotent. -/
theorem isNilpotent_prodMap_iff {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (T₁ : X₁ →L[𝕜] X₁) (T₂ : X₂ →L[𝕜] X₂) :
    IsNilpotent (T₁.prodMap T₂) ↔ IsNilpotent T₁ ∧ IsNilpotent T₂ := by
  constructor
  · rintro ⟨k, hk⟩
    rw [prodMap_pow] at hk
    refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
    · ext x; simpa using congrArg (fun F : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (F (x, 0)).1) hk
    · ext x; simpa using congrArg (fun F : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (F (0, x)).2) hk
  · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine ⟨k₁ + k₂, ?_⟩
    rw [prodMap_pow, pow_add, hk₁, zero_mul, pow_add, hk₂, mul_zero, prodMap_zero]

/-- A block-diagonal operator `T₁.prodMap T₂` is a unit if and only if both blocks are units. -/
theorem isUnit_prodMap_iff {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (T₁ : X₁ →L[𝕜] X₁) (T₂ : X₂ →L[𝕜] X₂) :
    IsUnit (T₁.prodMap T₂) ↔ IsUnit T₁ ∧ IsUnit T₂ := by
  constructor
  · rintro ⟨u, hu⟩
    let E₁ : (X₁ × X₂) →L[𝕜] (X₁ × X₂) := (1 : X₁ →L[𝕜] X₁).prodMap (0 : X₂ →L[𝕜] X₂)
    have hinv_comm : Commute (↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) E₁ :=
      Commute.units_inv_left (hu ▸ by ext p <;> simp [E₁])
    have hU : (↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) * T₁.prodMap T₂ = 1 ∧
        T₁.prodMap T₂ * (↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) = 1 :=
      ⟨hu ▸ u.inv_mul, hu ▸ u.mul_inv⟩
    let V₁ : X₁ →L[𝕜] X₁ :=
      (ContinuousLinearMap.fst 𝕜 X₁ X₂).comp
        ((↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)).comp (ContinuousLinearMap.inl 𝕜 X₁ X₂))
    let V₂ : X₂ →L[𝕜] X₂ :=
      (ContinuousLinearMap.snd 𝕜 X₁ X₂).comp
        ((↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)).comp (ContinuousLinearMap.inr 𝕜 X₁ X₂))
    have hdiag_l : ∀ x : X₂, ((↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (0, x)).1 = 0 := fun x ↦ by
      have h := congrArg (fun F : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (F (0, x)).1) hinv_comm.eq
      have hz : (↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (0, 0) = 0 := map_zero _
      simpa [E₁, mul_apply_eq_comp, show ((0 : X₁), (0 : X₂)) = 0 from rfl, hz] using h.symm
    have hdiag_r : ∀ x : X₁, ((↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (x, 0)).2 = 0 := fun x ↦ by
      have h := congrArg (fun F : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (F (x, 0)).2) hinv_comm.eq
      have hz : (↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (0, 0) = 0 := map_zero _
      simpa [E₁, mul_apply_eq_comp, show ((0 : X₁), (0 : X₂)) = 0 from rfl, hz] using h
    refine ⟨⟨⟨T₁, V₁, ?_, ?_⟩, rfl⟩, ⟨⟨T₂, V₂, ?_, ?_⟩, rfl⟩⟩
    · ext x
      have h := congrArg (fun F : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (F (x, 0)).1) hU.2
      have hx : ((↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (x, 0)) = (V₁ x, 0) := by
        ext <;> simp [V₁, hdiag_r]
      have h' : (T₁.prodMap T₂ ((↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (x, 0))).1 = x := by
        simpa [mul_apply_eq_comp] using h
      rw [hx] at h'; simpa [mul_apply_eq_comp] using h'
    · ext x
      simpa [V₁, mul_apply_eq_comp] using
        congrArg (fun F : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (F (x, 0)).1) hU.1
    · ext x
      have h := congrArg (fun F : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (F (0, x)).2) hU.2
      have hx : ((↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (0, x)) = (0, V₂ x) := by
        ext <;> simp [V₂, hdiag_l]
      have h' : (T₁.prodMap T₂ ((↑u⁻¹ : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (0, x))).2 = x := by
        simpa [mul_apply_eq_comp] using h
      rw [hx] at h'; simpa [mul_apply_eq_comp] using h'
    · ext x
      simpa [V₂, mul_apply_eq_comp] using
        congrArg (fun F : (X₁ × X₂) →L[𝕜] (X₁ × X₂) ↦ (F (0, x)).2) hU.1
  · rintro ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
    refine ⟨⟨u₁.val.prodMap u₂.val, (↑u₁⁻¹ : X₁ →L[𝕜] X₁).prodMap (↑u₂⁻¹ : X₂ →L[𝕜] X₂), ?_, ?_⟩,
      rfl⟩
    · rw [prodMap_mul, u₁.mul_inv, u₂.mul_inv, prodMap_one]
    · rw [prodMap_mul, u₁.inv_mul, u₂.inv_mul, prodMap_one]

/-- Inverse of a block-diagonal unit `T₁.prodMap T₂`. -/
theorem ring_inverse_prodMap {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} (h₁ : IsUnit T₁) (h₂ : IsUnit T₂) :
    Ring.inverse (T₁.prodMap T₂) = (Ring.inverse T₁).prodMap (Ring.inverse T₂) :=
  ring_inverse_eq_of_mul
    (by rw [prodMap_mul, Ring.mul_inverse_cancel _ h₁, Ring.mul_inverse_cancel _ h₂, prodMap_one])
    (by rw [prodMap_mul, Ring.inverse_mul_cancel _ h₁, Ring.inverse_mul_cancel _ h₂, prodMap_one])

/-- Invariance of $\mathcal{R}(A A^D)$ under any operator $B$ commuting with $A A^D$. -/
theorem invariant_drazinCore_of_commute {A B : X →L[𝕜] X}
    (hcomm : Commute (A * drazinInverse A) B) :
    ∀ x ∈ drazinCoreSubmodule A, B x ∈ drazinCoreSubmodule A := by
  rintro _ ⟨y, rfl⟩
  refine ⟨B y, ?_⟩
  simpa [mul_apply_eq_comp] using congrArg (fun f : X →L[𝕜] X ↦ f y) hcomm.eq

/-- Invariance of $\mathcal{N}(A A^D)$ under any operator $B$ commuting with $A A^D$. -/
theorem invariant_drazinNil_of_commute {A B : X →L[𝕜] X}
    (hcomm : Commute (A * drazinInverse A) B) :
    ∀ x ∈ drazinNilSubmodule A, B x ∈ drazinNilSubmodule A := by
  intro x hx
  rw [drazinNilSubmodule, LinearMap.mem_ker] at hx ⊢
  change ((A * drazinInverse A) * B) x = 0
  rw [hcomm.eq, mul_apply_eq_comp]
  exact (congrArg B hx).trans (map_zero B)

/-- Conjugation of $A$ along its core--nilpotent splitting yields $A_1 \oplus A_2$. -/
theorem conj_drazinCoreNilpotent_self (A : X →L[𝕜] X) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A) A =
      (A.restrict (drazinCore_invariant A)).prodMap (A.restrict (drazinNil_invariant A)) :=
  drazinCoreNilpotentEquiv_conj A

/-- Conjugation of an $A A^D$-commuting operator $B$ along the core--nilpotent splitting of $A$
yields $B_1 \oplus B_2$. -/
theorem conj_drazinCoreNilpotent_of_commute {A B : X →L[𝕜] X}
    (hcomm : Commute (A * drazinInverse A) B) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A) B =
      (B.restrict (invariant_drazinCore_of_commute hcomm)).prodMap
        (B.restrict (invariant_drazinNil_of_commute hcomm)) := by
  apply ContinuousLinearMap.ext; intro p
  apply (drazinCoreNilpotentEquiv A).injective
  simp only [conjCLMRingEquiv_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  change B ((p.1 : X) + (p.2 : X)) = (B (p.1 : X) : X) + (B (p.2 : X) : X)
  exact map_add B (p.1 : X) (p.2 : X)

/-- Conjugation of $A^D$ along the core--nilpotent splitting of $A$. -/
theorem conj_drazinCoreNilpotent_drazinInverse_self {A : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A) (drazinInverse A) =
      (drazinInverse (A.restrict (drazinCore_invariant A))).prodMap 0 := by
  rw [(conjCLMRingEquiv (drazinCoreNilpotentEquiv A)).map_drazinInverse,
    conj_drazinCoreNilpotent_self,
    drazinInverse_prodMap (isUnit_drazinCore_restrict A).isDrazinInvertible
      (isNilpotent_drazinNil_restrict hA).isDrazinInvertible,
    drazinInverse_of_isNilpotent (isNilpotent_drazinNil_restrict hA)]

/-- Core and nilpotent restrictions of a Drazin-invertible $A A^D$-commuting operator $B$ are
Drazin invertible. -/
theorem isDrazinInvertible_restrict_of_commute {A B : X →L[𝕜] X}
    (hB : IsDrazinInvertible B) (hcomm : Commute (A * drazinInverse A) B) :
    IsDrazinInvertible (B.restrict (invariant_drazinCore_of_commute hcomm)) ∧
      IsDrazinInvertible (B.restrict (invariant_drazinNil_of_commute hcomm)) := by
  have h := hB
  rw [← (conjCLMRingEquiv (drazinCoreNilpotentEquiv A)).isDrazinInvertible_iff,
    conj_drazinCoreNilpotent_of_commute hcomm, isDrazinInvertible_prodMap_iff] at h
  exact h

/-- Conjugation of $B^D$ along the core--nilpotent splitting of $A$ when $A A^D B = B A A^D$. -/
theorem conj_drazinCoreNilpotent_drazinInverse_of_commute {A B : X →L[𝕜] X}
    (hB : IsDrazinInvertible B) (hcomm : Commute (A * drazinInverse A) B) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A) (drazinInverse B) =
      (drazinInverse (B.restrict (invariant_drazinCore_of_commute hcomm))).prodMap
        (drazinInverse (B.restrict (invariant_drazinNil_of_commute hcomm))) := by
  have h12 := isDrazinInvertible_restrict_of_commute hB hcomm
  rw [(conjCLMRingEquiv (drazinCoreNilpotentEquiv A)).map_drazinInverse,
    conj_drazinCoreNilpotent_of_commute hcomm, drazinInverse_prodMap h12.1 h12.2]

/-- The restriction of $A$ to $\mathcal{N}(A A^D)$ vanishes at power `drazinIndex A`. -/
theorem pow_drazinIndex_drazinNil_restrict_eq_zero {A : X →L[𝕜] X}
    (hA : IsDrazinInvertible A) :
    (A.restrict (drazinNil_invariant A)) ^ drazinIndex A = 0 := by
  rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | _
  · rw [hk0, pow_zero]
    have hunit : IsUnit A := hA.drazinIndex_eq_zero_iff_isUnit.mp hk0
    have hP1 : A * drazinInverse A = 1 := by
      rw [drazinInverse_of_isUnit hunit, hunit.mul_val_inv]
    ext ⟨x, hx⟩
    rw [drazinNilSubmodule, LinearMap.mem_ker] at hx
    have hx0 : (A * drazinInverse A) x = 0 := hx
    rw [hP1] at hx0; simpa using hx0
  · ext ⟨x, hx⟩
    have hcoe : ∀ n : ℕ, (((A.restrict (drazinNil_invariant A)) ^ n) ⟨x, hx⟩ : X) =
        (A ^ n) x := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          ContinuousLinearMap.coe_restrict_apply, ih]
    rw [hcoe]
    have hpow := hA.isDrazinInverseOf_drazinInverse.pow_mul_self
    have hx0 : (A * drazinInverse A) x = 0 := LinearMap.mem_ker.mp hx
    have h1 : (A ^ drazinIndex A) x = (A ^ drazinIndex A * (1 - A * drazinInverse A)) x := by
      rw [mul_sub, mul_one, sub_apply]
      have hz : (A ^ drazinIndex A * (A * drazinInverse A)) x = 0 := by
        change (A ^ drazinIndex A) ((A * drazinInverse A) x) = 0; rw [hx0, map_zero]
      rw [hz, sub_zero]
    rw [h1, mul_sub, mul_one, (commute_drazinInverse A).eq, ← mul_assoc, hpow, sub_self,
      zero_apply, zero_apply, Submodule.coe_zero]

private def diagBlock11 {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (T : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) : X₁ →L[𝕜] X₁ :=
  (ContinuousLinearMap.fst 𝕜 X₁ X₂).comp (T.comp (ContinuousLinearMap.inl 𝕜 X₁ X₂))

private def diagBlock22 {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (T : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) : X₂ →L[𝕜] X₂ :=
  (ContinuousLinearMap.snd 𝕜 X₁ X₂).comp (T.comp (ContinuousLinearMap.inr 𝕜 X₁ X₂))

private lemma diagBlock11_prodMap {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (M₁ : X₁ →L[𝕜] X₁) (M₂ : X₂ →L[𝕜] X₂) :
    diagBlock11 (M₁.prodMap M₂) = M₁ := by
  ext x; simp [diagBlock11]

private lemma diagBlock22_prodMap {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (M₁ : X₁ →L[𝕜] X₁) (M₂ : X₂ →L[𝕜] X₂) :
    diagBlock22 (M₁.prodMap M₂) = M₂ := by
  ext x; simp [diagBlock22]

private lemma diagBlock11_prodMap_mul {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (M₁ : X₁ →L[𝕜] X₁) (M₂ : X₂ →L[𝕜] X₂) (T : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) :
    diagBlock11 (M₁.prodMap M₂ * T) = M₁ * diagBlock11 T := by
  ext x; simp [diagBlock11, mul_apply_eq_comp]

private lemma diagBlock11_mul_prodMap {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (T : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (N₁ : X₁ →L[𝕜] X₁) (N₂ : X₂ →L[𝕜] X₂) :
    diagBlock11 (T * N₁.prodMap N₂) = diagBlock11 T * N₁ := by
  ext x; simp [diagBlock11, mul_apply_eq_comp]

private lemma diagBlock22_prodMap_mul {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (M₁ : X₁ →L[𝕜] X₁) (M₂ : X₂ →L[𝕜] X₂) (T : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) :
    diagBlock22 (M₁.prodMap M₂ * T) = M₂ * diagBlock22 T := by
  ext x; simp [diagBlock22, mul_apply_eq_comp]

private lemma diagBlock22_mul_prodMap {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (T : (X₁ × X₂) →L[𝕜] (X₁ × X₂)) (N₁ : X₁ →L[𝕜] X₁) (N₂ : X₂ →L[𝕜] X₂) :
    diagBlock22 (T * N₁.prodMap N₂) = diagBlock22 T * N₂ := by
  ext x; simp [diagBlock22, mul_apply_eq_comp]

/-- Conjugation of the spectral projection $A A^D$ along the core--nilpotent splitting gives
$I \oplus 0$. -/
theorem conj_projCore_projNil (A : X →L[𝕜] X) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A) (A * drazinInverse A) =
      (1 : drazinCoreSubmodule A →L[𝕜] drazinCoreSubmodule A).prodMap
        (0 : drazinNilSubmodule A →L[𝕜] drazinNilSubmodule A) := by
  apply ContinuousLinearMap.ext; intro p
  apply (drazinCoreNilpotentEquiv A).injective
  simp only [conjCLMRingEquiv_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hidem : IsIdempotentElem (A * drazinInverse A) :=
    isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self A)
  have h1 : (A * drazinInverse A) (p.1 : X) = (p.1 : X) := by
    rcases p.1.2 with ⟨y, hy⟩
    have hy' : (A * drazinInverse A) y = (p.1 : X) := hy
    rw [← hy']
    exact congrArg (fun f : X →L[𝕜] X ↦ f y) hidem.eq
  have h2 : (A * drazinInverse A) (p.2 : X) = 0 := LinearMap.mem_ker.mp p.2.2
  change (A * drazinInverse A) ((p.1 : X) + (p.2 : X)) = (p.1 : X) + 0
  rw [map_add, h1, h2]

/-- Conjugation of the spectral idempotent $I - A A^D$ along the core--nilpotent splitting gives
$0 \oplus I$. -/
theorem conj_one_sub_proj (A : X →L[𝕜] X) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A) (1 - A * drazinInverse A) =
      (0 : drazinCoreSubmodule A →L[𝕜] drazinCoreSubmodule A).prodMap
        (1 : drazinNilSubmodule A →L[𝕜] drazinNilSubmodule A) := by
  rw [map_sub, map_one, conj_projCore_projNil, ← prodMap_one, prodMap_sub, sub_self, sub_zero]

/-- $A$-weak commutativity restricts to both blocks of the core--nilpotent splitting of $A$. -/
theorem isLeftWeaklyCommutative_restrict {A B : X →L[𝕜] X} (hA : IsDrazinInvertible A)
    (hB : Commute (A * drazinInverse A) B) (h : IsLeftWeaklyCommutative A B) :
    IsLeftWeaklyCommutative (A.restrict (drazinCore_invariant A))
        (B.restrict (invariant_drazinCore_of_commute hB)) ∧
      IsLeftWeaklyCommutative (A.restrict (drazinNil_invariant A))
        (B.restrict (invariant_drazinNil_of_commute hB)) := by
  rcases h with ⟨C₁, h1, h2⟩
  have hcomm := commute_mul_drazinInverse_of_eq_mul_of_mul_eq hA h1 h2
  refine ⟨⟨C₁.restrict (invariant_drazinCore_of_commute hcomm.2), ?_, ?_⟩,
    ⟨C₁.restrict (invariant_drazinNil_of_commute hcomm.2), ?_, ?_⟩⟩
  · ext ⟨x, hx⟩; exact congrArg (fun F : X →L[𝕜] X ↦ F x) h1
  · ext ⟨x, hx⟩; exact congrArg (fun F : X →L[𝕜] X ↦ F x) h2
  · ext ⟨x, hx⟩; exact congrArg (fun F : X →L[𝕜] X ↦ F x) h1
  · ext ⟨x, hx⟩; exact congrArg (fun F : X →L[𝕜] X ↦ F x) h2

/-- $B$-weak commutativity restricts to both blocks of the core--nilpotent splitting of $A$ when
$A A^D B = B A A^D$. -/
theorem isRightWeaklyCommutative_restrict {A B : X →L[𝕜] X}
    (hP : Commute (A * drazinInverse A) B) (hR : IsRightWeaklyCommutative A B) :
    IsRightWeaklyCommutative (A.restrict (drazinCore_invariant A))
        (B.restrict (invariant_drazinCore_of_commute hP)) ∧
      IsRightWeaklyCommutative (A.restrict (drazinNil_invariant A))
        (B.restrict (invariant_drazinNil_of_commute hP)) := by
  rcases hR with ⟨C₂, h1, h2⟩
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  have h1' := congrArg ϕ h1
  have h2' := congrArg ϕ h2
  rw [map_mul, map_mul, conj_drazinCoreNilpotent_self, conj_drazinCoreNilpotent_of_commute hP]
    at h1' h2'
  refine ⟨⟨diagBlock11 (ϕ C₂), ?_, ?_⟩, ⟨diagBlock22 (ϕ C₂), ?_, ?_⟩⟩
  · have hb := congrArg diagBlock11 h1'
    rwa [diagBlock11_prodMap_mul, diagBlock11_prodMap_mul, diagBlock11_prodMap] at hb
  · have hb := congrArg diagBlock11 h2'
    rwa [diagBlock11_mul_prodMap, diagBlock11_mul_prodMap, diagBlock11_prodMap] at hb
  · have hb := congrArg diagBlock22 h1'
    rwa [diagBlock22_prodMap_mul, diagBlock22_prodMap_mul, diagBlock22_prodMap] at hb
  · have hb := congrArg diagBlock22 h2'
    rwa [diagBlock22_mul_prodMap, diagBlock22_mul_prodMap, diagBlock22_prodMap] at hb

/-- $\{A, B\}$-weak commutativity restricts to both blocks of the core--nilpotent splitting of
$A$. -/
theorem isWeaklyCommutativePair_restrict {A B : X →L[𝕜] X} (hA : IsDrazinInvertible A)
    (hB : Commute (A * drazinInverse A) B) (hwc : IsWeaklyCommutativePair A B) :
    IsWeaklyCommutativePair (A.restrict (drazinCore_invariant A))
        (B.restrict (invariant_drazinCore_of_commute hB)) ∧
      IsWeaklyCommutativePair (A.restrict (drazinNil_invariant A))
        (B.restrict (invariant_drazinNil_of_commute hB)) :=
  let hL := isLeftWeaklyCommutative_restrict hA hB hwc.1
  let hR := isRightWeaklyCommutative_restrict hB hwc.2
  ⟨⟨hL.1, hR.1⟩, ⟨hL.2, hR.2⟩⟩

/-- Drazin invertibility of $A A^D (A + B)$ reduces to that of the core block sum $A_1 + B_1$. -/
theorem isDrazinInvertible_leftProj_mul_add_iff_core {A B : X →L[𝕜] X}
    (hP : Commute (A * drazinInverse A) B) :
    IsDrazinInvertible (A * drazinInverse A * (A + B)) ↔
      IsDrazinInvertible
        (A.restrict (drazinCore_invariant A) +
          B.restrict (invariant_drazinCore_of_commute hP)) := by
  let ϕ := conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
  rw [← ϕ.isDrazinInvertible_iff, map_mul, map_add, conj_projCore_projNil,
    conj_drazinCoreNilpotent_self, conj_drazinCoreNilpotent_of_commute hP, prodMap_add,
    prodMap_mul, one_mul, zero_mul, isDrazinInvertible_prodMap_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isDrazinInvertible_zero⟩⟩

/-- Conjugation of $\sum_{n < k} (A^D)^{2n} (-AB)^n$ along the core--nilpotent splitting of
$A$. -/
theorem conj_drazinCoreNilpotent_sum_left {A B : X →L[𝕜] X} (hA : IsDrazinInvertible A)
    (hP : Commute (A * drazinInverse A) B) (k : ℕ) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
        (∑ n ∈ Finset.range k, drazinInverse A ^ (2 * n) * (-(A * B)) ^ n) =
      (∑ n ∈ Finset.range k,
          drazinInverse (A.restrict (drazinCore_invariant A)) ^ (2 * n) *
            (-(A.restrict (drazinCore_invariant A) *
              B.restrict (invariant_drazinCore_of_commute hP))) ^ n).prodMap
        (∑ n ∈ Finset.range k,
          (0 : drazinNilSubmodule A →L[𝕜] drazinNilSubmodule A) ^ (2 * n) *
            (-(A.restrict (drazinNil_invariant A) *
              B.restrict (invariant_drazinNil_of_commute hP))) ^ n) := by
  rw [map_sum, ← prodMap_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_pow, map_pow, map_neg, map_mul,
    conj_drazinCoreNilpotent_drazinInverse_self hA, conj_drazinCoreNilpotent_self,
    conj_drazinCoreNilpotent_of_commute hP, prodMap_mul, prodMap_neg, prodMap_pow, prodMap_pow,
    prodMap_mul]

/-- Conjugation of $\sum_{n < k} (-AB)^n (B^D)^{2n}$ along the core--nilpotent splitting of
$A$. -/
theorem conj_drazinCoreNilpotent_sum_right {A B : X →L[𝕜] X} (hB : IsDrazinInvertible B)
    (hP : Commute (A * drazinInverse A) B) (k : ℕ) :
    conjCLMRingEquiv (drazinCoreNilpotentEquiv A)
        (∑ n ∈ Finset.range k, (-(A * B)) ^ n * drazinInverse B ^ (2 * n)) =
      (∑ n ∈ Finset.range k,
          (-(A.restrict (drazinCore_invariant A) *
            B.restrict (invariant_drazinCore_of_commute hP))) ^ n *
            drazinInverse (B.restrict (invariant_drazinCore_of_commute hP)) ^ (2 * n)).prodMap
        (∑ n ∈ Finset.range k,
          (-(A.restrict (drazinNil_invariant A) *
            B.restrict (invariant_drazinNil_of_commute hP))) ^ n *
            drazinInverse (B.restrict (invariant_drazinNil_of_commute hP)) ^ (2 * n)) := by
  rw [map_sum, ← prodMap_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_pow, map_pow, map_neg, map_mul, conj_drazinCoreNilpotent_self,
    conj_drazinCoreNilpotent_of_commute hP, conj_drazinCoreNilpotent_drazinInverse_of_commute hB hP,
    prodMap_mul, prodMap_neg, prodMap_pow, prodMap_pow, prodMap_mul]

end SplittingHelpers

end Papers.arxiv_2312_05002
