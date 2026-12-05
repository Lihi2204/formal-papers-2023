module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "(weakly) (s,n)-closed
   hyperideals", arXiv:2305.13502, https://arxiv.org/abs/2305.13502. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13502.Defs
import Mathlib.Data.Nat.Prime.Basic

/-!
# Weakly `(s,n)`-Closed Hyperideals and Regularity Characterizations

This module formalizes the positive results of Section 3 of `arXiv:2305.13502` on weakly
$(s,n)$-closed hyperideals, $(s,n)$-tough-zero elements, $(s,n)$-regular / $(s,n)$-Regular
elements, and hyperring good homomorphisms.

## Main declarations

- `example_390_isWeaklySNClosed`: $\langle 390 \rangle$ is weakly $(s, 4)$-closed in the
  scaled hyperring $(\mathbb{Z}_{\{7, 11\}}, +, \circ)$ for all $s \in \mathbb{N}^+$.
- `iInf_isWeaklySNClosed`, `IsWeaklySNClosed.mono_right`, `not_isSNClosed_iff_exists_isSNToughZero`:
  intersection, right-exponent monotonicity, and tough-zero characterization of non-$(s,n)$-closed
  weakly $(s,n)$-closed $\mathbf{C}$-hyperideals.
- `thm18_isSNToughZero_add`: additive stability of $(s,n)$-tough-zero elements in strong
  $\mathbf{C}$-hyperideals.
- `thm20_nilpotent_weaklySNClosed_iff`: characterization of weakly $(s,n)$-closed hyperideals
  contained in the nilradical $\Upsilon$ when $G$ has a scalar identity and an $i$-set.
- `thm21_isSNRegular_iff`, `thm22_isSNBigRegular_succ`,
  `thm23_isSNBigRegular_of_isHyperInvertible`: $(s,n)$-regularity and $(s,n)$-Regularity
  theorems.
- `thm24_forall_isWeaklySNClosed_iff`: characterization of hyperrings in which every proper
  hyperideal is weakly $(s,n)$-closed (proved via the zero-multiplication hyperideal `0 ∘ 0`
  without assuming a scalar identity).
- `thmHomo_right`, `cor_quot_isWeaklySNClosed`: preservation under surjective good homomorphisms
  and quotients.

## Source correspondence

- `main.tex`: Section 3 (L257–L345).

## Formalization Notes

- L264 writes "$(s, t)$-closed" where "$(s, n)$-closed" is meant; formalized with `(s, n)`.
- Theorem 24 (L312–L316) does not assume a scalar identity, while its source proof invokes
  Theorems 20 and 23; here it is proved via the quotient by `zeroMulIdeal G = 0 ∘ 0`.
-/

public section

namespace Papers.arxiv_2305_13502

open PaperLib.Hyperring
open scoped Pointwise

/-! ### Example 390 and Basic Weakly `(s,n)`-Closed Properties (L261–L264) -/

section BasicProperties

private def scaledMulIdeal390 : Hyperideal (ScaledMulHyper ℤ ({7, 11} : Set ℤ)) where
  carrier := {x | (390 : ℤ) ∣ x.val}
  zero_mem' := by simp [ScaledMulHyper.val_zero]
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq, ScaledMulHyper.val_add]
    exact Int.dvd_add ha hb
  neg_mem' ha := by
    rw [Set.mem_ofPred_eq, ScaledMulHyper.val_neg]
    exact Int.dvd_neg.mpr ha
  hmul_mem_left' {r x} hx z hzr := by
    rw [ScaledMulHyper.mem_hmul_iff] at hzr
    rcases hzr with ⟨a, _, hzeq⟩
    rw [Set.mem_ofPred_eq, hzeq]
    exact dvd_mul_of_dvd_right hx (r.val * a)
  hmul_mem_right' {r x} hx z hzr := by
    rw [ScaledMulHyper.mem_hmul_iff] at hzr
    rcases hzr with ⟨a, _, hzeq⟩
    rw [Set.mem_ofPred_eq, hzeq, mul_assoc]
    exact dvd_mul_of_dvd_left hx (a * r.val)

private lemma span_390_le_scaledMulIdeal390 :
    Hyperideal.span {(⟨390⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ))} ≤ scaledMulIdeal390 :=
  Hyperideal.span_le.mpr (Set.singleton_subset_iff.mpr (dvd_refl 390))

private lemma pow_mul_seven_mem_hpow_scaled
    (x : ScaledMulHyper ℤ ({7, 11} : Set ℤ)) (s : ℕ+) :
    (⟨x.val ^ (s : ℕ) * 7 ^ s.natPred⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ)) ∈ hpow x s := by
  induction s using PNat.recOn with
  | one =>
    rw [hpow_one, Set.mem_singleton_iff]
    ext
    simp [PNat.natPred]
  | succ s ih =>
    rw [hpow_add_one, mem_hmulRight_iff]
    refine ⟨_, ih, ?_⟩
    rw [ScaledMulHyper.mem_hmul_iff]
    refine ⟨7, by simp, ?_⟩
    have hpred : (s + 1).natPred = s.natPred + 1 := by
      rw [PNat.natPred, PNat.natPred, PNat.add_coe, PNat.one_coe]
      have hs := s.pos
      omega
    change x.val ^ ((s + 1 : ℕ+) : ℕ) * 7 ^ (s + 1).natPred =
      (x.val ^ (s : ℕ) * 7 ^ s.natPred) * 7 * x.val
    rw [hpred, PNat.add_coe, PNat.one_coe, pow_succ, pow_succ]
    ac_rfl

private lemma dvd_of_mem_hpow_scaled {A : Set ℤ} {x z : ScaledMulHyper ℤ A} {n : ℕ+}
    (hz : z ∈ hpow x n) : x.val ∣ z.val := by
  induction n using PNat.recOn generalizing z with
  | one =>
    rw [hpow_one, Set.mem_singleton_iff] at hz
    rw [hz]
  | succ n _ =>
    rw [hpow_add_one, mem_hmulRight_iff] at hz
    rcases hz with ⟨u, _, hzu⟩
    rw [ScaledMulHyper.mem_hmul_iff] at hzu
    rcases hzu with ⟨a, _, hzeq⟩
    rw [hzeq]
    exact dvd_mul_left x.val (u.val * a)

/-- Example (L261–L263): in the scaled multiplicative hyperring `(ℤ_A, +, ∘)` with
`A = {7, 11}`, the principal hyperideal `⟨390⟩` is weakly `(s, 4)`-closed for all `s : ℕ+`. -/
theorem example_390_isWeaklySNClosed (s : ℕ+) :
    IsWeaklySNClosed (Hyperideal.span {(⟨390⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ))}) s 4 := by
  rw [isWeaklySNClosed_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (⟨1⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ)) ∈
        Hyperideal.span {(⟨390⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ))} := by
      rw [htop]
      exact Hyperideal.mem_top _
    have hdvd : (390 : ℤ) ∣ 1 := span_390_le_scaledMulIdeal390 h1
    omega
  · intro x _ hxs z hz
    have hmem : (⟨x.val ^ (s : ℕ) * 7 ^ s.natPred⟩ :
        ScaledMulHyper ℤ ({7, 11} : Set ℤ)) ∈ scaledMulIdeal390 :=
      span_390_le_scaledMulIdeal390 (hxs (pow_mul_seven_mem_hpow_scaled x s))
    have hdvdZ : (390 : ℤ) ∣ x.val ^ (s : ℕ) * 7 ^ s.natPred := hmem
    have hdvdN : 390 ∣ x.val.natAbs ^ (s : ℕ) * 7 ^ s.natPred := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hcop : Nat.Coprime 390 (7 ^ s.natPred) :=
      Nat.Coprime.pow_right s.natPred (by decide)
    have hpowdvd : 390 ∣ x.val.natAbs ^ (s : ℕ) :=
      hcop.dvd_of_dvd_mul_right hdvdN
    have hdvd_prime : ∀ p : ℕ, Nat.Prime p → p ∣ 390 → p ∣ x.val.natAbs := fun p hp hp390 ↦
      hp.dvd_of_dvd_pow (hp390.trans hpowdvd)
    have h2 : 2 ∣ x.val.natAbs := hdvd_prime 2 (by decide) (by decide)
    have h3 : 3 ∣ x.val.natAbs := hdvd_prime 3 (by decide) (by decide)
    have h5 : 5 ∣ x.val.natAbs := hdvd_prime 5 (by decide) (by decide)
    have h13 : 13 ∣ x.val.natAbs := hdvd_prime 13 (by decide) (by decide)
    have h6 : 2 * 3 ∣ x.val.natAbs := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    have h30 : 2 * 3 * 5 ∣ x.val.natAbs :=
      (by decide : Nat.Coprime (2 * 3) 5).mul_dvd_of_dvd_of_dvd h6 h5
    have h390N : 390 ∣ x.val.natAbs :=
      (by decide : Nat.Coprime (2 * 3 * 5) 13).mul_dvd_of_dvd_of_dvd h30 h13
    have h390Z : (390 : ℤ) ∣ x.val :=
      Int.natAbs_dvd_natAbs.mp (show (390 : ℤ).natAbs ∣ x.val.natAbs from h390N)
    have hxz : x.val ∣ z.val := dvd_of_mem_hpow_scaled hz
    obtain ⟨k, hk⟩ := h390Z.trans hxz
    have hz_eq : z = (⟨390 * k⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ)) := by
      ext
      exact hk
    rw [hz_eq]
    refine Int.induction_on k ?_ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have h0 : (⟨390 * 0⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ)) = 0 := by
        ext
        simp [ScaledMulHyper.val_zero]
      rw [h0]
      exact (Hyperideal.span {(⟨390⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ))}).zero_mem
    · have hadd : (⟨390 * ((i : ℤ) + 1)⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ)) =
          ⟨390 * (i : ℤ)⟩ + ⟨390⟩ := by
        ext
        simp [ScaledMulHyper.val_add, mul_add]
      rw [hadd]
      exact (Hyperideal.span {(⟨390⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ))}).add_mem hi
        (Hyperideal.subset_span (Set.mem_singleton _))
    · have hsub : (⟨390 * (-(i : ℤ) - 1)⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ)) =
          ⟨390 * -(i : ℤ)⟩ - ⟨390⟩ := by
        ext
        simp [ScaledMulHyper.val_sub, mul_sub]
      rw [hsub]
      exact (Hyperideal.span {(⟨390⟩ : ScaledMulHyper ℤ ({7, 11} : Set ℤ))}).sub_mem hi
        (Hyperideal.subset_span (Set.mem_singleton _))

/-- Remark (L264): a nonempty intersection of weakly `(s, n)`-closed hyperideals is weakly
`(s, n)`-closed. -/
theorem iInf_isWeaklySNClosed {G : Type*} [AddCommGroup G] [HyperMul G]
    {ι : Sort*} [Nonempty ι] {Q : ι → Hyperideal G} {s n : ℕ+}
    (hQ : ∀ i, IsWeaklySNClosed (Q i) s n) :
    IsWeaklySNClosed (⨅ i, Q i) s n := by
  rw [isWeaklySNClosed_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [Hyperideal.isProper_iff_exists_not_mem]
    obtain ⟨x, hx⟩ := Hyperideal.isProper_iff_exists_not_mem.mp (isWeaklySNClosed_iff.mp (hQ i₀)).1
    exact ⟨x, fun hmem ↦ hx (Hyperideal.mem_iInf.mp hmem i₀)⟩
  · intro x hx0 hxs z hz
    rw [SetLike.mem_coe, Hyperideal.mem_iInf]
    intro i
    exact (isWeaklySNClosed_iff.mp (hQ i)).2 x hx0
      (fun w hw ↦ Hyperideal.mem_iInf.mp (hxs hw) i) hz

/-- Remark (L264): every weakly `(s, n)`-closed hyperideal is weakly `(s, n')`-closed for all
`n ≤ n'`. -/
theorem IsWeaklySNClosed.mono_right {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {Q : Hyperideal G} {s n n' : ℕ+} (hQ : IsWeaklySNClosed Q s n) (hnn' : n ≤ n') :
    IsWeaklySNClosed Q s n' := by
  rw [isWeaklySNClosed_iff] at hQ ⊢
  exact ⟨hQ.1, fun x hx0 hxs ↦ hpow_subset_hyperideal_of_le hnn' (hQ.2 x hx0 hxs)⟩

/-- Remark (L264, fixing the `(s, t)` typo in the source): a weakly `(s, n)`-closed
`C`-hyperideal `Q` fails to be `(s, n)`-closed if and only if `Q` has an `(s, n)`-tough-zero
element. -/
theorem not_isSNClosed_iff_exists_isSNToughZero {G : Type*} [AddCommGroup G]
    [MultiplicativeHyperring G]
    {Q : Hyperideal G} {s n : ℕ+} (hQw : IsWeaklySNClosed Q s n) (hQC : Q.IsCHyperideal) :
    ¬ IsSNClosed Q s n ↔ ∃ x : G, IsSNToughZero Q s n x := by
  rw [isWeaklySNClosed_iff] at hQw
  constructor
  · intro hnot
    by_contra hnone
    push Not at hnone
    refine hnot (isSNClosed_iff.mpr ⟨hQw.1, fun x hxs ↦ ?_⟩)
    by_cases hx0 : (0 : G) ∈ hpow x s
    · by_contra hnotsub
      exact hnone x (isSNToughZero_iff.mpr ⟨hx0, hnotsub⟩)
    · exact hQw.2 x hx0 hxs
  · rintro ⟨x, hx⟩ hclosed
    rw [isSNToughZero_iff] at hx
    rw [isSNClosed_iff] at hclosed
    have hinter : (hmulList₁ x (List.replicate s.natPred x) ∩ (Q : Set G)).Nonempty :=
      ⟨0, by rw [← hpow_eq_hmulList₁]; exact hx.1, Q.zero_mem⟩
    have hxs : hpow x s ⊆ (Q : Set G) := by
      rw [hpow_eq_hmulList₁]
      exact hQC x (List.replicate s.natPred x) hinter
    exact hx.2 (hclosed.2 x hxs)

end BasicProperties

/-! ### Theorem 18 (, L265–L267) -/

section Theorem18

/-- Theorem 18 (, L265–L267): if `Q` is a weakly `(s, n)`-closed strong
`C`-hyperideal and `x` is an `(s, n)`-tough-zero element of `Q`, then `0 ∈ (x + a)^s` for every
`a ∈ Q`. -/
theorem thm18_isSNToughZero_add {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    {Q : Hyperideal G} {s n : ℕ+} {x a : G}
    (hQw : IsWeaklySNClosed Q s n) (hQs : IsStrongCHyperideal Q)
    (hx : IsSNToughZero Q s n x) (ha : a ∈ Q) :
    (0 : G) ∈ hpow (x + a) s := by
  rw [isWeaklySNClosed_iff] at hQw
  rw [isStrongCHyperideal_def] at hQs
  rw [isSNToughZero_iff] at hx
  obtain ⟨t, ts, ⟨e, heE⟩, hEQ, hxas⟩ := hpow_add_subset_add_gammaTermSet ha x s
  have hsum_sub : hpow (x + a) s ⊆ (Q : Set G) := by
    have he_sum : e ∈ gammaTermSet (x, List.replicate s.natPred x) (t :: ts) := by
      rw [← hpow_add_gammaTermSet_eq]
      exact ⟨0, hx.1, e, heE, zero_add e⟩
    have hgamma_sub : gammaTermSet (x, List.replicate s.natPred x) (t :: ts) ⊆ (Q : Set G) :=
      hQs (x, List.replicate s.natPred x) (t :: ts) ⟨e, he_sum, hEQ heE⟩
    rw [← hpow_add_gammaTermSet_eq] at hgamma_sub
    exact hxas.trans hgamma_sub
  have hnot_sub : ¬ (hpow (x + a) n ⊆ (Q : Set G)) := by
    intro hsub
    obtain ⟨t', ts', _, hE'Q, hxan⟩ := hpow_add_subset_add_gammaTermSet (Q.neg_mem ha) (x + a) n
    rw [add_neg_cancel_right] at hxan
    refine hx.2 (hxan.trans ?_)
    rintro z ⟨u, hu, v, hv, rfl⟩
    exact Q.add_mem (hsub hu) (hE'Q hv)
  by_contra hx0
  exact hnot_sub (hQw.2 (x + a) hx0 hsum_sub)

end Theorem18

/-! ### Single-Valued Helpers and Theorems 20–23 (L278–L307) -/

section SingleValuedAndRegular

private lemma hmulList₁_subsingleton {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (r : G) (l : List G) :
    (hmulList₁ r l).Subsingleton := by
  induction l generalizing r with
  | nil =>
    rw [hmulList₁_nil]
    exact Set.subsingleton_singleton
  | cons x xs ih =>
    rw [hmulList₁_cons]
    intro u hu v hv
    rcases mem_hmulLeft_iff.mp hu with ⟨a, ha, hua⟩
    rcases mem_hmulLeft_iff.mp hv with ⟨b, hb, hvb⟩
    rcases ih x ha hb with rfl
    exact hmul_subsingleton_of_isStrongDistributive r a hua hvb

private lemma isCHyperideal_bot_of_isStrongDistributive {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] :
    (⊥ : Hyperideal G).IsCHyperideal := by
  rintro r l ⟨z, hz, hzbot⟩ w hw
  have heq : w = z := hmulList₁_subsingleton r l hw hz
  rwa [heq]

private lemma mem_nilpotents_iff_mem_primeRadical_bot {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] {x : G} :
    x ∈ nilpotents G ↔ x ∈ (⊥ : Hyperideal G).primeRadical := by
  rw [@Hyperideal.mem_primeRadical_iff_of_isCHyperideal G _ _ (⊥)
    isCHyperideal_bot_of_isStrongDistributive x, mem_nilpotents_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t.natPred, ?_⟩
    rw [← hpow_def]
    intro z hz
    have hzeq : z = 0 := hpow_subsingleton_of_isStrongDistributive x t hz ht
    rw [hzeq]
    exact (⊥ : Hyperideal G).zero_mem
  · rintro ⟨k, hk⟩
    let t : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    refine ⟨t, ?_⟩
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmulPowSucc_nonempty x k
    have hzbot : z ∈ (⊥ : Hyperideal G) := hk hz
    rw [Hyperideal.mem_bot] at hzbot
    rwa [hpow_def, ← hzbot]

private noncomputable def smulElem {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    (a b : G) : G :=
  (MultiplicativeHyperring.hmul_nonempty a b).choose

private lemma hmul_eq_singleton {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a b : G) :
    HyperMul.hmul a b = {smulElem a b} :=
  (hmul_subsingleton_of_isStrongDistributive a b).eq_singleton_of_mem
    (MultiplicativeHyperring.hmul_nonempty a b).choose_spec

private lemma mem_hmul_iff_eq {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] {a b z : G} :
    z ∈ HyperMul.hmul a b ↔ z = smulElem a b := by
  rw [hmul_eq_singleton, Set.mem_singleton_iff]

private lemma smulElem_comm {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a b : G) :
    smulElem a b = smulElem b a := by
  have h : smulElem a b ∈ HyperMul.hmul b a := by
    rw [CommMultiplicativeHyperring.hmul_comm, hmul_eq_singleton]
    exact Set.mem_singleton _
  exact mem_hmul_iff_eq.mp h

private lemma smulElem_assoc {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a b c : G) :
    smulElem (smulElem a b) c = smulElem a (smulElem b c) := by
  have h : hmulSet (hmulSet {a} {b}) {c} = hmulSet {a} (hmulSet {b} {c}) :=
    MultiplicativeHyperring.hmulSet_assoc {a} {b} {c}
  rw [hmulSet_singleton_singleton, hmul_eq_singleton, hmulSet_singleton_singleton,
    hmul_eq_singleton, hmulSet_singleton_singleton, hmul_eq_singleton,
    hmulSet_singleton_singleton, hmul_eq_singleton, Set.singleton_eq_singleton_iff] at h
  exact h

private lemma smulElem_zero {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a : G) : smulElem a 0 = 0 := by
  have h : smulElem a 0 ∈ HyperMul.hmul a 0 := mem_hmul_iff_eq.mpr rfl
  rwa [HyperringZeroAbsorb.hmul_zero, Set.mem_singleton_iff] at h

private lemma smulElem_add {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a b c : G) :
    smulElem a (b + c) = smulElem a b + smulElem a c := by
  have h : smulElem a (b + c) ∈ HyperMul.hmul a (b + c) := mem_hmul_iff_eq.mpr rfl
  rw [IsStrongDistributive.hmul_add, hmul_eq_singleton, hmul_eq_singleton] at h
  rcases Set.mem_add.mp h with ⟨x, hx, y, hy, hxy⟩
  rw [Set.mem_singleton_iff] at hx hy
  rw [← hxy, hx, hy]

private lemma smulElem_neg {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a b : G) :
    smulElem a (-b) = -smulElem a b := by
  have h : smulElem a (-b) ∈ HyperMul.hmul a (-b) := mem_hmul_iff_eq.mpr rfl
  rw [MultiplicativeHyperring.hmul_neg, hmul_eq_singleton] at h
  rcases h with ⟨y, hy, hy'⟩
  rw [Set.mem_singleton_iff] at hy
  rw [← hy', hy]

private lemma smulElem_sub {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a b c : G) :
    smulElem a (b - c) = smulElem a b - smulElem a c := by
  rw [sub_eq_add_neg, smulElem_add, smulElem_neg, ← sub_eq_add_neg]

private lemma sub_smulElem {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a b c : G) :
    smulElem (a - b) c = smulElem a c - smulElem b c := by
  rw [smulElem_comm, smulElem_sub, smulElem_comm c a, smulElem_comm c b]

private lemma one_smulElem {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [One G] [IsScalarHyperringIdentity G] [IsStrongDistributive G] (a : G) :
    smulElem 1 a = a := by
  have h : smulElem 1 a ∈ HyperMul.hmul (1 : G) a := mem_hmul_iff_eq.mpr rfl
  rwa [IsScalarHyperringIdentity.one_hmul, Set.mem_singleton_iff] at h

private lemma smulElem_one {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [One G] [IsScalarHyperringIdentity G] [IsStrongDistributive G] (a : G) :
    smulElem a 1 = a := by
  rw [smulElem_comm, one_smulElem]

private noncomputable def spow {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] (a : G)
    (s : ℕ+) : G :=
  (hpow_nonempty a s).choose

private lemma hpow_eq_singleton {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a : G) (s : ℕ+) :
    hpow a s = {spow a s} :=
  (hpow_subsingleton_of_isStrongDistributive a s).eq_singleton_of_mem
    (hpow_nonempty a s).choose_spec

private lemma spow_one {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a : G) : spow a 1 = a := by
  have h : spow a 1 ∈ hpow a 1 := by rw [hpow_eq_singleton]; exact Set.mem_singleton _
  rwa [hpow_one, Set.mem_singleton_iff] at h

private lemma spow_add_one {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a : G) (s : ℕ+) :
    spow a (s + 1) = smulElem (spow a s) a := by
  have h : spow a (s + 1) ∈ hpow a (s + 1) := by rw [hpow_eq_singleton]; exact Set.mem_singleton _
  rw [hpow_add_one, hpow_eq_singleton, hmulRight_singleton, mem_hmul_iff_eq] at h
  exact h

private lemma spow_add {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (a : G) (s t : ℕ+) :
    spow a (s + t) = smulElem (spow a s) (spow a t) := by
  have h : spow a (s + t) ∈ hpow a (s + t) := by rw [hpow_eq_singleton]; exact Set.mem_singleton _
  rw [← hmulSet_hpow, hpow_eq_singleton, hpow_eq_singleton, hmulSet_singleton_singleton,
    mem_hmul_iff_eq] at h
  exact h

private noncomputable def spowNat {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [One G] [IsScalarHyperringIdentity G] [IsStrongDistributive G] (a : G) : ℕ → G
  | 0 => 1
  | k + 1 => smulElem (spowNat a k) a

private lemma spow_eq_spowNat {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [One G] [IsScalarHyperringIdentity G] [IsStrongDistributive G] (a : G) (s : ℕ+) :
    spow a s = spowNat a s := by
  induction s using PNat.recOn with
  | one =>
    rw [spow_one, PNat.one_coe]
    change a = smulElem 1 a
    rw [one_smulElem]
  | succ s ih =>
    rw [spow_add_one, PNat.add_coe, PNat.one_coe, spowNat, ih]

private lemma geom_sum_smulElem {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [One G] [IsScalarHyperringIdentity G] [IsStrongDistributive G] (d : G) (m : ℕ) :
    smulElem (1 - d) (∑ i ∈ Finset.range m, spowNat d i) = 1 - spowNat d m := by
  induction m with
  | zero => simp [spowNat, smulElem_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, smulElem_add, ih, spowNat, sub_smulElem, one_smulElem,
      smulElem_comm d (spowNat d m)]
    exact sub_add_sub_cancel 1 (spowNat d m) (smulElem (spowNat d m) d)

private noncomputable def principalHyperideal {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] [HyperringZeroAbsorb G] (b : G) : Hyperideal G where
  carrier := {y : G | ∃ c : G, y = smulElem b c}
  zero_mem' := ⟨0, (smulElem_zero b).symm⟩
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, (smulElem_add b c₁ c₂).symm⟩
  neg_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨-c, (smulElem_neg b c).symm⟩
  hmul_mem_left' := by
    rintro r _ ⟨c, rfl⟩ z hzr
    rw [mem_hmul_iff_eq] at hzr
    exact ⟨smulElem r c, by rw [hzr, ← smulElem_assoc, smulElem_comm r b, smulElem_assoc]⟩
  hmul_mem_right' := by
    rintro r _ ⟨c, rfl⟩ z hzr
    rw [mem_hmul_iff_eq] at hzr
    exact ⟨smulElem c r, by rw [hzr, smulElem_assoc]⟩

private lemma one_ne_zero_of_hasISet {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    [One G]
    [IsScalarHyperringIdentity G] (hI : HasISet G) : (1 : G) ≠ 0 := by
  obtain ⟨z, w, hzw⟩ := hI.nontrivial
  have hne : ∃ a : G, a ≠ 0 := by
    by_cases hz : z = 0
    · exact ⟨w, fun hw ↦ hzw (hz.trans hw.symm)⟩
    · exact ⟨z, hz⟩
  rcases hne with ⟨a, ha⟩
  intro h10
  have h1 : (HyperMul.hmul (1 : G) a) = {a} := IsScalarHyperringIdentity.one_hmul a
  rw [h10, HyperringZeroAbsorb.zero_hmul, Set.singleton_eq_singleton_iff] at h1
  exact ha h1.symm

private lemma hpow_subset_hyperideal_of_mem {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {I : Hyperideal G} {x : G} (hx : x ∈ I) (m : ℕ+) :
    hpow x m ⊆ (I : Set G) := by
  induction m using PNat.recOn with
  | one => simpa [Set.singleton_subset_iff] using hx
  | succ m ih =>
    rw [hpow_add_one]
    rintro z hz
    rcases mem_hmulRight_iff.mp hz with ⟨u, hu, hzu⟩
    exact I.hmul_subset_right (ih hu) x hzu

/-- Theorem 20 (, L278–L280): under scalar identity and strong distributivity, if `G`
has an `i`-set and `n < s`, then every hyperideal contained in `nilpotents G` is weakly
`(s, n)`-closed if and only if `0 ∈ x^s` for all `x ∈ nilpotents G`. -/
theorem thm20_nilpotent_weaklySNClosed_iff {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G]
    [One G] [IsScalarHyperringIdentity G] [IsStrongDistributive G]
    (hI : HasISet G) {s n : ℕ+} (hns : n < s) :
    (∀ Q : Hyperideal G, (Q : Set G) ⊆ nilpotents G → IsWeaklySNClosed Q s n) ↔
      (∀ x ∈ nilpotents G, (0 : G) ∈ hpow x s) := by
  constructor
  · intro hAll x hx
    by_contra hx0
    let Q : Hyperideal G := Hyperideal.span (hpow x s)
    have hx_pr : x ∈ (⊥ : Hyperideal G).primeRadical :=
      mem_nilpotents_iff_mem_primeRadical_bot.mp hx
    have hxs_pr : hpow x s ⊆ ((⊥ : Hyperideal G).primeRadical : Set G) :=
      hpow_subset_hyperideal_of_mem hx_pr s
    have hQnil : (Q : Set G) ⊆ nilpotents G := by
      have hQle : Q ≤ (⊥ : Hyperideal G).primeRadical := Hyperideal.span_le.mpr hxs_pr
      intro y hy
      exact mem_nilpotents_iff_mem_primeRadical_bot.mpr (hQle hy)
    have hQw : IsWeaklySNClosed Q s n := hAll Q hQnil
    have hxn : hpow x n ⊆ (Q : Set G) :=
      (isWeaklySNClosed_iff.mp hQw).2 x hx0 Hyperideal.subset_span
    have hQle_pr : Q ≤ principalHyperideal (spow x s) := by
      rw [Hyperideal.span_le, hpow_eq_singleton, Set.singleton_subset_iff]
      exact ⟨1, (smulElem_one _).symm⟩
    have hbn : spow x n ∈ principalHyperideal (spow x s) :=
      hQle_pr (hxn (by rw [hpow_eq_singleton]; exact Set.mem_singleton _))
    rcases hbn with ⟨c, hc⟩
    obtain ⟨k, hnk, _⟩ := hpow_eq_hmulSet_of_lt x hns
    have hbs : spow x s = smulElem (spow x n) (spow x k) := by
      rw [← hnk, spow_add]
    let d : G := smulElem (spow x k) c
    have hbd : smulElem (spow x n) (1 - d) = 0 := by
      rw [smulElem_sub, smulElem_one, ← smulElem_assoc, ← hbs, ← hc, sub_self]
    have hbk_pr : spow x k ∈ (⊥ : Hyperideal G).primeRadical :=
      hpow_subset_hyperideal_of_mem hx_pr k
        (by rw [hpow_eq_singleton]; exact Set.mem_singleton _)
    have hd_pr : d ∈ (⊥ : Hyperideal G).primeRadical :=
      (⊥ : Hyperideal G).primeRadical.hmul_subset_right hbk_pr c (mem_hmul_iff_eq.mpr rfl)
    obtain ⟨t, ht⟩ := mem_nilpotents_iff.mp (mem_nilpotents_iff_mem_primeRadical_bot.mpr hd_pr)
    have hdt0 : spowNat d (t : ℕ) = 0 := by
      rw [← spow_eq_spowNat]
      rw [hpow_eq_singleton, Set.mem_singleton_iff] at ht
      exact ht.symm
    let u : G := ∑ i ∈ Finset.range (t : ℕ), spowNat d i
    have hinv : smulElem (1 - d) u = 1 := by
      rw [geom_sum_smulElem, hdt0, sub_zero]
    have hbn0 : spow x n = 0 := by
      calc
        spow x n = smulElem (spow x n) 1 := (smulElem_one _).symm
        _ = smulElem (spow x n) (smulElem (1 - d) u) := by rw [hinv]
        _ = smulElem (smulElem (spow x n) (1 - d)) u := (smulElem_assoc _ _ _).symm
        _ = smulElem 0 u := by rw [hbd]
        _ = 0 := by rw [smulElem_comm, smulElem_zero]
    have h0n : (0 : G) ∈ hpow x n := by
      rw [hpow_eq_singleton, Set.mem_singleton_iff, hbn0]
    have h0s : (0 : G) ∈ hpow x s := by
      rw [← hnk, ← hmulSet_hpow]
      obtain ⟨w, hw⟩ := hpow_nonempty x k
      refine mem_hmulSet_iff.mpr ⟨0, h0n, w, hw, ?_⟩
      rw [HyperringZeroAbsorb.zero_hmul, Set.mem_singleton_iff]
    exact hx0 h0s
  · intro hNil Q hQ
    rw [isWeaklySNClosed_iff]
    refine ⟨?_, ?_⟩
    · rw [Hyperideal.isProper_iff_one_not_mem]
      intro h1Q
      obtain ⟨t, ht⟩ := mem_nilpotents_iff.mp (hQ h1Q)
      rw [hpow_one_scalar, Set.mem_singleton_iff] at ht
      exact one_ne_zero_of_hasISet hI ht.symm
    · intro a ha0 has
      obtain ⟨y, hy⟩ := hpow_nonempty a s
      obtain ⟨t, ht⟩ := mem_nilpotents_iff.mp (hQ (has hy))
      have ha_nil : a ∈ nilpotents G := mem_nilpotents_iff.mpr ⟨s * t, hpow_subset_hpow_mul hy t ht⟩
      exact absurd (hNil a ha_nil) ha0

/-- Theorem 21 (, L293–L295): if `G` is strongly distributive with scalar identity
and `a ∉ Z_w(G) ∪ U(G)`, then `a` is `(s, n)`-regular if and only if `s ≤ n`. -/
theorem thm21_isSNRegular_iff {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [One G] [IsScalarHyperringIdentity G] [IsStrongDistributive G]
    {a : G} (haZ : a ∉ weakZeroDivisors (G := G)) (haU : ¬ IsHyperInvertible a) (s n : ℕ+) :
    IsSNRegular a s n ↔ s ≤ n := by
  constructor
  · intro hreg
    rcases isSNRegular_iff.mp hreg with ⟨b, hb⟩
    by_contra hlt
    have hns : n < s := lt_of_not_ge hlt
    obtain ⟨k, hnk, _⟩ := hpow_eq_hmulSet_of_lt a hns
    have hbn : spow a n ∈ hmulRight (hpow a s) b :=
      hb (by rw [hpow_eq_singleton]; exact Set.mem_singleton _)
    rw [hpow_eq_singleton, hmulRight_singleton, mem_hmul_iff_eq, ← hnk, spow_add] at hbn
    have hmul_eq : smulElem (spow a n) (smulElem (spow a k) b - 1) = 0 := by
      rw [smulElem_sub, smulElem_one, ← smulElem_assoc, ← hbn, sub_self]
    have hcancel : ∀ (m : ℕ+) (z : G), smulElem (spow a m) z = 0 → z = 0 := by
      intro m z hm
      induction m using PNat.recOn generalizing z with
      | one =>
        rw [spow_one] at hm
        by_contra hz0
        exact haZ (mem_weakZeroDivisors_iff.mpr
          (isWeakZeroDivisor_iff.mpr ⟨z, hz0, mem_hmul_iff_eq.mpr hm.symm⟩))
      | succ m ih =>
        rw [spow_add_one, smulElem_assoc] at hm
        have h1 : smulElem a z = 0 := ih (smulElem a z) hm
        by_contra hz0
        exact haZ (mem_weakZeroDivisors_iff.mpr
          (isWeakZeroDivisor_iff.mpr ⟨z, hz0, mem_hmul_iff_eq.mpr h1.symm⟩))
    have hunit : smulElem (spow a k) b = 1 :=
      sub_eq_zero.mp (hcancel n (smulElem (spow a k) b - 1) hmul_eq)
    rcases eq_or_lt_of_le (one_le : 1 ≤ k) with rfl | hk1
    · rw [spow_one] at hunit
      exact haU (isHyperInvertible_iff.mpr ⟨b, mem_hmul_iff_eq.mpr hunit.symm,
        mem_hmul_iff_eq.mpr (by rw [smulElem_comm]; exact hunit.symm)⟩)
    · obtain ⟨k', hk', _⟩ := hpow_eq_hmulSet_of_lt a hk1
      rw [← hk', spow_add, spow_one, smulElem_assoc] at hunit
      refine haU (isHyperInvertible_iff.mpr
        ⟨smulElem (spow a k') b, mem_hmul_iff_eq.mpr hunit.symm, ?_⟩)
      exact mem_hmul_iff_eq.mpr (by rw [smulElem_comm]; exact hunit.symm)
  · intro hsn
    rw [isSNRegular_iff]
    rcases hsn.eq_or_lt with rfl | hlt
    · refine ⟨1, ?_⟩
      rw [hpow_eq_singleton, hmulRight_singleton, hmul_eq_singleton, smulElem_one]
    · obtain ⟨k, hsk, _⟩ := hpow_eq_hmulSet_of_lt a hlt
      refine ⟨spow a k, ?_⟩
      rw [hpow_eq_singleton, hpow_eq_singleton, hmulRight_singleton, hmul_eq_singleton,
        ← hsk, spow_add]

/-- Theorem 22 (, L299–L301): for `n < s`, if `a` is `(s, n)`-regular, then `a` is
`(s + 1, n)`-Regular (handling both `s = n + 1` and `s ≥ n + 2`). -/
theorem thm22_isSNBigRegular_succ {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    {a : G} {s n : ℕ+} (hns : n < s) (h : IsSNRegular a s n) :
    IsSNBigRegular a (s + 1) n := by
  rcases isSNRegular_iff.mp h with ⟨b, hb⟩
  rw [← hmulSet_singleton_right] at hb
  obtain ⟨k, hnk, _⟩ := hpow_eq_hmulSet_of_lt a hns
  rw [isSNBigRegular_iff]
  rcases eq_or_lt_of_le (one_le : 1 ≤ k) with rfl | hk1
  · have hs : s = n + 1 := hnk.symm
    refine ⟨hpow b 2, ?_⟩
    calc
      hpow a n ⊆ hmulSet (hpow a s) {b} := hb
      _ = hmulSet (hmulSet (hpow a n) (hpow a 1)) {b} := by rw [hs, hmulSet_hpow]
      _ ⊆ hmulSet (hmulSet (hmulSet (hpow a s) {b}) (hpow a 1)) {b} :=
        hmulSet_mono (hmulSet_mono hb Set.Subset.rfl) Set.Subset.rfl
      _ = hmulSet (hmulSet (hpow a s) (hmulSet {b} (hpow a 1))) {b} := by
        rw [MultiplicativeHyperring.hmulSet_assoc (hpow a s)]
      _ = hmulSet (hmulSet (hpow a s) (hmulSet (hpow a 1) {b})) {b} := by
        rw [MultiplicativeHyperring.hmulSet_comm {b} (hpow a 1)]
      _ = hmulSet (hmulSet (hpow a s) (hpow a 1)) (hmulSet {b} {b}) := by
        simp only [MultiplicativeHyperring.hmulSet_assoc]
      _ = hmulSet (hpow a (s + 1)) (hpow b 2) := by
        rw [hmulSet_hpow, hmulSet_singleton_singleton, hpow_two]
  · obtain ⟨k', hk', _⟩ := hpow_eq_hmulSet_of_lt a hk1
    refine ⟨hmulSet (hpow a k') (hpow b 2), ?_⟩
    calc
      hpow a n ⊆ hmulSet (hpow a s) {b} := hb
      _ = hmulSet (hmulSet (hpow a n) (hpow a k)) {b} := by rw [← hnk, hmulSet_hpow]
      _ ⊆ hmulSet (hmulSet (hmulSet (hpow a s) {b}) (hpow a k)) {b} :=
        hmulSet_mono (hmulSet_mono hb Set.Subset.rfl) Set.Subset.rfl
      _ = hmulSet (hmulSet (hpow a s) (hmulSet {b} (hpow a k))) {b} := by
        rw [MultiplicativeHyperring.hmulSet_assoc (hpow a s)]
      _ = hmulSet (hmulSet (hpow a s) (hmulSet (hpow a k) {b})) {b} := by
        rw [MultiplicativeHyperring.hmulSet_comm {b} (hpow a k)]
      _ = hmulSet (hmulSet (hpow a s) (hmulSet (hpow a 1) (hpow a k'))) (hmulSet {b} {b}) := by
        rw [← hk', ← hmulSet_hpow]
        simp only [MultiplicativeHyperring.hmulSet_assoc]
      _ = hmulSet (hmulSet (hpow a s) (hpow a 1)) (hmulSet (hpow a k') (hpow b 2)) := by
        simp only [MultiplicativeHyperring.hmulSet_assoc, hmulSet_singleton_singleton, hpow_two]
      _ = hmulSet (hpow a (s + 1)) (hmulSet (hpow a k') (hpow b 2)) := by
        rw [hmulSet_hpow]

/-- Theorem 23 (, L305–L307): every invertible element `a ∈ U(G)` is `(s, n)`-Regular
for all `s, n : ℕ+`. -/
theorem thm23_isSNBigRegular_of_isHyperInvertible {G : Type*} [AddCommGroup G]
    [MultiplicativeHyperring G]
    [One G] [IsHyperringIdentity G] {a : G} (ha : IsHyperInvertible a) (s n : ℕ+) :
    IsSNBigRegular a s n := by
  rw [isSNBigRegular_iff]
  rcases lt_trichotomy s n with hsn | rfl | hns
  · obtain ⟨k, hsk, _⟩ := hpow_eq_hmulSet_of_lt a hsn
    exact ⟨hpow a k, by rw [← hsk, hmulSet_hpow]⟩
  · refine ⟨{1}, fun x hx ↦ ?_⟩
    rw [hmulSet_singleton_right, mem_hmulRight_iff]
    exact ⟨x, hx, IsHyperringIdentity.mem_hmul_one x⟩
  · obtain ⟨b, hab, _⟩ := isHyperInvertible_iff.mp ha
    obtain ⟨k, hnk, _⟩ := hpow_eq_hmulSet_of_lt a hns
    have h1pow : ∀ m : ℕ+, (1 : G) ∈ hmulSet (hpow a m) (hpow b m) := by
      intro m
      induction m using PNat.recOn with
      | one =>
        rw [hpow_one, hpow_one, hmulSet_singleton_singleton]
        exact hab
      | succ m ih =>
        have hbm : hpow b (m + 1) = hmulSet (hpow b 1) (hpow b m) := by
          rw [hmulSet_hpow, add_comm m 1]
        rw [hpow_add_one, ← hmulSet_singleton_right, hbm, hpow_one,
          MultiplicativeHyperring.hmulSet_assoc,
          ← MultiplicativeHyperring.hmulSet_assoc {a} {b} (hpow b m),
          hmulSet_singleton_singleton]
        rcases mem_hmulSet_iff.mp ih with ⟨u, hu, v, hv, huv⟩
        refine mem_hmulSet_iff.mpr ⟨u, hu, v, ?_, huv⟩
        exact mem_hmulSet_iff.mpr ⟨1, hab, v, hv, IsHyperringIdentity.one_mem_hmul v⟩
    refine ⟨hpow b k, fun x hx ↦ ?_⟩
    have hx1 : x ∈ HyperMul.hmul x 1 := IsHyperringIdentity.mem_hmul_one x
    have hxset : x ∈ hmulSet (hpow a n) (hmulSet (hpow a k) (hpow b k)) :=
      mem_hmulSet_iff.mpr ⟨x, hx, 1, h1pow k, hx1⟩
    rwa [← MultiplicativeHyperring.hmulSet_assoc, hmulSet_hpow, hnk] at hxset

end SingleValuedAndRegular

/-! ### Theorem 24, Homomorphism Preservation, and Quotient Corollary (L312–L345) -/

section GlobalCharacterisationAndHom

private lemma hmul_finsetSum_eq_of_nonempty {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    [IsStrongDistributive G] (x : G) {S : Finset G} (hS : S.Nonempty) :
    HyperMul.hmul x (∑ e ∈ S, e) = ∑ e ∈ S, HyperMul.hmul x e := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton e => simp
  | cons e s he hs ih =>
    rw [Finset.sum_cons, IsStrongDistributive.hmul_add, ih, Finset.sum_cons]
    rfl

private lemma zero_mem_hpow_of_subset_zeroMulIdeal {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] {a : G} {s : ℕ+} (hs : 1 < s)
    (hsub : hpow a s ⊆ (zeroMulIdeal G : Set G)) : (0 : G) ∈ hpow a s := by
  obtain ⟨k, hsk, _⟩ := hpow_eq_hmulSet_of_lt a hs
  have hs' : s = k + 1 := by
    rw [← hsk, add_comm]
  rw [hs', hpow_add_one]
  obtain ⟨u, hu⟩ := hpow_nonempty a k
  obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty u a
  have hw_zero : w ∈ zeroMulIdeal G := hsub (by
    rw [hs', hpow_add_one]
    exact mem_hmulRight_iff.mpr ⟨u, hu, hw⟩)
  have hnegw : -w ∈ HyperMul.hmul u 0 := by
    rw [hmul_zero_eq_zero_hmul_zero u, ← mem_zeroMulIdeal_iff]
    exact (zeroMulIdeal G).neg_mem hw_zero
  have h0 : (0 : G) ∈ HyperMul.hmul u a := by
    have hsum : w + (-w) ∈ Set.image2 (· + ·) (HyperMul.hmul u a) (HyperMul.hmul u 0) :=
      Set.add_mem_add hw hnegw
    rw [← IsStrongDistributive.hmul_add u a 0, add_zero] at hsum
    simpa using hsum
  exact mem_hmulRight_iff.mpr ⟨u, hu, h0⟩

private lemma isStrongDistributive_quotHyperring {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] (I : Hyperideal G) :
    IsStrongDistributive (QuotHyperring I) where
  hmul_add a' b' c' := by
    induction a' using QuotHyperring.induction_on with | h a =>
    induction b' using QuotHyperring.induction_on with | h b =>
    induction c' using QuotHyperring.induction_on with | h c =>
    rw [← QuotHyperring.of_add, QuotHyperring.hmul_of, IsStrongDistributive.hmul_add,
      QuotHyperring.hmul_of, QuotHyperring.hmul_of]
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Set.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
      exact Set.mem_add.mpr ⟨QuotHyperring.of I u, ⟨u, hu, rfl⟩,
        QuotHyperring.of I v, ⟨v, hv, rfl⟩, (QuotHyperring.of_add u v).symm⟩
    · intro hz
      rcases Set.mem_add.mp hz with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, Set.add_mem_add hu hv, QuotHyperring.of_add u v⟩
  add_hmul a' b' c' := by
    induction a' using QuotHyperring.induction_on with | h a =>
    induction b' using QuotHyperring.induction_on with | h b =>
    induction c' using QuotHyperring.induction_on with | h c =>
    rw [← QuotHyperring.of_add, QuotHyperring.hmul_of, IsStrongDistributive.add_hmul,
      QuotHyperring.hmul_of, QuotHyperring.hmul_of]
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases Set.mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
      exact Set.mem_add.mpr ⟨QuotHyperring.of I u, ⟨u, hu, rfl⟩,
        QuotHyperring.of I v, ⟨v, hv, rfl⟩, (QuotHyperring.of_add u v).symm⟩
    · intro hz
      rcases Set.mem_add.mp hz with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, Set.add_mem_add hu hv, QuotHyperring.of_add u v⟩

private lemma hyperringZeroAbsorb_quotZeroMulIdeal {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] :
    HyperringZeroAbsorb (QuotHyperring (zeroMulIdeal G)) where
  zero_hmul q := by
    induction q using QuotHyperring.induction_on with | h x =>
    rw [← QuotHyperring.of_zero, QuotHyperring.hmul_of,
      CommMultiplicativeHyperring.hmul_comm 0 x, hmul_zero_eq_zero_hmul_zero x]
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact QuotHyperring.of_eq_zero_iff.mpr (mem_zeroMulIdeal_iff.mpr hw)
    · rintro rfl
      exact ⟨0, mem_zeroMulIdeal_iff.mp (zeroMulIdeal G).zero_mem, QuotHyperring.of_zero⟩
  hmul_zero q := by
    induction q using QuotHyperring.induction_on with | h x =>
    rw [← QuotHyperring.of_zero, QuotHyperring.hmul_of, hmul_zero_eq_zero_hmul_zero x]
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact QuotHyperring.of_eq_zero_iff.mpr (mem_zeroMulIdeal_iff.mpr hw)
    · rintro rfl
      exact ⟨0, mem_zeroMulIdeal_iff.mp (zeroMulIdeal G).zero_mem, QuotHyperring.of_zero⟩

private def hmulRangeHyperideal {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] (b₀ : G) : Hyperideal G where
  carrier := {x : G | ∃ c : G, x ∈ HyperMul.hmul b₀ c}
  zero_mem' := ⟨0, by
    rw [hmul_zero_eq_zero_hmul_zero b₀, ← mem_zeroMulIdeal_iff]
    exact (zeroMulIdeal G).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, by rw [IsStrongDistributive.hmul_add]; exact Set.add_mem_add hc₁ hc₂⟩
  neg_mem' := by
    rintro _ ⟨c, hc⟩
    exact ⟨-c, by rw [MultiplicativeHyperring.hmul_neg]; exact ⟨_, hc, rfl⟩⟩
  hmul_mem_left' := by
    rintro r _ ⟨c, hc⟩ z hzr
    have hz : z ∈ hmulSet (hmulSet {b₀} {c}) {r} := by
      rw [hmulSet_singleton_singleton, hmulSet_singleton_right, mem_hmulRight_iff]
      refine ⟨_, hc, ?_⟩
      rwa [CommMultiplicativeHyperring.hmul_comm]
    rw [MultiplicativeHyperring.hmulSet_assoc, hmulSet_singleton_singleton,
      hmulSet_singleton_left, mem_hmulLeft_iff] at hz
    rcases hz with ⟨c', _, hzc'⟩
    exact ⟨c', hzc'⟩
  hmul_mem_right' := by
    rintro r _ ⟨c, hc⟩ z hzr
    rw [CommMultiplicativeHyperring.hmul_comm] at hzr
    have hz : z ∈ hmulSet (hmulSet {b₀} {c}) {r} := by
      rw [hmulSet_singleton_singleton, hmulSet_singleton_right, mem_hmulRight_iff]
      refine ⟨_, hc, ?_⟩
      rwa [CommMultiplicativeHyperring.hmul_comm]
    rw [MultiplicativeHyperring.hmulSet_assoc, hmulSet_singleton_singleton,
      hmulSet_singleton_left, mem_hmulLeft_iff] at hz
    rcases hz with ⟨c', _, hzc'⟩
    exact ⟨c', hzc'⟩

/-- Theorem ( part (2), L330): the image of a weakly `(s, n)`-closed hyperideal
`Q₁` containing `ker ψ` under a surjective good homomorphism `ψ` is weakly `(s, n)`-closed. -/
theorem thmHomo_right {G₁ G₂ : Type*} [AddCommGroup G₁] [HyperMul G₁]
    [AddCommGroup G₂] [HyperMul G₂] (ψ : HyperringGoodHom G₁ G₂)
    (hsurj : Function.Surjective ψ) {Q₁ : Hyperideal G₁} {s n : ℕ+}
    (hQ₁ : IsWeaklySNClosed Q₁ s n) (hker : ∀ x : G₁, ψ x = 0 → x ∈ Q₁) :
    IsWeaklySNClosed (Q₁.mapOfSurjective ψ hsurj) s n := by
  rw [isWeaklySNClosed_iff] at hQ₁ ⊢
  refine ⟨Hyperideal.IsProper.mapOfSurjective hsurj hQ₁.1 hker, ?_⟩
  intro b hb0 hbs
  obtain ⟨a, rfl⟩ := hsurj b
  have ha0 : (0 : G₁) ∉ hpow a s := by
    intro h0
    apply hb0
    rw [← image_hpow]
    exact ⟨0, h0, ψ.map_zero⟩
  have has : hpow a s ⊆ (Q₁ : Set G₁) := by
    intro x hx
    have hψx : ψ x ∈ (Q₁.mapOfSurjective ψ hsurj : Set G₂) :=
      hbs (by rw [← image_hpow]; exact ⟨x, hx, rfl⟩)
    rw [SetLike.mem_coe, Hyperideal.mem_mapOfSurjective_iff] at hψx
    rcases hψx with ⟨y, hyQ, hyx⟩
    have hsub : x - y ∈ Q₁ := hker (x - y) (by rw [ψ.map_sub, hyx, sub_self])
    simpa [sub_add_cancel] using Q₁.add_mem hsub hyQ
  have han : hpow a n ⊆ (Q₁ : Set G₁) := hQ₁.2 a ha0 has
  rw [← image_hpow]
  rintro z ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Hyperideal.mem_mapOfSurjective_iff]
  exact ⟨x, han hx, rfl⟩

/-- Corollary (L339–L341): if `P ≤ Q` and `Q` is weakly `(s, n)`-closed, then `Q / P` is weakly
`(s, n)`-closed in `G / P`. -/
theorem cor_quot_isWeaklySNClosed {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]
    {P Q : Hyperideal G} {s n : ℕ+} (hPQ : P ≤ Q) (hQ : IsWeaklySNClosed Q s n) :
    IsWeaklySNClosed
      (Q.mapOfSurjective (QuotHyperring.mkHom P) (QuotHyperring.mkHom_surjective P)) s n :=
  thmHomo_right (QuotHyperring.mkHom P) (QuotHyperring.mkHom_surjective P) hQ
    (fun _ hx ↦ hPQ (QuotHyperring.of_eq_zero_iff.mp hx))

/-- Theorem 24 (, L312–L316): in a strongly distributive commutative multiplicative
hyperring `G` having an `i`-set (without assuming a scalar identity), for `n < s`, every proper
hyperideal of `G` is weakly `(s, n)`-closed if and only if every non-nilpotent element of `G` is
`(s, n)`-Regular and `0 ∈ a^s` for all `a ∈ nilpotents G`. -/
theorem thm24_forall_isWeaklySNClosed_iff {G : Type*} [AddCommGroup G]
    [CommMultiplicativeHyperring G]
    [IsStrongDistributive G] (hI : HasISet G) {s n : ℕ+} (hns : n < s) :
    (∀ Q : Hyperideal G, Q.IsProper → IsWeaklySNClosed Q s n) ↔
      (∀ a ∉ nilpotents G, IsSNBigRegular a s n) ∧
        (∀ a ∈ nilpotents G, (0 : G) ∈ hpow a s) := by
  have hs1 : 1 < s := lt_of_le_of_lt (one_le : 1 ≤ n) hns
  constructor
  · intro hAll
    rcases hasISet_iff.mp hI with ⟨ξ, hξ⟩
    rw [isISet_iff] at hξ
    rcases hξ with ⟨hξne, _, hξcov⟩
    let I₀ : Hyperideal G := zeroMulIdeal G
    have hNil : ∀ a ∈ nilpotents G, (0 : G) ∈ hpow a s := by
      intro a ha
      by_cases hI₀_proper : I₀.IsProper
      · let e₀ : G := ∑ e ∈ ξ, e
        let : One (QuotHyperring I₀) := ⟨QuotHyperring.of I₀ e₀⟩
        let : IsStrongDistributive (QuotHyperring I₀) := isStrongDistributive_quotHyperring I₀
        let : HyperringZeroAbsorb (QuotHyperring I₀) := hyperringZeroAbsorb_quotZeroMulIdeal
        have hone_hmul : ∀ q : QuotHyperring I₀, HyperMul.hmul 1 q = {q} := by
          intro q
          induction q using QuotHyperring.induction_on with | h x =>
          have hmem : QuotHyperring.of I₀ x ∈
              HyperMul.hmul (QuotHyperring.of I₀ e₀) (QuotHyperring.of I₀ x) := by
            rw [QuotHyperring.hmul_of, CommMultiplicativeHyperring.hmul_comm e₀ x,
              hmul_finsetSum_eq_of_nonempty x hξne]
            exact ⟨x, hξcov x, rfl⟩
          exact (hmul_subsingleton_of_isStrongDistributive 1 (QuotHyperring.of I₀ x)
            ).eq_singleton_of_mem hmem
        let : IsScalarHyperringIdentity (QuotHyperring I₀) :=
          { one_hmul := hone_hmul
            hmul_one := fun q ↦ by
              rw [CommMultiplicativeHyperring.hmul_comm]
              exact hone_hmul q }
        have h1ne0 : (1 : QuotHyperring I₀) ≠ 0 := by
          obtain ⟨y, hy⟩ := Hyperideal.isProper_iff_exists_not_mem.mp hI₀_proper
          intro h10
          have hy0 : QuotHyperring.of I₀ y = 0 := by
            have h1y := hone_hmul (QuotHyperring.of I₀ y)
            rw [h10, HyperringZeroAbsorb.zero_hmul, Set.singleton_eq_singleton_iff] at h1y
            exact h1y.symm
          exact hy (QuotHyperring.of_eq_zero_iff.mp hy0)
        have hI' : HasISet (QuotHyperring I₀) := hasISet_iff.mpr ⟨{1}, isISet_singleton_one h1ne0⟩
        have hQ' : ∀ Q' : Hyperideal (QuotHyperring I₀),
            (Q' : Set (QuotHyperring I₀)) ⊆ nilpotents (QuotHyperring I₀) →
              IsWeaklySNClosed Q' s n := by
          intro Q' hQ'nil
          have hQ'_prop : Q'.IsProper := by
            rw [Hyperideal.isProper_iff_one_not_mem]
            intro h1Q'
            obtain ⟨t, ht⟩ := mem_nilpotents_iff.mp (hQ'nil h1Q')
            rw [hpow_one_scalar, Set.mem_singleton_iff] at ht
            exact h1ne0 ht.symm
          let ψ := QuotHyperring.mkHom I₀
          have hsurj := QuotHyperring.mkHom_surjective I₀
          let Q := Q'.comap ψ
          have hQ_prop : Q.IsProper := Hyperideal.IsProper.comap_of_surjective hsurj hQ'_prop
          have hQ_weak : IsWeaklySNClosed Q s n := hAll Q hQ_prop
          have hker : ∀ x : G, ψ x = 0 → x ∈ Q := by
            intro x hx
            change ψ x ∈ Q'
            rw [hx]
            exact Q'.zero_mem
          have hmap_weak : IsWeaklySNClosed (Q.mapOfSurjective ψ hsurj) s n :=
            thmHomo_right ψ hsurj hQ_weak hker
          have hmap_eq : Q.mapOfSurjective ψ hsurj = Q' := by
            refine SetLike.ext fun y ↦ ?_
            rw [Hyperideal.mem_mapOfSurjective_iff]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact hx
            · intro hy
              obtain ⟨x, rfl⟩ := hsurj y
              exact ⟨x, hy, rfl⟩
          rwa [hmap_eq] at hmap_weak
        have h0q : (0 : QuotHyperring I₀) ∈ hpow (QuotHyperring.of I₀ a) s := by
          have ha' : QuotHyperring.of I₀ a ∈ nilpotents (QuotHyperring I₀) := by
            rcases mem_nilpotents_iff.mp ha with ⟨t, ht⟩
            refine mem_nilpotents_iff.mpr ⟨t, ?_⟩
            rw [← QuotHyperring.coe_mkHom I₀, ← image_hpow]
            exact ⟨0, ht, (QuotHyperring.mkHom I₀).map_zero⟩
          exact ((thm20_nilpotent_weaklySNClosed_iff hI' hns).mp hQ') _ ha'
        rw [← QuotHyperring.coe_mkHom I₀, ← image_hpow] at h0q
        rcases h0q with ⟨b₀, hb₀, hb₀_zero⟩
        have hb₀_I₀ : b₀ ∈ I₀ := QuotHyperring.of_eq_zero_iff.mp hb₀_zero
        have hsub : hpow a s ⊆ (I₀ : Set G) := by
          intro b hb
          have hdiff : b - b₀ ∈ I₀ := sub_mem_zeroMulIdeal_of_mem_hpow hb hb₀
          simpa [sub_add_cancel] using I₀.add_mem hdiff hb₀_I₀
        exact zero_mem_hpow_of_subset_zeroMulIdeal hs1 hsub
      · have hI₀_top : I₀ = ⊤ := by
          by_contra hne
          exact hI₀_proper hne
        have hsub : hpow a s ⊆ (I₀ : Set G) := by
          intro b _
          rw [hI₀_top]
          exact Hyperideal.mem_top b
        exact zero_mem_hpow_of_subset_zeroMulIdeal hs1 hsub
    refine ⟨?_, hNil⟩
    intro a ha
    have ha0 : (0 : G) ∉ hpow a s := fun h0 ↦ ha (mem_nilpotents_iff.mpr ⟨s, h0⟩)
    let Q : Hyperideal G := Hyperideal.span (hpow a s)
    have hpow_sub_Q : hpow a n ⊆ (Q : Set G) := by
      by_cases hQp : Q.IsProper
      · exact (isWeaklySNClosed_iff.mp (hAll Q hQp)).2 a ha0 Hyperideal.subset_span
      · have hQtop : Q = ⊤ := by
          by_contra hne
          exact hQp hne
        intro z _
        rw [hQtop]
        exact Hyperideal.mem_top z
    obtain ⟨b₀, hb₀⟩ := hpow_nonempty a s
    let e₀ : G := ∑ e ∈ ξ, e
    have hb₀_mul : b₀ ∈ HyperMul.hmul b₀ e₀ := by
      rw [hmul_finsetSum_eq_of_nonempty b₀ hξne]
      exact hξcov b₀
    have hspan_le : Q ≤ hmulRangeHyperideal b₀ := by
      rw [Hyperideal.span_le]
      intro b hb
      refine ⟨e₀, ?_⟩
      have hdiff : b - b₀ ∈ HyperMul.hmul b₀ 0 := by
        rw [hmul_zero_eq_zero_hmul_zero b₀, ← mem_zeroMulIdeal_iff]
        exact sub_mem_zeroMulIdeal_of_mem_hpow hb hb₀
      have hsum : b₀ + (b - b₀) ∈ Set.image2 (· + ·) (HyperMul.hmul b₀ e₀) (HyperMul.hmul b₀ 0) :=
        Set.add_mem_add hb₀_mul hdiff
      rw [← IsStrongDistributive.hmul_add b₀ e₀ 0, add_zero] at hsum
      simpa [add_sub_cancel] using hsum
    rw [isSNBigRegular_iff]
    refine ⟨Set.univ, fun x hx ↦ ?_⟩
    rcases hspan_le (hpow_sub_Q hx) with ⟨c, hxc⟩
    exact mem_hmulSet_iff.mpr ⟨b₀, hb₀, c, Set.mem_univ c, hxc⟩
  · rintro ⟨hReg, hNil⟩ Q hQ
    rw [isWeaklySNClosed_iff]
    refine ⟨hQ, fun x hx0 hxs ↦ ?_⟩
    have hx_not_nil : x ∉ nilpotents G := fun hxnil ↦ hx0 (hNil x hxnil)
    obtain ⟨B, hB⟩ := (isSNBigRegular_iff.mp (hReg x hx_not_nil))
    exact hB.trans ((hmulSet_mono hxs Set.Subset.rfl).trans (Q.hmulSet_subset_right B))

end GlobalCharacterisationAndHom

end Papers.arxiv_2305_13502
