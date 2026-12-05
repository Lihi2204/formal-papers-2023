module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.SplittingField.Construction
public import «Papers».arxiv_2306_14342.Automorphisms
public import «Papers».arxiv_2306_14342.DualContainingBCH

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, "New Euclidean and Hermitian
   Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances", arXiv:2306.14342 (v1),
   https://arxiv.org/abs/2306.14342. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.14342/README.md.
-/

/-!
# Euclidean and Hermitian Self-Dual Repeated-Root Cyclic Codes

This module formalizes Section 4 of Hao Chen, *"New Euclidean and Hermitian Self-Dual Cyclic Codes
with Square-Root-Like Minimum Distances"* (`arXiv:2306.14342v1`):

1. Existence of primitive $n$-th roots of unity in the splitting field of $X^n - 1$ over any
   finite field $F$ with $\gcd(|F|, n) = 1$ (`exists_isPrimitiveRoot_splittingField`).
2. Defining-set formula for the Hermitian dual of a cyclic code over ${\bf F}_{q^2}$ with
   $q = 2^s$ (`hermitianDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet`).
3. **Theorem 4.1 & Corollary 4.1** (`main.tex:138-145`): Euclidean self-dual repeated-root cyclic
   codes over ${\bf F}_{2^s}$ of length $n = 2(2^{sm} - 1)/\mu$ with minimum distance at least
   $\sqrt{2^{s-1} n / \mu} - 2^s / \mu$ and permutation automorphism subgroups
   $\mathbb{Z}_n$ and $\mathbb{Z}_2 \times \mathbb{Z}_{n/2}$ (`theorem_4_1`, `corollary_4_1`).
4. **Theorem 4.2 & Corollary 4.2** (`main.tex:149-153`): Hermitian self-dual repeated-root cyclic
   codes over ${\bf F}_{2^{2s}}$ of length $n = 2(2^{2sm} - 1)/\mu$ with minimum distance at least
   $\sqrt{n / (2\mu)}$ and permutation automorphism subgroups $\mathbb{Z}_n$ and
   $\mathbb{Z}_2 \times \mathbb{Z}_{n/2}$ (`theorem_4_2`, `corollary_4_2`).
5. Concrete non-vacuity instantiations of Corollary 4.1 and Corollary 4.2 over $\mathbb{F}_4$
   (`corollary_4_1_witness_galoisField_two_two`, `corollary_4_2_witness_galoisField_two_two`).
-/

public section

namespace Papers.arxiv_2306_14342

open Finset Module Polynomial TauCeti

/-! ### Splitting-field primitive roots of unity -/

noncomputable section SplittingPrimitiveRoot

/-- Any finite field of cardinality $2^t$ has characteristic $2$. -/
theorem charP_two_of_card_eq_two_pow {F : Type*} [Field F] [Fintype F] {t : ℕ}
    (hcard : Fintype.card F = 2 ^ t) : CharP F 2 := by
  obtain ⟨p, hcharp, k, hp_prime, hcardp⟩ := FiniteField.card' F
  rw [hcard] at hcardp
  have hp_dvd : p ∣ 2 ^ t := hcardp ▸ dvd_pow_self p k.ne_zero
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow hp_dvd)
  exact hp2 ▸ hcharp

/-- Over a finite field $F$ with $\gcd(|F|, n) = 1$ ($n \ne 0$), the splitting field of
$X^n - 1 \in F[X]$ contains a primitive $n$-th root of unity. -/
theorem exists_isPrimitiveRoot_splittingField (F : Type*) [Field F] [Fintype F]
    {n : ℕ} [NeZero n] (hcop : (Fintype.card F).Coprime n) :
    ∃ α : (Polynomial.X ^ n - 1 : F[X]).SplittingField, IsPrimitiveRoot α n := by
  classical
  let E := (Polynomial.X ^ n - 1 : F[X]).SplittingField
  have hnF : (n : F) ≠ 0 := by
    obtain ⟨p, hcharp, k, hp_prime, hcardp⟩ := FiniteField.card' F
    have hp_dvd_card : p ∣ Fintype.card F := hcardp ▸ dvd_pow_self p k.ne_zero
    have hndvd : ¬ (p ∣ n) := fun hdvd ↦ by
      have hg : p ∣ Nat.gcd (Fintype.card F) n := Nat.dvd_gcd hp_dvd_card hdvd
      rw [hcop.gcd_eq_one] at hg
      exact hp_prime.not_dvd_one hg
    let : CharP F p := hcharp
    exact (CharP.cast_eq_zero_iff F p n).not.mpr hndvd
  have hsep : Separable (Polynomial.X ^ n - 1 : F[X]) := by
    simpa only [C_1] using Polynomial.separable_X_pow_sub_C (1 : F) hnF one_ne_zero
  have hsep_map : Separable ((Polynomial.X ^ n - 1 : F[X]).map (algebraMap F E)) := hsep.map
  have hsepE : Separable (Polynomial.X ^ n - 1 : E[X]) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using hsep_map
  have hsplits : Splits ((Polynomial.X ^ n - 1 : F[X]).map (algebraMap F E)) :=
    Polynomial.SplittingField.splits (Polynomial.X ^ n - 1 : F[X])
  have hsplitsE : Splits (Polynomial.X ^ n - 1 : E[X]) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using hsplits
  have hdegE : (Polynomial.X ^ n - 1 : E[X]).natDegree = n := by
    simpa only [C_1] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : E)
  have hcard_roots : (Polynomial.X ^ n - 1 : E[X]).roots.card = n := by
    rw [← hsplitsE.natDegree_eq_card_roots, hdegE]
  have hnodup : (Polynomial.X ^ n - 1 : E[X]).roots.Nodup :=
    Polynomial.nodup_roots hsepE
  let s := (Polynomial.X ^ n - 1 : E[X]).roots.toFinset
  have hs_card : s.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  let f : s → rootsOfUnity n E := fun ⟨x, hx⟩ ↦
    have hxpow : x ^ n = 1 := by
      have hne0 : (Polynomial.X ^ n - 1 : E[X]) ≠ 0 := by
        simpa only [C_1] using (monic_X_pow_sub_C (1 : E) (NeZero.ne n)).ne_zero
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0, IsRoot.def, eval_sub, eval_pow,
        eval_X, eval_one, sub_eq_zero] at hx
      exact hx
    ⟨Units.mk0 x (fun hx0 ↦ by simp [hx0, zero_pow (NeZero.ne n)] at hxpow),
      (mem_rootsOfUnity n _).mpr (Units.ext (by simpa using hxpow))⟩
  have hinj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦
    Subtype.ext (congrArg (fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E)) hxy)
  have hle_card : n ≤ Nat.card (rootsOfUnity n E) := by
    calc n = s.card := hs_card.symm
      _ = Nat.card s := ((Nat.card_eq_fintype_card (α := s)).trans (Fintype.card_coe s)).symm
      _ ≤ Nat.card (rootsOfUnity n E) :=
        Finite.card_le_of_injective' hinj fun h0 ↦ absurd h0 Nat.card_pos.ne'
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := rootsOfUnity n E)
  have hζ_pow : ζ ^ n = 1 :=
    Subtype.ext (by simpa [Subgroup.coe_pow] using (mem_rootsOfUnity n _).mp ζ.2)
  have hord_dvd : orderOf ζ ∣ n := orderOf_dvd_of_pow_eq_one hζ_pow
  have hle_n : orderOf ζ ≤ n := Nat.le_of_dvd (NeZero.pos n) hord_dvd
  have hord_eq : orderOf ζ = n := by omega
  refine ⟨((ζ : Eˣ) : E), ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · have hcoe := congrArg (fun u : rootsOfUnity n E ↦ ((u : Eˣ) : E)) hζ_pow
    simpa [Subgroup.coe_pow] using hcoe
  · have hζl : ζ ^ l = 1 := Subtype.ext (Units.ext (by simpa [Subgroup.coe_pow] using hl))
    have hdvd := orderOf_dvd_of_pow_eq_one hζl
    rwa [hord_eq] at hdvd

end SplittingPrimitiveRoot

/-! ### Hermitian dual defining sets and helper minimum distance bounds -/

noncomputable section MainHelpers

private lemma pow_two_pow_add {E : Type*} [CommRing E] [CharP E 2] (s : ℕ) (x y : E) :
    (x + y) ^ (2 ^ s) = x ^ (2 ^ s) + y ^ (2 ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq, CharTwo.two_eq_zero (R := E)]
    simp

private lemma pow_two_pow_sum {ι E : Type*} [CommRing E] [CharP E 2] (s : ℕ) (t : Finset ι)
    (f : ι → E) :
    (∑ i ∈ t, f i) ^ (2 ^ s) = ∑ i ∈ t, (f i) ^ (2 ^ s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero s (by decide : 2 ≠ 0))]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, pow_two_pow_add, ih, Finset.sum_insert ha]

/-- In characteristic $2$, the Hermitian dual of a cyclic code over ${\bf F}_{2^{2s}}$ with
$q^2$-cyclotomic closed defining set ${\bf T}$ is the cyclic code with defining set
${\bf T}_H^{\perp} = \{-q i : i \in {\bf T}^c\} = ({\bf T}^c)^{-q}$. -/
theorem hermitianDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet (F : Type*) [Field F] [Fintype F]
    [CharP F 2] {s : ℕ} (hq : Nat.card F = (2 ^ s) ^ 2) {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] {n : ℕ} [NeZero n] (hcop : ((2 ^ s) ^ 2).Coprime n)
    {α : E} (hα : IsPrimitiveRoot α n) {T : Finset (ZMod n)}
    (hT : IsCyclotomicClosed n ((2 ^ s) ^ 2) T) :
    (cyclicCodeOfGenPoly n (genPolyOfDefiningSet F α T)).hermitianDual (2 ^ s) hq =
      cyclicCodeOfGenPoly n
        (genPolyOfDefiningSet F α (negMulDefiningSet n (2 ^ s) Tᶜ)) := by
  let q := 2 ^ s
  have hcardF : Fintype.card F = q ^ 2 := by rw [← Nat.card_eq_fintype_card, hq]
  have hcopF : (Fintype.card F).Coprime n := hcardF ▸ hcop
  have hTF : IsCyclotomicClosed n (Fintype.card F) T := hcardF ▸ hT
  have hq_cop : q.Coprime n := (Nat.coprime_pow_left_iff (by decide : 0 < 2) q n).mp hcop
  have hcharE : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  have hT_euc : IsCyclotomicClosed n (Fintype.card F) (negDefiningSet n Tᶜ) :=
    (hTF.compl hcopF).negDefiningSet
  have hT_herm : IsCyclotomicClosed n (Fintype.card F) (negMulDefiningSet n q Tᶜ) :=
    (hTF.compl hcopF).negMulDefiningSet q
  have haeval_poly : ∀ (w : Fin n → F) (x : E),
      aeval x (codewordToPoly w) = ∑ i : Fin n, algebraMap F E (w i) * x ^ (i : ℕ) := by
    intro w x
    change aeval x (∑ i : Fin n, Polynomial.monomial (i : ℕ) (w i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.aeval_monomial]
  have haeval_q : ∀ (v : Fin n → F) (j : ZMod n),
      aeval (α ^ (-(q : ZMod n) * j).val) (codewordToPoly v) = 0 ↔
        aeval (α ^ (-j).val) (codewordToPoly (fun i ↦ v i ^ q)) = 0 := by
    intro v j
    have hpow_mod : ∀ k : ℕ, α ^ k = α ^ (k % n) := fun k ↦ by
      conv_lhs => rw [← Nat.mod_add_div k n]
      rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
    have hpow_eq : α ^ (-(q : ZMod n) * j).val = (α ^ (-j).val) ^ q := by
      rw [← pow_mul, hpow_mod (-(q : ZMod n) * j).val, hpow_mod ((-j).val * q)]
      congr 1
      refine (ZMod.natCast_eq_natCast_iff' _ _ n).mp ?_
      rw [ZMod.natCast_zmod_val (-(q : ZMod n) * j), Nat.cast_mul, ZMod.natCast_zmod_val (-j)]
      ring
    rw [haeval_poly, haeval_poly, hpow_eq]
    have hsum_eq :
        (∑ i : Fin n, algebraMap F E (v i) * ((α ^ (-j).val) ^ q) ^ (i : ℕ)) =
          (∑ i : Fin n, algebraMap F E (v i ^ q) * (α ^ (-j).val) ^ (i : ℕ)) ^ q := by
      rw [pow_two_pow_sum s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvq : (v i ^ q) ^ q = v i := by
        rw [← pow_mul, ← sq, ← hcardF, FiniteField.pow_card]
      calc (algebraMap F E) (v i) * ((α ^ (-j).val) ^ q) ^ (i : ℕ)
          = (algebraMap F E) ((v i ^ q) ^ q) * ((α ^ (-j).val) ^ (i : ℕ)) ^ q := by
            rw [hvq, ← pow_mul, mul_comm q (i : ℕ), pow_mul]
        _ = ((algebraMap F E) (v i ^ q) * (α ^ (-j).val) ^ (i : ℕ)) ^ q := by
            rw [map_pow, mul_pow]
    rw [hsum_eq, pow_eq_zero_iff (pow_ne_zero s (by decide : 2 ≠ 0)), eq_comm]
  ext v
  rw [hermitianDual_eq_qPowerCode_euclideanDual hq, mem_qPowerCode_iff,
    euclideanDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hcopF hα hTF,
    mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly,
    ← Polynomial.map_dvd_map (algebraMap F E) (algebraMap F E).injective
      (genPolyOfDefiningSet_monic F α (negDefiningSet n Tᶜ)),
    ← Polynomial.map_dvd_map (algebraMap F E) (algebraMap F E).injective
      (genPolyOfDefiningSet_monic F α (negMulDefiningSet n q Tᶜ)),
    map_genPolyOfDefiningSet_eq_prod F hcopF hα hT_euc,
    map_genPolyOfDefiningSet_eq_prod F hcopF hα hT_herm]
  constructor
  · intro hdvd
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ((ZMod.pow_val_injective hα).ne hab)))) fun x hx ↦ ?_
    rcases mem_negMulDefiningSet_iff.mp hx with ⟨j, hj, rfl⟩
    have hj_euc : -j ∈ negDefiningSet n Tᶜ := mem_negDefiningSet_iff.mpr (by simpa using hj)
    have hroot : (X - C (α ^ (-j).val)) ∣
        (codewordToPoly (fun i ↦ v i ^ q)).map (algebraMap F E) :=
      (Finset.dvd_prod_of_mem _ hj_euc).trans hdvd
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def] at hroot ⊢
    exact (haeval_q v j).mpr hroot
  · intro hdvd
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ((ZMod.pow_val_injective hα).ne hab)))) fun k hk ↦ ?_
    rw [mem_negDefiningSet_iff] at hk
    have hmem_herm : -(q : ZMod n) * (-k) ∈ negMulDefiningSet n q Tᶜ :=
      mem_negMulDefiningSet_iff.mpr ⟨-k, hk, rfl⟩
    have hroot : (X - C (α ^ (-(q : ZMod n) * (-k)).val)) ∣
        (codewordToPoly v).map (algebraMap F E) :=
      (Finset.dvd_prod_of_mem _ hmem_herm).trans hdvd
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def] at hroot ⊢
    have h1 := (haeval_q v (-k)).mp hroot
    simpa [neg_neg] using h1

private lemma two_le_hammingMinDist_plotkinCode_top_bot {F : Type*} [Field F] [DecidableEq F]
    {n₀ : ℕ} [NeZero n₀] :
    2 ≤ (plotkinCode (⊤ : LinearCode F (Fin n₀)) ⊥ : Set (Fin (2 * n₀) → F)).hammingMinDist := by
  let u₀ : Fin n₀ → F := Pi.single ⟨0, NeZero.pos n₀⟩ 1
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, NeZero.pos n₀⟩
    simp [u₀] at h0
  have hne : plotkinCode (⊤ : LinearCode F (Fin n₀)) ⊥ ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨plotkinWord u₀ 0,
      plotkinWord_mem_plotkinCode Submodule.mem_top (Submodule.zero_mem ⊥),
      fun h ↦ hu₀_ne (plotkinWord_eq_zero_iff.mp h).1⟩
  have hne' : (plotkinCode (⊤ : LinearCode F (Fin n₀)) ⊥).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne (Submodule.ext fun w ↦ by
      simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot w)
  change 2 ≤ ((plotkinCode (⊤ : LinearCode F (Fin n₀)) ⊥).toAddSubgroup :
    Set (Fin (2 * n₀) → F)).hammingMinDist
  refine (Set.le_hammingMinDist_iff_hammingNorm hne').mpr fun w hw hw0 ↦ ?_
  obtain ⟨u, _, v, hv, rfl⟩ := mem_plotkinCode_iff.mp hw
  rw [Submodule.mem_bot] at hv
  subst hv
  have hu0 : u ≠ 0 := fun h ↦ hw0 (plotkinWord_eq_zero_iff.mpr ⟨h, rfl⟩)
  have hi : ∃ i : Fin n₀, u i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu0 (funext hall)
  rcases hi with ⟨i, hi0⟩
  have hwt_pos : 1 ≤ hammingNorm u :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩⟩
  rw [hammingNorm_plotkinWord_zero_right]
  omega

private lemma real_sqrt_euclidean_bound {s m μ d : ℕ} (hs : 1 ≤ s) (hm : Odd m) (hμ : 0 < μ)
    (hd : ((2 ^ (s * ((m + 1) / 2)) - 2 ^ s : ℕ) : ℝ) / (μ : ℝ) ≤ (d : ℝ)) :
    let n := 2 * ((2 ^ (s * m) - 1) / μ)
    Real.sqrt ((2 ^ (s - 1) * (n : ℝ)) / (μ : ℝ)) - (2 ^ s : ℝ) / (μ : ℝ) ≤ (d : ℝ) := by
  dsimp only
  set n := 2 * ((2 ^ (s * m) - 1) / μ)
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have h1 : (2 ^ s : ℕ) ≤ 2 ^ (s * ((m + 1) / 2)) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (Nat.le_mul_of_pos_right s (by obtain ⟨k, rfl⟩ := hm; omega))
  have hsub_cast : ((2 ^ (s * ((m + 1) / 2)) - 2 ^ s : ℕ) : ℝ) =
      (2 ^ (s * ((m + 1) / 2)) : ℝ) - (2 ^ s : ℝ) := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsub_cast] at hd
  have hn_le : (n : ℝ) ≤ 2 * (((2 ^ (s * m) : ℝ) - 1) / (μ : ℝ)) := by
    dsimp only [n]
    push_cast
    have hdiv_le : (((2 ^ (s * m) - 1) / μ : ℕ) : ℝ) ≤ ((2 ^ (s * m) - 1 : ℕ) : ℝ) / (μ : ℝ) :=
      Nat.cast_div_le
    have hsub1 : ((2 ^ (s * m) - 1 : ℕ) : ℝ) = (2 ^ (s * m) : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hsub1] at hdiv_le
    linarith
  have hrad_lt :
      (2 ^ (s - 1) * (n : ℝ)) / (μ : ℝ) < ((2 ^ (s * ((m + 1) / 2)) : ℝ) / (μ : ℝ)) ^ 2 := by
    have h2s : (2 ^ (s - 1) : ℝ) * 2 = (2 ^ s : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    have hpow_sq : (2 ^ s : ℝ) * (2 ^ (s * m) : ℝ) = (2 ^ (s * ((m + 1) / 2)) : ℝ) ^ 2 := by
      rw [← pow_add, ← pow_mul (2 : ℝ) _ 2]
      congr 1
      obtain ⟨k, rfl⟩ := hm
      have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hdiv2]
      ring
    have hnum_lt : 2 ^ (s - 1) * (n : ℝ) < (2 ^ (s * ((m + 1) / 2)) : ℝ) ^ 2 / (μ : ℝ) := by
      calc 2 ^ (s - 1) * (n : ℝ) ≤ 2 ^ (s - 1) * (2 * (((2 ^ (s * m) : ℝ) - 1) / (μ : ℝ))) :=
            mul_le_mul_of_nonneg_left hn_le (by positivity)
        _ = ((2 ^ s : ℝ) * (2 ^ (s * m) : ℝ) - (2 ^ s : ℝ)) / (μ : ℝ) := by
            rw [← mul_assoc, h2s]
            ring
        _ = ((2 ^ (s * ((m + 1) / 2)) : ℝ) ^ 2 - (2 ^ s : ℝ)) / (μ : ℝ) := by rw [hpow_sq]
        _ < (2 ^ (s * ((m + 1) / 2)) : ℝ) ^ 2 / (μ : ℝ) :=
            div_lt_div_of_pos_right (by linarith [show (0 : ℝ) < (2 ^ s : ℝ) by positivity]) hμ_pos
    calc (2 ^ (s - 1) * (n : ℝ)) / (μ : ℝ) <
          ((2 ^ (s * ((m + 1) / 2)) : ℝ) ^ 2 / (μ : ℝ)) / (μ : ℝ) :=
          div_lt_div_of_pos_right hnum_lt hμ_pos
      _ = ((2 ^ (s * ((m + 1) / 2)) : ℝ) / (μ : ℝ)) ^ 2 := by ring
  have hsqrt_le : Real.sqrt ((2 ^ (s - 1) * (n : ℝ)) / (μ : ℝ)) ≤
      (2 ^ (s * ((m + 1) / 2)) : ℝ) / (μ : ℝ) := by
    calc Real.sqrt ((2 ^ (s - 1) * (n : ℝ)) / (μ : ℝ)) ≤
          Real.sqrt (((2 ^ (s * ((m + 1) / 2)) : ℝ) / (μ : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hrad_lt.le
      _ = (2 ^ (s * ((m + 1) / 2)) : ℝ) / (μ : ℝ) := Real.sqrt_sq (by positivity)
  rw [sub_div] at hd
  linarith

private lemma real_sqrt_hermitian_bound {s m μ d : ℕ} (hμ : 0 < μ)
    (hd : (2 ^ (s * m) : ℝ) / (μ : ℝ) ≤ (d : ℝ)) :
    let n := 2 * ((2 ^ (2 * s * m) - 1) / μ)
    Real.sqrt ((n : ℝ) / (2 * (μ : ℝ))) ≤ (d : ℝ) := by
  dsimp only
  set n := 2 * ((2 ^ (2 * s * m) - 1) / μ)
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have hn_le : (n : ℝ) ≤ 2 * (((2 ^ (2 * s * m) : ℝ) - 1) / (μ : ℝ)) := by
    dsimp only [n]
    push_cast
    have hdiv_le : (((2 ^ (2 * s * m) - 1) / μ : ℕ) : ℝ) ≤
        ((2 ^ (2 * s * m) - 1 : ℕ) : ℝ) / (μ : ℝ) := Nat.cast_div_le
    have hsub_cast : ((2 ^ (2 * s * m) - 1 : ℕ) : ℝ) = (2 ^ (2 * s * m) : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hsub_cast] at hdiv_le
    linarith
  have hrad_le : (n : ℝ) / (2 * (μ : ℝ)) ≤ ((2 ^ (s * m) : ℝ) / (μ : ℝ)) ^ 2 := by
    have hpow_sq : (2 ^ (2 * s * m) : ℝ) = (2 ^ (s * m) : ℝ) ^ 2 := by
      rw [← pow_mul]
      congr 1
      ring
    calc (n : ℝ) / (2 * (μ : ℝ)) ≤
          (2 * (((2 ^ (2 * s * m) : ℝ) - 1) / (μ : ℝ))) / (2 * (μ : ℝ)) :=
          div_le_div_of_nonneg_right hn_le (by positivity)
      _ = ((2 ^ (s * m) : ℝ) ^ 2 - 1) / (μ : ℝ) ^ 2 := by
          rw [hpow_sq]
          field_simp
      _ ≤ (2 ^ (s * m) : ℝ) ^ 2 / (μ : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ((2 ^ (s * m) : ℝ) / (μ : ℝ)) ^ 2 := by ring
  calc Real.sqrt ((n : ℝ) / (2 * (μ : ℝ))) ≤
        Real.sqrt (((2 ^ (s * m) : ℝ) / (μ : ℝ)) ^ 2) := Real.sqrt_le_sqrt hrad_le
    _ = (2 ^ (s * m) : ℝ) / (μ : ℝ) := Real.sqrt_sq (by positivity)
    _ ≤ (d : ℝ) := hd

end MainHelpers

/-! ### Theorems 4.1 & 4.2 and Corollaries 4.1 & 4.2 -/

noncomputable section MainConstructions

/-- **Theorem 4.1** (`main.tex:138-140`):
for $s \ge 1$, odd $m \ge 3$, $\mu \mid 2^{sm} - 1$, and $n = 2(2^{sm} - 1)/\mu$, over any finite
field $F$ of cardinality $2^s$, there exists a Euclidean self-dual repeated-root cyclic code
${\bf C}_1 \subseteq F^n$ of dimension $n/2$ generated by $g_1^2 g_2$ with
$g_1 g_2 \mid X^{n/2} - 1$, containing $\mathbb{Z}_n$ and $\mathbb{Z}_2 \times \mathbb{Z}_{n/2}$
in its permutation automorphism group, and satisfying
$d({\bf C}_1) \ge \sqrt{2^{s-1} n / \mu} - 2^s / \mu$. -/
theorem theorem_4_1 (F : Type*) [Field F] [Fintype F] [DecidableEq F] {s m μ : ℕ}
    (hs : 1 ≤ s) (hF_card : Fintype.card F = 2 ^ s) (hm_odd : Odd m) (hm_ge3 : 3 ≤ m)
    (hμ_dvd : μ ∣ 2 ^ (s * m) - 1) (hμ_pos : 0 < μ) :
    let n := 2 * ((2 ^ (s * m) - 1) / μ)
    ∃ C₁ : LinearCode F (Fin n),
      IsCyclicCode C₁ ∧ C₁.IsSelfDual ∧ Module.finrank F C₁ = n / 2 ∧
      (∃ g₁ g₂ : F[X], g₁ * g₂ ∣ X ^ (n / 2) - 1 ∧ C₁ = cyclicCodeOfGenPoly n (g₁ ^ 2 * g₂)) ∧
      (∃ φ : Multiplicative (ZMod n) →* permutationAut C₁, Function.Injective φ) ∧
      (∃ ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod (n / 2)) →* permutationAut C₁,
        Function.Injective ψ) ∧
      ((2 ^ (s * ((m + 1) / 2)) - 2 ^ s) / μ : ℕ) ≤ (C₁ : Set (Fin n → F)).hammingMinDist ∧
      Real.sqrt ((2 ^ (s - 1) * (n : ℝ)) / (μ : ℝ)) - (2 ^ s : ℝ) / (μ : ℝ) ≤
        ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
  dsimp only
  rw [pow_mul 2 s m]
  set q := 2 ^ s
  set n₀ := (q ^ m - 1) / μ
  set n := 2 * n₀
  have hq_pow : q ^ m = 2 ^ (s * m) := by dsimp [q]; rw [← pow_mul]
  have hq_half : q ^ ((m + 1) / 2) = 2 ^ (s * ((m + 1) / 2)) := by dsimp [q]; rw [← pow_mul]
  have hn_eq : 2 * ((2 ^ (s * m) - 1) / μ) = n := by dsimp [n, n₀]; rw [hq_pow]
  have hn_div2 : n / 2 = n₀ := Nat.mul_div_right n₀ (by decide)
  have hq_even : Even q := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hm_pos : 0 < m := by omega
  have hμ_dvd' : μ ∣ q ^ m - 1 := hq_pow ▸ hμ_dvd
  have hqm_gt : 1 < q ^ m := Nat.one_lt_pow hm_pos.ne'
    (by dsimp [q]; exact Nat.one_lt_two_pow_iff.mpr (by omega))
  have hn₀_pos : 0 < n₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hμ_dvd') hμ_pos
  have _ : NeZero n₀ := ⟨hn₀_pos.ne'⟩
  have _ : NeZero n := ⟨by dsimp [n]; omega⟩
  have hμn₀ : μ * n₀ = q ^ m - 1 := Nat.mul_div_cancel' hμ_dvd'
  have hn₀_odd : Odd n₀ := by
    have hqm_odd : Odd (q ^ m - 1) := by
      have hqm_even : Even (q ^ m) := Nat.even_pow.mpr ⟨hq_even, hm_pos.ne'⟩
      obtain ⟨k, hk⟩ := hqm_even
      exact ⟨k - 1, by omega⟩
    rw [← hμn₀] at hqm_odd
    exact (Nat.odd_mul.mp hqm_odd).2
  have hcop : (Fintype.card F).Coprime n₀ := by
    rw [hF_card]
    have hcop_full : q.Coprime (q ^ m - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      refine Nat.dvd_antisymm ?_ (one_dvd _)
      have hg1 : Nat.gcd q (q ^ m - 1) ∣ q ^ m - (q ^ m - 1) :=
        Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self _ hm_pos.ne'))
          (Nat.gcd_dvd_right _ _)
      rwa [Nat.sub_sub_self hqm_gt.le] at hg1
    exact hcop_full.coprime_dvd_right ⟨μ, by simpa [mul_comm] using hμn₀.symm⟩
  have hchar2 : CharP F 2 := charP_two_of_card_eq_two_pow hF_card
  let E := (Polynomial.X ^ n₀ - 1 : F[X]).SplittingField
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_splittingField F hcop
  change IsPrimitiveRoot (α : E) n₀ at hα
  set δ := (q ^ ((m + 1) / 2) - q) / μ
  set T := bchDefiningSet n₀ q δ
  set g₁ := genPolyOfDefiningSet F α T
  set C := cyclicCodeOfGenPoly n₀ g₁
  have h32 := theorem_3_2 F hF_card hm_odd hm_pos hμ_dvd' hμ_pos hα
  dsimp only at h32
  have h21 := theorem_2_1_euclidean (C := C) h32.1
  have hT_closed : IsCyclotomicClosed n₀ (Fintype.card F) T :=
    hF_card ▸ isCyclotomicClosed_bchDefiningSet (hF_card ▸ hcop) δ
  have hg₁_dvd : g₁ ∣ Polynomial.X ^ n₀ - 1 :=
    genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hT_closed
  have hdual_defset :
      C.euclideanDual =
        cyclicCodeOfGenPoly n₀ (genPolyOfDefiningSet F α (negDefiningSet n₀ Tᶜ)) :=
    euclideanDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hcop hα hT_closed
  have hg₁_dvd_dual : g₁ ∣ genPolyOfDefiningSet F α (negDefiningSet n₀ Tᶜ) := by
    have hT_dual : IsCyclotomicClosed n₀ (Fintype.card F) (negDefiningSet n₀ Tᶜ) :=
      (hT_closed.compl hcop).negDefiningSet
    have hsub : T ⊆ negDefiningSet n₀ Tᶜ := by
      have hdisj : Disjoint T (negDefiningSet n₀ T) :=
        (isEuclideanDualContaining_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff F hcop hα
          hT_closed).mp h32.1
      intro x hxT
      rw [mem_negDefiningSet_iff, Finset.mem_compl]
      intro hxneg
      exact Finset.disjoint_left.mp hdisj hxT (mem_negDefiningSet_iff.mpr hxneg)
    rw [← Polynomial.map_dvd_map (algebraMap F E) (algebraMap F E).injective
        (genPolyOfDefiningSet_monic F α T),
      map_genPolyOfDefiningSet_eq_prod F hcop hα hT_closed,
      map_genPolyOfDefiningSet_eq_prod F hcop hα hT_dual]
    exact Finset.prod_dvd_prod_of_subset T (negDefiningSet n₀ Tᶜ) _ hsub
  obtain ⟨g₂, hg₂_eq⟩ := hg₁_dvd_dual
  have hdual_g1g2 : C.euclideanDual = cyclicCodeOfGenPoly n₀ (g₁ * g₂) := by
    rw [hdual_defset, hg₂_eq]
  have hg1g2_dvd : g₁ * g₂ ∣ Polynomial.X ^ n₀ - 1 := by
    rw [← hg₂_eq]
    exact genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα (hT_closed.compl hcop).negDefiningSet
  let C₁ := cyclicCodeOfGenPoly n (g₁ ^ 2 * g₂)
  have hpeq : IsPermutationEquivalent (plotkinCode C C.euclideanDual) C₁ := by
    change IsPermutationEquivalent (plotkinCode C C.euclideanDual) (cyclicCodeOfGenPoly n _)
    rw [hdual_g1g2]
    exact vanLint_isPermutationEquivalent hn₀_odd hg1g2_dvd
  have hC₁_cyc : IsCyclicCode C₁ :=
    isCyclicCode_cyclicCodeOfGenPoly (sq_mul_dvd_X_pow_two_mul_sub_one hg1g2_dvd)
  have hC₁_sd : C₁.IsSelfDual := isSelfDual_of_isPermutationEquivalent hpeq h21.1
  have hC₁_dim : Module.finrank F C₁ = n / 2 := by
    rw [← hpeq.finrank_eq, h21.2.1, hn_div2]
  have hC_cyc : IsCyclicCode C := isCyclicCode_cyclicCodeOfGenPoly hg₁_dvd
  have hCdual_cyc : IsCyclicCode C.euclideanDual := hC_cyc.euclideanDual
  have haut_prod :
      ∃ ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod (n / 2)) →* permutationAut C₁,
        Function.Injective ψ := by
    rw [hn_div2]
    exact exists_injective_hom_of_isPermutationEquivalent hpeq
      ⟨plotkinAutSubgroupHom hC_cyc hCdual_cyc h32.1.euclideanDual_le,
        injective_plotkinAutSubgroupHom hC_cyc hCdual_cyc h32.1.euclideanDual_le⟩
  have haut_cyc : ∃ φ : Multiplicative (ZMod n) →* permutationAut C₁, Function.Injective φ :=
    ⟨cyclicCode_cyclicSubgroupHom hC₁_cyc, injective_cyclicCode_cyclicSubgroupHom hC₁_cyc⟩
  have hdist_plotkin :
      (2 ≤ δ → δ + 2 ≤ (plotkinCode C C.euclideanDual : Set (Fin n → F)).hammingMinDist) ∧
      (δ ≤ 1 → 2 ≤ (plotkinCode C C.euclideanDual : Set (Fin n → F)).hammingMinDist) := by
    constructor
    · intro hδ2
      have hdual_2 : δ + 2 ≤ (C.euclideanDual : Set (Fin n₀ → F)).hammingMinDist :=
        h32.2.2.2 hδ2
      have hC : δ ≤ (C : Set (Fin n₀ → F)).hammingMinDist := h32.2.1
      have h2C : δ + 2 ≤ 2 * (C : Set (Fin n₀ → F)).hammingMinDist := by omega
      exact (le_min hdual_2 h2C).trans h21.2.2
    · intro hδ1
      have hT_empty : T = ∅ := by
        ext x
        simp only [T, mem_bchDefiningSet_iff, Finset.mem_Ico, Finset.notMem_empty, iff_false,
          not_exists, not_and]
        intro i hi
        omega
      have hg₁_one : g₁ = 1 := by
        dsimp only [g₁]
        rw [hT_empty, genPolyOfDefiningSet_def]
        exact Finset.prod_eq_one fun C hC ↦ absurd C.2 (by simp)
      have hC_top : C = ⊤ := by
        dsimp only [C]
        rw [hg₁_one, cyclicCodeOfGenPoly_one]
      have hCdual_bot : C.euclideanDual = ⊥ := by
        rw [hC_top, Submodule.euclideanDual_top_eq_bot]
      rw [hCdual_bot, hC_top]
      exact two_le_hammingMinDist_plotkinCode_top_bot
  have hdist_eq :
      (plotkinCode C C.euclideanDual : Set (Fin n → F)).hammingMinDist =
        (C₁ : Set (Fin n → F)).hammingMinDist := hpeq.hammingMinDist_eq
  have hdist_nat : ((2 ^ (s * ((m + 1) / 2)) - 2 ^ s) / μ : ℕ) ≤
      (C₁ : Set (Fin n → F)).hammingMinDist := by
    have hδ_le : δ ≤ (C₁ : Set (Fin n → F)).hammingMinDist := by
      rw [← hdist_eq]
      by_cases hδ2 : 2 ≤ δ
      · exact (le_add_right le_rfl).trans (hdist_plotkin.1 hδ2)
      · have hδ1 : δ ≤ 1 := by omega
        rcases eq_or_ne δ 0 with hδ0 | hδne0
        · rw [hδ0]; exact Nat.zero_le _
        · exact (show δ ≤ 2 by omega).trans (hdist_plotkin.2 hδ1)
    simpa only [δ, q, hq_half] using hδ_le
  have hdist_real_rhs :
      ((2 ^ (s * ((m + 1) / 2)) - 2 ^ s : ℕ) : ℝ) / (μ : ℝ) ≤
        ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
    have hμ_posR : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ_pos
    have hlt_num : 2 ^ (s * ((m + 1) / 2)) - 2 ^ s < μ * (δ + 1) := by
      have hdm := Nat.div_add_mod (2 ^ (s * ((m + 1) / 2)) - 2 ^ s) μ
      have hmod := Nat.mod_lt (2 ^ (s * ((m + 1) / 2)) - 2 ^ s) hμ_pos
      have hδ_eq : (2 ^ (s * ((m + 1) / 2)) - 2 ^ s) / μ = δ := by
        dsimp [δ]; rw [hq_half]
      rw [hδ_eq] at hdm
      nlinarith
    have hdiv_real :
        ((2 ^ (s * ((m + 1) / 2)) - 2 ^ s : ℕ) : ℝ) / (μ : ℝ) < (δ : ℝ) + 1 := by
      rw [div_lt_iff₀ hμ_posR]
      have hltR : ((2 ^ (s * ((m + 1) / 2)) - 2 ^ s : ℕ) : ℝ) < (μ : ℝ) * ((δ : ℝ) + 1) := by
        exact_mod_cast hlt_num
      linarith
    by_cases hδ2 : 2 ≤ δ
    · have hd_ge : δ + 2 ≤ (C₁ : Set (Fin n → F)).hammingMinDist := by
        rw [← hdist_eq]; exact hdist_plotkin.1 hδ2
      have hd_geR : (δ : ℝ) + 2 ≤ ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
        exact_mod_cast hd_ge
      linarith
    · have hδ1 : δ ≤ 1 := by omega
      have hd_ge : 2 ≤ (C₁ : Set (Fin n → F)).hammingMinDist := by
        rw [← hdist_eq]; exact hdist_plotkin.2 hδ1
      have hd_geR : (2 : ℝ) ≤ ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
        exact_mod_cast hd_ge
      have hδ1R : (δ : ℝ) + 1 ≤ 2 := by exact_mod_cast (by omega : δ + 1 ≤ 2)
      linarith
  have hsqrt := real_sqrt_euclidean_bound hs hm_odd hμ_pos hdist_real_rhs
  dsimp only at hsqrt
  rw [hn_eq] at hsqrt
  refine ⟨C₁, hC₁_cyc, hC₁_sd, hC₁_dim, ⟨g₁, g₂, ?_, rfl⟩, haut_cyc, haut_prod, hdist_nat, hsqrt⟩
  simpa only [hn_div2] using hg1g2_dvd

/-- **Corollary 4.1** (`main.tex:144`):
the specialization $\mu = 1$ of Theorem 4.1, producing Euclidean self-dual repeated-root cyclic
codes of length $n = 2(2^{sm} - 1)$ over ${\bf F}_{2^s}$ with minimum distance at least
$\sqrt{2^{s-1} n} - 2^s$. -/
theorem corollary_4_1 (F : Type*) [Field F] [Fintype F] [DecidableEq F] {s m : ℕ}
    (hs : 1 ≤ s) (hF_card : Fintype.card F = 2 ^ s) (hm_odd : Odd m) (hm_ge3 : 3 ≤ m) :
    let n := 2 * (2 ^ (s * m) - 1)
    ∃ C₁ : LinearCode F (Fin n),
      IsCyclicCode C₁ ∧ C₁.IsSelfDual ∧ Module.finrank F C₁ = n / 2 ∧
      (∃ g₁ g₂ : F[X], g₁ * g₂ ∣ X ^ (n / 2) - 1 ∧ C₁ = cyclicCodeOfGenPoly n (g₁ ^ 2 * g₂)) ∧
      (∃ φ : Multiplicative (ZMod n) →* permutationAut C₁, Function.Injective φ) ∧
      (∃ ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod (n / 2)) →* permutationAut C₁,
        Function.Injective ψ) ∧
      Real.sqrt (2 ^ (s - 1) * (n : ℝ)) - (2 ^ s : ℝ) ≤
        ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
  have h41 := theorem_4_1 F hs hF_card hm_odd hm_ge3 (one_dvd _) one_pos
  dsimp only at h41
  have hdiv1 : (2 ^ (s * m) - 1) / 1 = 2 ^ (s * m) - 1 := Nat.div_one _
  rw [hdiv1] at h41
  simp only [Nat.cast_one, div_one] at h41
  obtain ⟨C₁, hcyc, hsd, hdim, hgen, haut1, haut2, _, hsqrt⟩ := h41
  exact ⟨C₁, hcyc, hsd, hdim, hgen, haut1, haut2, hsqrt⟩

/-- **Theorem 4.2** (`main.tex:149`):
for $s \ge 1$, $m \ge 3$, $\mu \mid 2^{2sm} - 1$, and $n = 2(2^{2sm} - 1)/\mu$, over any finite
field $F$ of cardinality $2^{2s}$, there exists a Hermitian self-dual repeated-root cyclic code
${\bf C}_1 \subseteq F^n$ of dimension $n/2$ generated by $g_1^2 g_2$ with
$g_1 g_2 \mid X^{n/2} - 1$, containing $\mathbb{Z}_n$ and $\mathbb{Z}_2 \times \mathbb{Z}_{n/2}$
in its permutation automorphism group, and satisfying $d({\bf C}_1) \ge \sqrt{n / (2\mu)}$. -/
theorem theorem_4_2 (F : Type*) [Field F] [Finite F] [DecidableEq F] {s m μ : ℕ}
    (hs : 1 ≤ s) (hq : Nat.card F = (2 ^ s) ^ 2) (hm_ge3 : 3 ≤ m)
    (hμ_dvd : μ ∣ 2 ^ (2 * s * m) - 1) (hμ_pos : 0 < μ) :
    let n := 2 * ((2 ^ (2 * s * m) - 1) / μ)
    ∃ C₁ : LinearCode F (Fin n),
      IsCyclicCode C₁ ∧ C₁.IsHermitianSelfDual (2 ^ s) hq ∧ Module.finrank F C₁ = n / 2 ∧
      (∃ g₁ g₂ : F[X], g₁ * g₂ ∣ X ^ (n / 2) - 1 ∧ C₁ = cyclicCodeOfGenPoly n (g₁ ^ 2 * g₂)) ∧
      (∃ φ : Multiplicative (ZMod n) →* permutationAut C₁, Function.Injective φ) ∧
      (∃ ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod (n / 2)) →* permutationAut C₁,
        Function.Injective ψ) ∧
      ((2 ^ (s * m) - 1) / μ : ℕ) ≤ (C₁ : Set (Fin n → F)).hammingMinDist ∧
      Real.sqrt ((n : ℝ) / (2 * (μ : ℝ))) ≤
        ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
  dsimp only
  have hpow1 : 2 ^ (2 * s * m) = (2 ^ s) ^ (2 * m) := by rw [← pow_mul]; congr 1; ring
  have hpow2 : 2 ^ (s * m) = (2 ^ s) ^ m := pow_mul 2 s m
  rw [hpow1, hpow2]
  set q := 2 ^ s
  set n₀ := (q ^ (2 * m) - 1) / μ
  set n := 2 * n₀
  have hq2m_pow : q ^ (2 * m) = 2 ^ (2 * s * m) := by
    dsimp [q]; rw [← pow_mul, show s * (2 * m) = 2 * s * m by ring]
  have hqm_pow : q ^ m = 2 ^ (s * m) := by dsimp [q]; rw [← pow_mul]
  have hn_eq : 2 * ((2 ^ (2 * s * m) - 1) / μ) = n := by dsimp [n, n₀]; rw [hq2m_pow]
  have hn_div2 : n / 2 = n₀ := Nat.mul_div_right n₀ (by decide)
  have hq_gt1 : 1 < q := Nat.one_lt_pow (by omega) (by decide)
  have hq_even : Even q := Nat.even_pow.mpr ⟨even_two, by omega⟩
  have hm_pos : 0 < m := by omega
  have hμ_dvd' : μ ∣ q ^ (2 * m) - 1 := hq2m_pow ▸ hμ_dvd
  have hq2m_gt : 1 < q ^ (2 * m) := Nat.one_lt_pow (by omega) hq_gt1
  have hn₀_pos : 0 < n₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hμ_dvd') hμ_pos
  have _ : NeZero n₀ := ⟨hn₀_pos.ne'⟩
  have _ : NeZero n := ⟨by dsimp [n]; omega⟩
  have hμn₀ : μ * n₀ = q ^ (2 * m) - 1 := Nat.mul_div_cancel' hμ_dvd'
  have hn₀_odd : Odd n₀ := by
    have hq2m_odd : Odd (q ^ (2 * m) - 1) := by
      have hq2m_even : Even (q ^ (2 * m)) := Nat.even_pow.mpr ⟨hq_even, by omega⟩
      obtain ⟨k, hk⟩ := hq2m_even
      exact ⟨k - 1, by omega⟩
    rw [← hμn₀] at hq2m_odd
    exact (Nat.odd_mul.mp hq2m_odd).2
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = q ^ 2 := by rw [← Nat.card_eq_fintype_card, hq]
  have hcop_q : q.Coprime n₀ := by
    have hcop_full : q.Coprime (q ^ (2 * m) - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      refine Nat.dvd_antisymm ?_ (one_dvd _)
      have hg1 : Nat.gcd q (q ^ (2 * m) - 1) ∣ q ^ (2 * m) - (q ^ (2 * m) - 1) :=
        Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self _ (by omega)))
          (Nat.gcd_dvd_right _ _)
      have hdiff : q ^ (2 * m) - (q ^ (2 * m) - 1) = 1 := by omega
      rwa [hdiff] at hg1
    exact hcop_full.coprime_dvd_right ⟨μ, by simpa [mul_comm] using hμn₀.symm⟩
  have hcop : (Fintype.card F).Coprime n₀ := by
    rw [hcardF]
    exact hcop_q.pow_left 2
  have hchar2 : CharP F 2 := charP_two_of_card_eq_two_pow
    (by rw [hcardF, show q ^ 2 = 2 ^ (2 * s) by dsimp [q]; rw [← pow_mul]; ring_nf])
  let E := (Polynomial.X ^ n₀ - 1 : F[X]).SplittingField
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_splittingField F hcop
  change IsPrimitiveRoot (α : E) n₀ at hα
  set δ := (q ^ m - 1) / μ
  set T := bchDefiningSet n₀ (q ^ 2) δ
  set g₁ := genPolyOfDefiningSet F α T
  set C := cyclicCodeOfGenPoly n₀ g₁
  have h33 := theorem_3_3 F hq hm_pos hμ_dvd' hμ_pos hα
  dsimp only at h33
  have h21 := theorem_2_1_hermitian hq (C := C) h33.1
  have hT_closed : IsCyclotomicClosed n₀ (Fintype.card F) T :=
    hcardF ▸ isCyclotomicClosed_bchDefiningSet (hcardF ▸ hcop) δ
  have hg₁_dvd : g₁ ∣ Polynomial.X ^ n₀ - 1 :=
    genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hT_closed
  have hdual_defset :
      C.hermitianDual q hq =
        cyclicCodeOfGenPoly n₀ (genPolyOfDefiningSet F α (negMulDefiningSet n₀ q Tᶜ)) :=
    hermitianDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet F hq (hcardF ▸ hcop) hα
      (hcardF ▸ hT_closed)
  have hg₁_dvd_dual : g₁ ∣ genPolyOfDefiningSet F α (negMulDefiningSet n₀ q Tᶜ) := by
    have hT_dual : IsCyclotomicClosed n₀ (Fintype.card F) (negMulDefiningSet n₀ q Tᶜ) :=
      (hT_closed.compl hcop).negMulDefiningSet q
    have hsub : T ⊆ negMulDefiningSet n₀ q Tᶜ := by
      have hdisj : Disjoint T (negMulDefiningSet n₀ q T) :=
        (isHermitianDualContaining_cyclicCodeOfGenPoly_genPolyOfDefiningSet_iff F hq
          (hcardF ▸ hcop) hα (hcardF ▸ hT_closed)).mp h33.1
      have hu : IsUnit (-(q : ZMod n₀)) := ((ZMod.isUnit_iff_coprime q n₀).mpr hcop_q).neg
      have h1 : (hu.unit : ZMod n₀) * (hu.unit⁻¹ : (ZMod n₀)ˣ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      intro x hxT
      rw [mem_negMulDefiningSet_iff]
      refine ⟨(hu.unit⁻¹ : (ZMod n₀)ˣ) * x, ?_, ?_⟩
      · rw [Finset.mem_compl]
        intro hyT
        apply Finset.disjoint_left.mp hdisj hxT
        refine mem_negMulDefiningSet_iff.mpr ⟨_, hyT, ?_⟩
        exact (congrArg (· * ((hu.unit⁻¹ : (ZMod n₀)ˣ) * x)) hu.unit_spec).symm.trans
          (by rw [← mul_assoc, h1, one_mul])
      · exact (congrArg (· * ((hu.unit⁻¹ : (ZMod n₀)ˣ) * x)) hu.unit_spec).symm.trans
          (by rw [← mul_assoc, h1, one_mul])
    rw [← Polynomial.map_dvd_map (algebraMap F E) (algebraMap F E).injective
        (genPolyOfDefiningSet_monic F α T),
      map_genPolyOfDefiningSet_eq_prod F hcop hα hT_closed,
      map_genPolyOfDefiningSet_eq_prod F hcop hα hT_dual]
    exact Finset.prod_dvd_prod_of_subset T (negMulDefiningSet n₀ q Tᶜ) _ hsub
  obtain ⟨g₂, hg₂_eq⟩ := hg₁_dvd_dual
  have hdual_g1g2 : C.hermitianDual q hq = cyclicCodeOfGenPoly n₀ (g₁ * g₂) := by
    rw [hdual_defset, hg₂_eq]
  have hg1g2_dvd : g₁ * g₂ ∣ Polynomial.X ^ n₀ - 1 := by
    rw [← hg₂_eq]
    exact genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα
      ((hT_closed.compl hcop).negMulDefiningSet q)
  let C₁ := cyclicCodeOfGenPoly n (g₁ ^ 2 * g₂)
  have hpeq : IsPermutationEquivalent (plotkinCode C (C.hermitianDual q hq)) C₁ := by
    change IsPermutationEquivalent (plotkinCode C (C.hermitianDual q hq)) (cyclicCodeOfGenPoly n _)
    rw [hdual_g1g2]
    exact vanLint_isPermutationEquivalent hn₀_odd hg1g2_dvd
  have hC₁_cyc : IsCyclicCode C₁ :=
    isCyclicCode_cyclicCodeOfGenPoly (sq_mul_dvd_X_pow_two_mul_sub_one hg1g2_dvd)
  have hC₁_sd : C₁.IsHermitianSelfDual q hq :=
    isHermitianSelfDual_of_isPermutationEquivalent hq hpeq h21.1
  have hC₁_dim : Module.finrank F C₁ = n / 2 := by
    rw [← hpeq.finrank_eq, h21.2.1, hn_div2]
  have hC_cyc : IsCyclicCode C := isCyclicCode_cyclicCodeOfGenPoly hg₁_dvd
  have hCdual_cyc : IsCyclicCode (C.hermitianDual q hq) := by
    rw [hdual_g1g2]
    exact isCyclicCode_cyclicCodeOfGenPoly hg1g2_dvd
  have haut_prod :
      ∃ ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod (n / 2)) →* permutationAut C₁,
        Function.Injective ψ := by
    rw [hn_div2]
    exact exists_injective_hom_of_isPermutationEquivalent hpeq
      ⟨plotkinAutSubgroupHom hC_cyc hCdual_cyc h33.1.hermitianDual_le,
        injective_plotkinAutSubgroupHom hC_cyc hCdual_cyc h33.1.hermitianDual_le⟩
  have haut_cyc : ∃ φ : Multiplicative (ZMod n) →* permutationAut C₁, Function.Injective φ :=
    ⟨cyclicCode_cyclicSubgroupHom hC₁_cyc, injective_cyclicCode_cyclicSubgroupHom hC₁_cyc⟩
  have hdist_plotkin :
      (2 ≤ δ → δ + 2 ≤ (plotkinCode C (C.hermitianDual q hq) : Set (Fin n → F)).hammingMinDist) ∧
      (δ ≤ 1 → 2 ≤ (plotkinCode C (C.hermitianDual q hq) : Set (Fin n → F)).hammingMinDist) := by
    constructor
    · intro hδ2
      have hdual_2 : δ + 2 ≤ (C.hermitianDual q hq : Set (Fin n₀ → F)).hammingMinDist :=
        h33.2.2 hδ2
      have hC : δ ≤ (C : Set (Fin n₀ → F)).hammingMinDist := h33.2.1
      have h2C : δ + 2 ≤ 2 * (C : Set (Fin n₀ → F)).hammingMinDist := by omega
      exact (le_min hdual_2 h2C).trans h21.2.2
    · intro hδ1
      have hT_empty : T = ∅ := by
        ext x
        simp only [T, mem_bchDefiningSet_iff, Finset.mem_Ico, Finset.notMem_empty, iff_false,
          not_exists, not_and]
        intro i hi
        omega
      have hg₁_one : g₁ = 1 := by
        dsimp only [g₁]
        rw [hT_empty, genPolyOfDefiningSet_def]
        exact Finset.prod_eq_one fun C hC ↦ absurd C.2 (by simp)
      have hC_top : C = ⊤ := by
        dsimp only [C]
        rw [hg₁_one, cyclicCodeOfGenPoly_one]
      have hCdual_bot : C.hermitianDual q hq = ⊥ := by
        rw [hC_top, Submodule.hermitianDual_top hq]
      rw [hCdual_bot, hC_top]
      exact two_le_hammingMinDist_plotkinCode_top_bot
  have hdist_eq :
      (plotkinCode C (C.hermitianDual q hq) : Set (Fin n → F)).hammingMinDist =
        (C₁ : Set (Fin n → F)).hammingMinDist := hpeq.hammingMinDist_eq
  have hdist_nat : δ ≤ (C₁ : Set (Fin n → F)).hammingMinDist := by
    rw [← hdist_eq]
    by_cases hδ2 : 2 ≤ δ
    · exact (le_add_right le_rfl).trans (hdist_plotkin.1 hδ2)
    · have hδ1 : δ ≤ 1 := by omega
      rcases eq_or_ne δ 0 with hδ0 | hδne0
      · rw [hδ0]; exact Nat.zero_le _
      · exact (show δ ≤ 2 by omega).trans (hdist_plotkin.2 hδ1)
  have hdist_real_rhs :
      (2 ^ (s * m) : ℝ) / (μ : ℝ) ≤ ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
    have hμ_posR : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ_pos
    have hμ_ge1R : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ_pos
    by_cases hδ2 : 2 ≤ δ
    · have hlt_num : 2 ^ (s * m) - 1 < μ * (δ + 1) := by
        have hdm := Nat.div_add_mod (2 ^ (s * m) - 1) μ
        have hmod := Nat.mod_lt (2 ^ (s * m) - 1) hμ_pos
        have hδ_eq : (2 ^ (s * m) - 1) / μ = δ := by dsimp [δ]; rw [hqm_pow]
        rw [hδ_eq] at hdm
        nlinarith
      have hdiv_real : ((2 ^ (s * m) - 1 : ℕ) : ℝ) / (μ : ℝ) < (δ : ℝ) + 1 := by
        rw [div_lt_iff₀ hμ_posR]
        have hltR : ((2 ^ (s * m) - 1 : ℕ) : ℝ) < (μ : ℝ) * ((δ : ℝ) + 1) := by
          exact_mod_cast hlt_num
        linarith
      have hsub1 : ((2 ^ (s * m) - 1 : ℕ) : ℝ) = (2 ^ (s * m) : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
      rw [hsub1] at hdiv_real
      have h1_div : (1 : ℝ) / (μ : ℝ) ≤ 1 := div_le_one_of_le₀ hμ_ge1R hμ_posR.le
      have hfull_lt : (2 ^ (s * m) : ℝ) / (μ : ℝ) < (δ : ℝ) + 2 := by
        calc (2 ^ (s * m) : ℝ) / (μ : ℝ) =
              ((2 ^ (s * m) : ℝ) - 1) / (μ : ℝ) + 1 / (μ : ℝ) := by ring
          _ < ((δ : ℝ) + 1) + 1 := add_lt_add_of_lt_of_le hdiv_real h1_div
          _ = (δ : ℝ) + 2 := by ring
      have hd_ge : δ + 2 ≤ (C₁ : Set (Fin n → F)).hammingMinDist := by
        rw [← hdist_eq]; exact hdist_plotkin.1 hδ2
      have hd_geR : (δ : ℝ) + 2 ≤ ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
        exact_mod_cast hd_ge
      exact hfull_lt.le.trans hd_geR
    · have hδ1 : δ ≤ 1 := by omega
      have hlt_num : 2 ^ (s * m) - 1 < 2 * μ := by
        have hdm := Nat.div_add_mod (2 ^ (s * m) - 1) μ
        have hmod := Nat.mod_lt (2 ^ (s * m) - 1) hμ_pos
        have hδ_eq : (2 ^ (s * m) - 1) / μ = δ := by dsimp [δ]; rw [hqm_pow]
        rw [hδ_eq] at hdm
        nlinarith
      have hle_num : 2 ^ (s * m) ≤ 2 * μ := by
        have hpow_ge1 : 1 ≤ 2 ^ (s * m) := Nat.one_le_pow _ _ (by decide)
        omega
      have hle_divR : (2 ^ (s * m) : ℝ) / (μ : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hμ_posR]
        exact_mod_cast hle_num
      have hd_ge : 2 ≤ (C₁ : Set (Fin n → F)).hammingMinDist := by
        rw [← hdist_eq]; exact hdist_plotkin.2 hδ1
      have hd_geR : (2 : ℝ) ≤ ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
        exact_mod_cast hd_ge
      exact hle_divR.trans hd_geR
  have hsqrt := real_sqrt_hermitian_bound hμ_pos hdist_real_rhs
  dsimp only at hsqrt
  rw [hn_eq] at hsqrt
  refine ⟨C₁, hC₁_cyc, hC₁_sd, hC₁_dim, ⟨g₁, g₂, ?_, rfl⟩, haut_cyc, haut_prod, hdist_nat, hsqrt⟩
  simpa only [hn_div2] using hg1g2_dvd

/-- **Corollary 4.2** (`main.tex:152`):
the specialization $\mu = 1$ of Theorem 4.2, producing Hermitian self-dual repeated-root cyclic
codes of length $n = 2(2^{2sm} - 1)$ ($s \ge 1, m \ge 3$) over ${\bf F}_{2^{2s}}$ with minimum
distance at least $\sqrt{n / 2}$. -/
theorem corollary_4_2 (F : Type*) [Field F] [Finite F] [DecidableEq F] {s m : ℕ}
    (hs : 1 ≤ s) (hq : Nat.card F = (2 ^ s) ^ 2) (hm_ge3 : 3 ≤ m) :
    let n := 2 * (2 ^ (2 * s * m) - 1)
    ∃ C₁ : LinearCode F (Fin n),
      IsCyclicCode C₁ ∧ C₁.IsHermitianSelfDual (2 ^ s) hq ∧ Module.finrank F C₁ = n / 2 ∧
      (∃ g₁ g₂ : F[X], g₁ * g₂ ∣ X ^ (n / 2) - 1 ∧ C₁ = cyclicCodeOfGenPoly n (g₁ ^ 2 * g₂)) ∧
      (∃ φ : Multiplicative (ZMod n) →* permutationAut C₁, Function.Injective φ) ∧
      (∃ ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod (n / 2)) →* permutationAut C₁,
        Function.Injective ψ) ∧
      Real.sqrt ((n : ℝ) / 2) ≤ ((C₁ : Set (Fin n → F)).hammingMinDist : ℝ) := by
  have h42 := theorem_4_2 F hs hq hm_ge3 (one_dvd _) one_pos
  dsimp only at h42
  have hdiv1 : (2 ^ (2 * s * m) - 1) / 1 = 2 ^ (2 * s * m) - 1 := Nat.div_one _
  rw [hdiv1] at h42
  simp only [Nat.cast_one, mul_one] at h42
  obtain ⟨C₁, hcyc, hsd, hdim, hgen, haut1, haut2, _, hsqrt⟩ := h42
  exact ⟨C₁, hcyc, hsd, hdim, hgen, haut1, haut2, hsqrt⟩

private local instance instFactPrimeTwoSec4 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete non-vacuity instantiation of Corollary 4.1 over
$\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$ at $s = 2, m = 3, \mu = 1$ ($n = 126$, Euclidean
self-dual repeated-root cyclic code of dimension $63$, $d \ge \sqrt{252} - 4 > 11$). -/
theorem corollary_4_1_witness_galoisField_two_two :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
    ∃ C₁ : LinearCode (GaloisField 2 2) (Fin 126),
      IsCyclicCode C₁ ∧
      C₁.IsSelfDual ∧
      Module.finrank (GaloisField 2 2) C₁ = 63 ∧
      (∃ g₁ g₂ : (GaloisField 2 2)[X], g₁ * g₂ ∣ Polynomial.X ^ 63 - 1 ∧
        C₁ = cyclicCodeOfGenPoly 126 (g₁ ^ 2 * g₂)) ∧
      (∃ φ : Multiplicative (ZMod 126) →* permutationAut C₁, Function.Injective φ) ∧
      (∃ ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod 63) →* permutationAut C₁,
        Function.Injective ψ) ∧
      Real.sqrt (2 * (126 : ℝ)) - 4 ≤
        ((C₁ : Set (Fin 126 → GaloisField 2 2)).hammingMinDist : ℝ) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  obtain ⟨C₁, hcyc, hsd, hdim, hgen, haut1, haut2, hsqrt⟩ :=
    corollary_4_1 (GaloisField 2 2) (s := 2) (m := 3) (by decide) hcard (by decide) (by decide)
  change ∃ C₁ : LinearCode (GaloisField 2 2) (Fin 126), _
  refine ⟨C₁, hcyc, hsd, hdim, hgen, haut1, haut2, ?_⟩
  have hrad : (2 ^ (2 - 1) : ℝ) * (126 : ℝ) = 2 * (126 : ℝ) := by norm_num
  have hpow4 : (2 ^ 2 : ℝ) = 4 := by norm_num
  rw [← hrad, ← hpow4]
  exact hsqrt

/-- Concrete non-vacuity instantiation of Corollary 4.2 over
$\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$ at $s = 1, m = 3, \mu = 1$ ($n = 126$, Hermitian
self-dual repeated-root cyclic code of dimension $63$, $d \ge \sqrt{63}$). -/
theorem corollary_4_2_witness_galoisField_two_two :
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
    have hq : Nat.card (GaloisField 2 2) = (2 ^ 1) ^ 2 := by
      rw [GaloisField.card 2 2 (by decide)]
      norm_num
    ∃ C₁ : LinearCode (GaloisField 2 2) (Fin 126),
      IsCyclicCode C₁ ∧
      C₁.IsHermitianSelfDual 2 hq ∧
      Module.finrank (GaloisField 2 2) C₁ = 63 ∧
      (∃ g₁ g₂ : (GaloisField 2 2)[X], g₁ * g₂ ∣ Polynomial.X ^ 63 - 1 ∧
        C₁ = cyclicCodeOfGenPoly 126 (g₁ ^ 2 * g₂)) ∧
      (∃ φ : Multiplicative (ZMod 126) →* permutationAut C₁, Function.Injective φ) ∧
      (∃ ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod 63) →* permutationAut C₁,
        Function.Injective ψ) ∧
      Real.sqrt (126 / 2 : ℝ) ≤
        ((C₁ : Set (Fin 126 → GaloisField 2 2)).hammingMinDist : ℝ) := by
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have hq : Nat.card (GaloisField 2 2) = (2 ^ 1) ^ 2 := by
    rw [GaloisField.card 2 2 (by decide)]
    norm_num
  simpa using corollary_4_2 (GaloisField 2 2) (s := 1) (m := 3) (by decide) hq (by decide)

end MainConstructions

end Papers.arxiv_2306_14342
