/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On ideals in quantales --
   I", arXiv:2308.03069, https://arxiv.org/abs/2308.03069. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03069.Basic
public import Papers.arxiv_2308_03069.PrimeAndRadical

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Minimal

/-!
# Primary Ideals and Primary Decompositions in Integral Commutative Quantales

This module formalizes Section 2.3 (`ppd`) of Amartya Goswami,
*On ideals in quantales, I* (`arXiv:2308.03069`), establishing the foundational properties of
primary ideals and the first and second uniqueness theorems for minimal primary decompositions
in integral commutative quantales.

## Main declarations

- `IsPrimeIdeal.isPrimaryIdeal`, `IsPrimaryIdeal.isPrimeIdeal_idealRadical`: every prime ideal is
  primary, and the radical of a primary ideal is the smallest prime ideal containing it.
- `idealRadical_biInf_finset`, `idealRadical_iInf`: the radical of a finite infimum of ideals
  equals the infimum of their radicals (Lemma `plpd`).
- `isPPrimaryIdeal_biInf_finset`, `isPPrimaryIdeal_iInf`: a finite nonempty infimum of
  `P`-primary ideals is `P`-primary (Theorem `piqp`).
- `idealColon_principal_eq_top`, `isPPrimaryIdeal_idealColon_principal`,
  `idealColon_principal_eq_self`: residual `(P' : ⟨x⟩)` of a `P`-primary ideal `P'` by a
  principal ideal (Proposition `pqx`).
- `PrimaryDecomposition.exists_minimal`, `IsDecomposableIdeal.exists_minimal`: every decomposable
  ideal admits a minimal primary decomposition.
- `PrimaryDecomposition.range_idealRadical_eq`: the First Uniqueness Theorem identifying the
  associated prime radicals `{rad(P_i)}` of a minimal primary decomposition with the prime ideals
  of the form `rad((I : ⟨x⟩))`.
- `PrimaryDecomposition.exists_isIsolatedIndex_le`,
  `PrimaryDecomposition.exists_isIsolatedIndex_eq_iff_isMinimalPrimeOver`: isolated prime ideals
  belonging to `I` coincide with minimal prime ideals over `I` (Proposition `idqa` and corollary).
- `PrimaryDecomposition.mem_comp_iff_of_isIsolatedIndex`,
  `PrimaryDecomposition.coe_comp_of_isIsolatedIndex`,
  `PrimaryDecomposition.comp_eq_of_isIsolatedIndex`: characterization of isolated primary
  components and the Second Uniqueness Theorem.

## Source correspondence

- Proposition (`IQ.tex:898-907`): `IsPrimeIdeal.isPrimaryIdeal`,
  `IsPrimaryIdeal.isPrimeIdeal_idealRadical`.
- Lemma `plpd` (`IQ.tex:920-922`): `idealRadical_biInf_finset`, `idealRadical_iInf`.
- Theorem `piqp` (`IQ.tex:929-931`): `isPPrimaryIdeal_biInf_finset`, `isPPrimaryIdeal_iInf`.
- Proposition `pqx` (`IQ.tex:941-950`): `idealColon_principal_eq_top`,
  `isPPrimaryIdeal_idealColon_principal`, `idealColon_principal_eq_self`.
- Proposition (`IQ.tex:979-981`): `PrimaryDecomposition.exists_minimal`,
  `IsDecomposableIdeal.exists_minimal`.
- Theorem (`IQ.tex:992-994`): `PrimaryDecomposition.range_idealRadical_eq`.
- Proposition `idqa` (`IQ.tex:1022-1026`) and Corollary (`IQ.tex:1038-1040`):
  `PrimaryDecomposition.exists_isIsolatedIndex_le`,
  `PrimaryDecomposition.exists_isIsolatedIndex_eq_iff_isMinimalPrimeOver`.
- Lemma (`IQ.tex:1056-1059`) and Corollary (`IQ.tex:1079-1082`):
  `PrimaryDecomposition.mem_comp_iff_of_isIsolatedIndex`,
  `PrimaryDecomposition.coe_comp_of_isIsolatedIndex`,
  `PrimaryDecomposition.comp_eq_of_isIsolatedIndex`.
-/

public section

universe u

namespace Papers.arxiv_2308_03069

open scoped Quantale

section OrderIdealHelpers

variable {Q : Type*} [CompleteLattice Q]

private lemma mem_iInf_ideal_iff {ι : Sort*} {I : ι → Order.Ideal Q} {x : Q} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by
  rw [iInf, Order.Ideal.mem_sInf]
  simp

private lemma mem_biInf_ideal_iff {ι : Sort*} {p : ι → Prop} {I : ι → Order.Ideal Q} {x : Q} :
    x ∈ ⨅ (i) (_ : p i), I i ↔ ∀ i, p i → x ∈ I i := by
  rw [mem_iInf_ideal_iff]
  exact forall_congr' fun i ↦ @mem_iInf_ideal_iff Q _ (p i) (fun _ ↦ I i) x

private lemma isProper_iff_top_notMem {I : Order.Ideal Q} : I.IsProper ↔ (⊤ : Q) ∉ I := by
  rw [Order.Ideal.isProper_iff]
  constructor
  · intro hne htop
    apply hne
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ I.lower le_top htop⟩
  · intro htop heq
    apply htop
    change (⊤ : Q) ∈ (I : Set Q)
    rw [heq]
    trivial

private lemma isProper_of_le {I J : Order.Ideal Q} (hIJ : I ≤ J) (hJ : J.IsProper) :
    I.IsProper := by
  rw [isProper_iff_top_notMem] at hJ ⊢
  exact fun htop ↦ hJ (hIJ htop)

end OrderIdealHelpers

section IdealRadicalAndPrimeHelpers

variable {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] [IsIntegralQuantale Q]

/-- The radical of the top ideal `⊤` is `⊤`. -/
@[simp]
theorem idealRadical_top : idealRadical (⊤ : Order.Ideal Q) = ⊤ :=
  top_le_iff.mp (le_idealRadical ⊤)

/-- The radical of a proper ideal is proper. -/
theorem isProper_idealRadical {I : Order.Ideal Q} (hI : I.IsProper) :
    (idealRadical I).IsProper := by
  rw [isProper_iff_top_notMem] at hI ⊢
  intro htop
  rw [mem_idealRadical_iff] at htop
  rcases htop with ⟨n, _, htop⟩
  have h1 : (⊤ : Q) ^ n = ⊤ := by
    rw [← IsIntegralQuantale.one_eq_top, one_pow]
  rw [h1] at htop
  exact hI htop

omit [IsQuantale Q] [IsIntegralQuantale Q] in
private lemma mem_of_pow_mem_of_isPrimeIdeal {P : Order.Ideal Q} (hP : IsPrimeIdeal P)
    {x : Q} : ∀ {n : ℕ}, 0 < n → x ^ n ∈ P → x ∈ P
  | 0, hn, _ => (lt_irrefl 0 hn).elim
  | 1, _, hx => by simpa using hx
  | n + 2, _, hx => by
    rw [pow_succ] at hx
    rcases (isPrimeIdeal_def P).mp hP |>.2 (x ^ (n + 1)) x hx with hxn | hx1
    · exact mem_of_pow_mem_of_isPrimeIdeal hP (Nat.succ_pos n) hxn
    · exact hx1

/-- The radical of a prime ideal equals the prime ideal itself. -/
theorem IsPrimeIdeal.idealRadical_eq {P : Order.Ideal Q} (hP : IsPrimeIdeal P) :
    idealRadical P = P := by
  apply le_antisymm
  · intro x hx
    rw [mem_idealRadical_iff] at hx
    rcases hx with ⟨n, hn, hxn⟩
    exact mem_of_pow_mem_of_isPrimeIdeal hP hn hxn
  · exact le_idealRadical P

omit [IsQuantale Q] [IsIntegralQuantale Q] in
/-- Proposition (`IQ.tex:898-907`, part 1): every prime ideal in an integral commutative
quantale is primary. -/
theorem IsPrimeIdeal.isPrimaryIdeal {P : Order.Ideal Q} (hP : IsPrimeIdeal P) :
    IsPrimaryIdeal P := by
  rw [isPrimeIdeal_def] at hP
  rw [isPrimaryIdeal_def]
  refine ⟨hP.1, fun x y hxy ↦ ?_⟩
  rcases hP.2 x y hxy with hx | hy
  · exact Or.inl hx
  · exact Or.inr ⟨1, Nat.one_pos, by simpa using hy⟩

/-- Proposition (`IQ.tex:898-907`, part 2): if `P` is a primary ideal in an integral commutative
quantale, then `idealRadical P` is the smallest prime ideal containing `P`. -/
theorem IsPrimaryIdeal.isPrimeIdeal_idealRadical {P : Order.Ideal Q} (hP : IsPrimaryIdeal P) :
    IsPrimeIdeal (idealRadical P) ∧ P ≤ idealRadical P ∧
      ∀ Q' : Order.Ideal Q, IsPrimeIdeal Q' → P ≤ Q' → idealRadical P ≤ Q' := by
  rw [isPrimaryIdeal_def] at hP
  refine ⟨(isPrimeIdeal_def _).mpr ⟨isProper_idealRadical hP.1, fun x y hxy ↦ ?_⟩,
    le_idealRadical P, ?_⟩
  · rw [mem_idealRadical_iff] at hxy
    rcases hxy with ⟨n, hn, hpow⟩
    rw [mul_pow] at hpow
    rcases hP.2 (x ^ n) (y ^ n) hpow with hx | ⟨m, hm, hy⟩
    · left
      rw [mem_idealRadical_iff]
      exact ⟨n, hn, hx⟩
    · right
      rw [mem_idealRadical_iff]
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      rwa [pow_mul]
  · intro Q' hQ' hPQ'
    rw [← hQ'.idealRadical_eq]
    exact idealRadical_mono hPQ'

/-- Every primary ideal `P` is `idealRadical P`-primary. -/
theorem IsPrimaryIdeal.isPPrimaryIdeal {P : Order.Ideal Q} (hP : IsPrimaryIdeal P) :
    IsPPrimaryIdeal (idealRadical P) P :=
  (isPPrimaryIdeal_def _ _).mpr ⟨hP, rfl⟩

/-- Lemma `plpd` (`IQ.tex:920-922`, `Finset` form): the radical of a finite infimum of ideals
equals the infimum of their radicals. -/
theorem idealRadical_biInf_finset {ι : Type*} (s : Finset ι) (I : ι → Order.Ideal Q) :
    idealRadical (⨅ i ∈ s, I i) = ⨅ i ∈ s, idealRadical (I i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · apply le_antisymm
    · refine le_iInf₂ fun i hi ↦ idealRadical_mono ?_
      exact iInf₂_le i hi
    · intro x hx
      rw [mem_biInf_ideal_iff] at hx
      have hx' : ∀ i ∈ s, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ I i := by
        intro i hi
        simpa [mem_idealRadical_iff] using hx i hi
      choose m hm_pos hm_mem using hx'
      let M : ℕ := s.sup (fun i ↦ if hi : i ∈ s then m i hi else 0)
      obtain ⟨i₀, hi₀⟩ := hs
      have hM_pos : 0 < M := by
        have hle : m i₀ hi₀ ≤ M := by
          have := Finset.le_sup (f := fun i ↦ if hi : i ∈ s then m i hi else 0) hi₀
          simpa [hi₀] using this
        exact lt_of_lt_of_le (hm_pos i₀ hi₀) hle
      rw [mem_idealRadical_iff]
      refine ⟨M, hM_pos, ?_⟩
      rw [mem_biInf_ideal_iff]
      intro i hi
      have hle : m i hi ≤ M := by
        have := Finset.le_sup (f := fun j ↦ if hj : j ∈ s then m j hj else 0) hi
        simpa [hi] using this
      exact (I i).lower (pow_anti hle) (hm_mem i hi)

/-- Lemma `plpd` (`IQ.tex:920-922`, finite-index form): the radical of a finite indexed infimum
of ideals equals the infimum of their radicals. -/
theorem idealRadical_iInf {ι : Type*} [Finite ι] (I : ι → Order.Ideal Q) :
    idealRadical (⨅ i, I i) = ⨅ i, idealRadical (I i) := by
  cases nonempty_fintype ι
  have huniv : (⨅ i ∈ (Finset.univ : Finset ι), I i) = ⨅ i, I i := by simp
  have huniv_rad :
      (⨅ i ∈ (Finset.univ : Finset ι), idealRadical (I i)) = ⨅ i, idealRadical (I i) := by simp
  rw [← huniv, idealRadical_biInf_finset, huniv_rad]

/-- Theorem `piqp` (`IQ.tex:929-931`, `Finset` form): a nonempty finite infimum of `P`-primary
ideals is `P`-primary. -/
theorem isPPrimaryIdeal_biInf_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {P : Order.Ideal Q} {P_fam : ι → Order.Ideal Q}
    (h : ∀ i ∈ s, IsPPrimaryIdeal P (P_fam i)) :
    IsPPrimaryIdeal P (⨅ i ∈ s, P_fam i) := by
  have hrad : idealRadical (⨅ i ∈ s, P_fam i) = P := by
    rw [idealRadical_biInf_finset]
    apply le_antisymm
    · obtain ⟨i₀, hi₀⟩ := hs
      exact (iInf₂_le i₀ hi₀).trans_eq ((isPPrimaryIdeal_def _ _).mp (h i₀ hi₀)).2
    · refine le_iInf₂ fun i hi ↦ ?_
      rw [((isPPrimaryIdeal_def _ _).mp (h i hi)).2]
  rw [isPPrimaryIdeal_def, isPrimaryIdeal_def]
  refine ⟨⟨?_, fun x y hxy ↦ ?_⟩, hrad⟩
  · obtain ⟨i₀, hi₀⟩ := hs
    have hi₀_prim := ((isPrimaryIdeal_def _).mp ((isPPrimaryIdeal_def _ _).mp (h i₀ hi₀)).1).1
    exact isProper_of_le (iInf₂_le i₀ hi₀) hi₀_prim
  · by_cases hx : ∀ i ∈ s, x ∈ P_fam i
    · left
      rw [mem_biInf_ideal_iff]
      exact hx
    · push Not at hx
      obtain ⟨j, hj, hxj⟩ := hx
      rw [mem_biInf_ideal_iff] at hxy
      have hj_pprim := (isPPrimaryIdeal_def _ _).mp (h j hj)
      have hj_prim := (isPrimaryIdeal_def _).mp hj_pprim.1
      rcases hj_prim.2 x y (hxy j hj) with hxj' | ⟨m, hm, hym⟩
      · exact (hxj hxj').elim
      · have hyP : y ∈ P := by
          rw [← hj_pprim.2, mem_idealRadical_iff]
          exact ⟨m, hm, hym⟩
        rw [← hrad, mem_idealRadical_iff] at hyP
        exact Or.inr hyP

/-- Theorem `piqp` (`IQ.tex:929-931`, finite-index form): a finite nonempty infimum of
`P`-primary ideals is `P`-primary. -/
theorem isPPrimaryIdeal_iInf {ι : Type*} [Finite ι] [Nonempty ι]
    {P : Order.Ideal Q} {P_fam : ι → Order.Ideal Q}
    (h : ∀ i : ι, IsPPrimaryIdeal P (P_fam i)) :
    IsPPrimaryIdeal P (⨅ i, P_fam i) := by
  cases nonempty_fintype ι
  have huniv : (⨅ i ∈ (Finset.univ : Finset ι), P_fam i) = ⨅ i, P_fam i := by simp
  rw [← huniv]
  exact isPPrimaryIdeal_biInf_finset (s := Finset.univ) Finset.univ_nonempty fun i _ ↦ h i

omit [IsIntegralQuantale Q] in
private lemma mem_idealColon_principal_iff {I : Order.Ideal Q} {x y : Q} :
    y ∈ idealColon I (Order.Ideal.principal x) ↔ x * y ∈ I := by
  rw [mem_idealColon_iff]
  constructor
  · intro h
    rw [mul_comm]
    exact h x Order.Ideal.mem_principal_self
  · intro h j hj
    rw [Order.Ideal.mem_principal] at hj
    have hmul : y * j ≤ x * y := by
      rw [mul_comm y j]
      exact mul_mono_left hj y
    exact I.lower hmul h

private lemma le_idealColon_principal (I : Order.Ideal Q) (x : Q) :
    I ≤ idealColon I (Order.Ideal.principal x) := by
  intro y hy
  rw [mem_idealColon_principal_iff]
  exact I.lower (mul_le_right x y) hy

/-- Proposition `pqx` (`IQ.tex:941-950`, part 1): if `x ∈ P'`, then the residual
`idealColon P' (Order.Ideal.principal x)` equals `⊤`. -/
theorem idealColon_principal_eq_top {P' : Order.Ideal Q} {x : Q} (hx : x ∈ P') :
    idealColon P' (Order.Ideal.principal x) = ⊤ := by
  ext y
  simp only [SetLike.mem_coe]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [mem_idealColon_principal_iff]
  exact P'.lower (mul_le_left x y) hx

/-- Proposition `pqx` (`IQ.tex:941-950`, part 2): if `P'` is `P`-primary and `x ∉ P'`, then
`idealColon P' (Order.Ideal.principal x)` is also `P`-primary. -/
theorem isPPrimaryIdeal_idealColon_principal {P P' : Order.Ideal Q}
    (hPP' : IsPPrimaryIdeal P P') {x : Q} (hx : x ∉ P') :
    IsPPrimaryIdeal P (idealColon P' (Order.Ideal.principal x)) := by
  rw [isPPrimaryIdeal_def] at hPP'
  have hP'_prim := (isPrimaryIdeal_def _).mp hPP'.1
  set C := idealColon P' (Order.Ideal.principal x)
  have hP'C : P' ≤ C := le_idealColon_principal P' x
  have hCP : C ≤ P := by
    intro y hy
    rw [mem_idealColon_principal_iff] at hy
    rcases hP'_prim.2 x y hy with hx' | ⟨n, hn, hyn⟩
    · exact (hx hx').elim
    · rw [← hPP'.2, mem_idealRadical_iff]
      exact ⟨n, hn, hyn⟩
  have hradC : idealRadical C = P := by
    apply le_antisymm
    · calc
        idealRadical C ≤ idealRadical P := idealRadical_mono hCP
        _ = idealRadical (idealRadical P') := by rw [hPP'.2]
        _ = P := by rw [idealRadical_idem, hPP'.2]
    · rw [← hPP'.2]
      exact idealRadical_mono hP'C
  rw [isPPrimaryIdeal_def, isPrimaryIdeal_def]
  refine ⟨⟨?_, fun a b hab ↦ ?_⟩, hradC⟩
  · rw [isProper_iff_top_notMem]
    intro htop
    rw [mem_idealColon_principal_iff, ← IsIntegralQuantale.one_eq_top, mul_one] at htop
    exact hx htop
  · rw [mem_idealColon_principal_iff] at hab
    have hab' : (a * x) * b ∈ P' := by
      have heq : (a * x) * b = x * (a * b) := by ac_rfl
      rwa [heq]
    rcases hP'_prim.2 (a * x) b hab' with hax | ⟨k, hk, hbk⟩
    · left
      rw [mem_idealColon_principal_iff, mul_comm]
      exact hax
    · exact Or.inr ⟨k, hk, hP'C hbk⟩

/-- Proposition `pqx` (`IQ.tex:941-950`, part 3): if `P'` is `P`-primary and `x ∉ P`, then
`idealColon P' (Order.Ideal.principal x) = P'`. -/
theorem idealColon_principal_eq_self {P P' : Order.Ideal Q}
    (hPP' : IsPPrimaryIdeal P P') {x : Q} (hx : x ∉ P) :
    idealColon P' (Order.Ideal.principal x) = P' := by
  rw [isPPrimaryIdeal_def] at hPP'
  have hP'_prim := (isPrimaryIdeal_def _).mp hPP'.1
  apply le_antisymm
  · intro y hy
    rw [mem_idealColon_principal_iff, mul_comm] at hy
    rcases hP'_prim.2 y x hy with hyP' | ⟨n, hn, hxn⟩
    · exact hyP'
    · exfalso
      apply hx
      rw [← hPP'.2, mem_idealRadical_iff]
      exact ⟨n, hn, hxn⟩
  · exact le_idealColon_principal P' x

omit [IsIntegralQuantale Q] in
private lemma idealColon_iInf {ι : Type*} (I : ι → Order.Ideal Q) (J : Order.Ideal Q) :
    idealColon (⨅ i, I i) J = ⨅ i, idealColon (I i) J := by
  ext x
  simp only [SetLike.mem_coe, mem_idealColon_iff, mem_iInf_ideal_iff]
  exact ⟨fun h i j hj ↦ h j hj i, fun h j hj i ↦ h i j hj⟩

private lemma exists_le_of_biInf_le_of_isPrimeIdeal {ι : Type*} {P : Order.Ideal Q}
    (hP : IsPrimeIdeal P) (s : Finset ι) (J : ι → Order.Ideal Q)
    (hle : ⨅ i ∈ s, J i ≤ P) : ∃ i ∈ s, J i ≤ P := by
  classical
  rw [isPrimeIdeal_def] at hP
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    have htop : (⊤ : Order.Ideal Q) ≤ P := by simpa using hle
    exact (isProper_iff_top_notMem.mp hP.1) (htop trivial)
  | @insert a s ha ih =>
    rw [Finset.iInf_insert] at hle
    by_cases haP : J a ≤ P
    · exact ⟨a, Finset.mem_insert_self a s, haP⟩
    · obtain ⟨x, hxJa, hxP⟩ := IsConcreteLE.not_le_iff_exists.mp haP
      have hsP : ⨅ i ∈ s, J i ≤ P := by
        intro y hy
        have hxyJa : x * y ∈ J a := (J a).lower (mul_le_left x y) hxJa
        have hxys : x * y ∈ ⨅ i ∈ s, J i :=
          (⨅ i ∈ s, J i).lower (mul_le_right x y) hy
        have hxyP : x * y ∈ P := hle (Order.Ideal.mem_inf.mpr ⟨hxyJa, hxys⟩)
        rcases hP.2 x y hxyP with hxP' | hyP
        · exact (hxP hxP').elim
        · exact hyP
      obtain ⟨i, his, hiP⟩ := ih hsP
      exact ⟨i, Finset.mem_insert_of_mem his, hiP⟩

private lemma exists_eq_of_biInf_eq_of_isPrimeIdeal {ι : Type*} {P : Order.Ideal Q}
    (hP : IsPrimeIdeal P) (s : Finset ι) (J : ι → Order.Ideal Q)
    (heq : ⨅ i ∈ s, J i = P) : ∃ i ∈ s, J i = P := by
  obtain ⟨i, his, hiP⟩ := exists_le_of_biInf_le_of_isPrimeIdeal hP s J heq.le
  refine ⟨i, his, le_antisymm hiP ?_⟩
  rw [← heq]
  exact iInf₂_le i his

end IdealRadicalAndPrimeHelpers

section PrimaryDecompositionTheorems

variable {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] [IsIntegralQuantale Q]

omit [CommMonoid Q] [IsQuantale Q] [IsIntegralQuantale Q] in
private lemma exists_minimal_biInf_subset {I : Order.Ideal Q} (f : Order.Ideal Q → Order.Ideal Q) :
    ∀ (n : ℕ) (s : Finset (Order.Ideal Q)), s.card = n → (⨅ P ∈ s, f P = I) →
      ∃ t ⊆ s, (⨅ P ∈ t, f P = I) ∧
        ∀ P ∈ t, ∀ [DecidableEq (Order.Ideal Q)], ¬ (⨅ P' ∈ t.erase P, f P' ≤ f P) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hinf
    by_cases hmin : ∀ P ∈ s, ¬ (⨅ P' ∈ s.erase P, f P' ≤ f P)
    · exact ⟨s, Finset.Subset.refl s, hinf, fun P hP _ ↦ by convert hmin P hP⟩
    · push Not at hmin
      obtain ⟨P, hPs, hred⟩ := hmin
      have hcard_lt : (s.erase P).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hPs
      have hinf_erase : ⨅ P' ∈ s.erase P, f P' = I := by
        rw [← hinf]
        conv_rhs => rw [← Finset.insert_erase hPs]
        rw [Finset.iInf_insert]
        exact (inf_of_le_right hred).symm
      obtain ⟨t, hts, ht_inf, ht_min⟩ := ih (s.erase P).card hcard_lt (s.erase P) rfl hinf_erase
      exact ⟨t, hts.trans (Finset.erase_subset P s), ht_inf, ht_min⟩

/-- Proposition (`IQ.tex:979-981`): any primary decomposition of an ideal `I` may be replaced by a
minimal primary decomposition of `I`. -/
theorem PrimaryDecomposition.exists_minimal {I : Order.Ideal Q} (d : PrimaryDecomposition I) :
    ∃ d' : PrimaryDecomposition I, d'.IsMinimal := by
  classical
  let rad : d.ι → Order.Ideal Q := fun i ↦ idealRadical (d.comp i)
  let R : Finset (Order.Ideal Q) := Finset.univ.image rad
  let fiber : Order.Ideal Q → Finset d.ι := fun P ↦ Finset.univ.filter (fun i ↦ rad i = P)
  let comp₀ : Order.Ideal Q → Order.Ideal Q := fun P ↦ ⨅ i ∈ fiber P, d.comp i
  have hcomp₀_pprim : ∀ P ∈ R, IsPPrimaryIdeal P (comp₀ P) := by
    intro P hPR
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hPR
    have hne : (fiber P).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    refine isPPrimaryIdeal_biInf_finset hne fun i hi ↦ ?_
    exact (isPPrimaryIdeal_def _ _).mpr ⟨d.primary i, (Finset.mem_filter.mp hi).2⟩
  have hcomp₀_inf : ⨅ P ∈ R, comp₀ P = I := by
    apply le_antisymm
    · refine le_trans ?_ d.inf_eq.le
      refine le_iInf fun i ↦ ?_
      have hradR : rad i ∈ R := Finset.mem_image_of_mem rad (Finset.mem_univ i)
      have hifib : i ∈ fiber (rad i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      exact (iInf₂_le (rad i) hradR).trans (iInf₂_le i hifib)
    · refine le_iInf₂ fun P _ ↦ le_iInf₂ fun i _ ↦ ?_
      exact d.inf_eq.ge.trans (iInf_le d.comp i)
  obtain ⟨t, htR, ht_inf, ht_min⟩ := exists_minimal_biInf_subset comp₀ R.card R rfl hcomp₀_inf
  let d' : PrimaryDecomposition I :=
    { ι := {P : Order.Ideal Q // P ∈ t}
      comp := fun p ↦ comp₀ p.1
      primary := fun p ↦ ((isPPrimaryIdeal_def _ _).mp (hcomp₀_pprim p.1 (htR p.2))).1
      inf_eq := by
        rw [iInf_subtype]
        exact ht_inf }
  refine ⟨d', (PrimaryDecomposition.isMinimal_def d').mpr ⟨?_, ?_⟩⟩
  · intro p q hpq
    dsimp only at hpq
    have hp : idealRadical (d'.comp p) = p.1 :=
      ((isPPrimaryIdeal_def _ _).mp (hcomp₀_pprim p.1 (htR p.2))).2
    have hq : idealRadical (d'.comp q) = q.1 :=
      ((isPPrimaryIdeal_def _ _).mp (hcomp₀_pprim q.1 (htR q.2))).2
    rw [hp, hq] at hpq
    exact Subtype.ext hpq
  · intro p hle
    apply ht_min p.1 p.2
    refine le_trans ?_ hle
    refine le_iInf fun q ↦ le_iInf fun hq ↦ ?_
    exact iInf₂_le q.1 (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hq, q.2⟩)

/-- Proposition (`IQ.tex:979-981`): every decomposable ideal admits a minimal primary
decomposition. -/
theorem IsDecomposableIdeal.exists_minimal {I : Order.Ideal Q} (hI : IsDecomposableIdeal I) :
    ∃ d : PrimaryDecomposition I, d.IsMinimal := by
  obtain ⟨d⟩ := (isDecomposableIdeal_def I).mp hI
  exact d.exists_minimal

/-- First Uniqueness Theorem (`IQ.tex:992-994`): for any minimal primary decomposition
`I = ⨅ i, d.comp i`, the set of prime radicals `{idealRadical (d.comp i) | i : d.ι}` equals
the set of prime ideals of the form `idealRadical (idealColon I (Order.Ideal.principal x))`. -/
theorem PrimaryDecomposition.range_idealRadical_eq {I : Order.Ideal Q}
    {d : PrimaryDecomposition I} (hd : d.IsMinimal) :
    Set.range (fun i : d.ι ↦ idealRadical (d.comp i)) =
      {P : Order.Ideal Q | IsPrimeIdeal P ∧
        ∃ x : Q, P = idealRadical (idealColon I (Order.Ideal.principal x))} := by
  classical
  have hd' := (PrimaryDecomposition.isMinimal_def d).mp hd
  ext P
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(d.primary i).isPrimeIdeal_idealRadical.1, ?_⟩
    have hnotle : ¬ (⨅ (j : d.ι) (_ : j ≠ i), d.comp j ≤ d.comp i) := hd'.2 i
    obtain ⟨x, hx_other, hxi⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    refine ⟨x, ?_⟩
    have hcolon_eq :
        idealColon I (Order.Ideal.principal x) =
          idealColon (d.comp i) (Order.Ideal.principal x) := by
      apply le_antisymm
      · intro y hy
        rw [mem_idealColon_principal_iff] at hy ⊢
        exact (d.inf_eq.symm.le.trans (iInf_le d.comp i)) hy
      · intro y hy
        rw [mem_idealColon_principal_iff] at hy ⊢
        have hmem : x * y ∈ ⨅ j, d.comp j := mem_iInf_ideal_iff.mpr fun j ↦ by
          by_cases hji : j = i
          · rwa [hji]
          · rw [mem_biInf_ideal_iff] at hx_other
            exact (d.comp j).lower (mul_le_left x y) (hx_other j hji)
        exact d.inf_eq.le hmem
    have hcolon_rad :
        idealRadical (idealColon (d.comp i) (Order.Ideal.principal x)) =
          idealRadical (d.comp i) :=
      ((isPPrimaryIdeal_def _ _).mp
        (isPPrimaryIdeal_idealColon_principal (d.primary i).isPPrimaryIdeal hxi)).2
    rw [hcolon_eq, hcolon_rad]
  · rintro ⟨hP, x, hPx⟩
    let s : Finset d.ι := Finset.univ.filter (fun i : d.ι ↦ x ∉ d.comp i)
    have hcolon_eq :
        idealColon I (Order.Ideal.principal x) =
          ⨅ i, idealColon (d.comp i) (Order.Ideal.principal x) := by
      ext y
      simp only [SetLike.mem_coe, mem_idealColon_principal_iff, mem_iInf_ideal_iff]
      exact ⟨fun hy i ↦ (d.inf_eq.symm.le.trans (iInf_le d.comp i)) hy,
        fun hy ↦ d.inf_eq.le (mem_iInf_ideal_iff.mpr hy)⟩
    have hrad_eq :
        idealRadical (idealColon I (Order.Ideal.principal x)) =
          ⨅ i ∈ s, idealRadical (d.comp i) := by
      rw [hcolon_eq, idealRadical_iInf]
      apply le_antisymm
      · refine le_iInf₂ fun i hi ↦ ?_
        have hxi : x ∉ d.comp i := (Finset.mem_filter.mp hi).2
        have hterm :
            idealRadical (idealColon (d.comp i) (Order.Ideal.principal x)) =
              idealRadical (d.comp i) :=
          ((isPPrimaryIdeal_def _ _).mp
            (isPPrimaryIdeal_idealColon_principal (d.primary i).isPPrimaryIdeal hxi)).2
        exact (iInf_le (fun j : d.ι ↦
          idealRadical (idealColon (d.comp j) (Order.Ideal.principal x))) i).trans_eq hterm
      · refine le_iInf fun i ↦ ?_
        by_cases hxi : x ∈ d.comp i
        · rw [idealColon_principal_eq_top hxi, idealRadical_top]
          exact le_top
        · have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          have hterm :
              idealRadical (idealColon (d.comp i) (Order.Ideal.principal x)) =
                idealRadical (d.comp i) :=
            ((isPPrimaryIdeal_def _ _).mp
              (isPPrimaryIdeal_idealColon_principal (d.primary i).isPPrimaryIdeal hxi)).2
          rw [hterm]
          exact iInf₂_le i his
    obtain ⟨i, _, hiP⟩ := exists_eq_of_biInf_eq_of_isPrimeIdeal hP s
      (fun j ↦ idealRadical (d.comp j)) (hPx.trans hrad_eq).symm
    exact ⟨i, hiP⟩

/-- Proposition `idqa` (`IQ.tex:1022-1026`): if `d` is a primary decomposition of `I`
and `P` is a prime ideal containing `I`, then `P` contains an isolated prime ideal of `d`. -/
theorem PrimaryDecomposition.exists_isIsolatedIndex_le {I : Order.Ideal Q}
    {d : PrimaryDecomposition I} {P : Order.Ideal Q}
    (hP : IsPrimeIdeal P) (hIP : I ≤ P) :
    ∃ i : d.ι, d.IsIsolatedIndex i ∧ idealRadical (d.comp i) ≤ P := by
  classical
  have huniv : (⨅ i ∈ (Finset.univ : Finset d.ι), d.comp i) = ⨅ i, d.comp i := by simp
  have hinf_le : ⨅ i ∈ (Finset.univ : Finset d.ι), idealRadical (d.comp i) ≤ P := by
    rw [← idealRadical_biInf_finset, huniv, d.inf_eq]
    calc
      idealRadical I ≤ idealRadical P := idealRadical_mono hIP
      _ = P := hP.idealRadical_eq
  obtain ⟨j, _, hjP⟩ := exists_le_of_biInf_le_of_isPrimeIdeal hP Finset.univ
    (fun i : d.ι ↦ idealRadical (d.comp i)) hinf_le
  let S : Finset (Order.Ideal Q) :=
    (Finset.univ.image (fun m : d.ι ↦ idealRadical (d.comp m))).filter (fun Q' ↦ Q' ≤ P)
  have hjS : idealRadical (d.comp j) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hjP⟩
  obtain ⟨M, hMS, hMmin⟩ := S.exists_minimal ⟨idealRadical (d.comp j), hjS⟩
  obtain ⟨hMimg, hMP⟩ := Finset.mem_filter.mp hMS
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hMimg
  refine ⟨i, (PrimaryDecomposition.isIsolatedIndex_def d i).mpr ⟨⟨i, rfl⟩, ?_⟩, hMP⟩
  rintro Q' ⟨m, rfl⟩ hmle
  have hmS : idealRadical (d.comp m) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ m), hmle.trans hMP⟩
  exact (hMmin hmS hmle).ge

/-- Corollary (`IQ.tex:1038-1040`): for a primary decomposition `d` of `I`, the isolated
prime ideals of `d` coincide with the minimal prime ideals over `I`. -/
theorem PrimaryDecomposition.exists_isIsolatedIndex_eq_iff_isMinimalPrimeOver {I : Order.Ideal Q}
    {d : PrimaryDecomposition I} (P : Order.Ideal Q) :
    (∃ i : d.ι, d.IsIsolatedIndex i ∧ idealRadical (d.comp i) = P) ↔
      IsMinimalPrimeOver I P := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' := (PrimaryDecomposition.isIsolatedIndex_def d i).mp hi
    have hPi : IsPrimeIdeal (idealRadical (d.comp i)) :=
      (d.primary i).isPrimeIdeal_idealRadical.1
    have hIPi : I ≤ idealRadical (d.comp i) :=
      d.inf_eq.ge.trans ((iInf_le d.comp i).trans (le_idealRadical (d.comp i)))
    rw [isMinimalPrimeOver_def]
    refine ⟨⟨hPi, hIPi⟩, ?_⟩
    rintro Q' ⟨hQ', hIQ'⟩ hQ'Pi
    obtain ⟨k, _, hkQ'⟩ := d.exists_isIsolatedIndex_le hQ' hIQ'
    exact (hi'.2 ⟨k, rfl⟩ (hkQ'.trans hQ'Pi)).trans hkQ'
  · intro hmin
    obtain ⟨⟨hP, hIP⟩, hmin'⟩ := (isMinimalPrimeOver_def I P).mp hmin
    obtain ⟨i, hi, hiP⟩ := d.exists_isIsolatedIndex_le hP hIP
    have hPi : IsPrimeIdeal (idealRadical (d.comp i)) :=
      (d.primary i).isPrimeIdeal_idealRadical.1
    have hIPi : I ≤ idealRadical (d.comp i) :=
      d.inf_eq.ge.trans ((iInf_le d.comp i).trans (le_idealRadical (d.comp i)))
    exact ⟨i, hi, le_antisymm hiP (hmin' ⟨hPi, hIPi⟩ hiP)⟩

private lemma not_comp_le_idealRadical_of_isIsolatedIndex {I : Order.Ideal Q}
    {d : PrimaryDecomposition I} (hd : d.IsMinimal) {j i : d.ι}
    (hj : d.IsIsolatedIndex j) (hij : i ≠ j) :
    ¬ (d.comp i ≤ idealRadical (d.comp j)) := by
  have hd' := (PrimaryDecomposition.isMinimal_def d).mp hd
  have hj' := (PrimaryDecomposition.isIsolatedIndex_def d j).mp hj
  intro hle
  have hrad_le : idealRadical (d.comp i) ≤ idealRadical (d.comp j) := by
    calc
      idealRadical (d.comp i) ≤ idealRadical (idealRadical (d.comp j)) := idealRadical_mono hle
      _ = idealRadical (d.comp j) := idealRadical_idem (d.comp j)
  have hrad_eq : idealRadical (d.comp i) = idealRadical (d.comp j) :=
    le_antisymm hrad_le (hj'.2 ⟨i, rfl⟩ hrad_le)
  exact hij (hd'.1 hrad_eq)

omit [IsQuantale Q] in
private lemma prod_notMem_of_isPrimeIdeal {P : Order.Ideal Q} (hP : IsPrimeIdeal P)
    {ι : Type*} (s : Finset ι) (b : ι → Q) (hb : ∀ i ∈ s, b i ∉ P) :
    (∏ i ∈ s, b i) ∉ P := by
  classical
  have hP' := (isPrimeIdeal_def P).mp hP
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, IsIntegralQuantale.one_eq_top]
    exact isProper_iff_top_notMem.mp hP'.1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hmem
    rcases hP'.2 (b a) (∏ i ∈ s, b i) hmem with hba | hbs
    · exact hb a (Finset.mem_insert_self a s) hba
    · exact ih (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)) hbs

/-- Membership characterization for an isolated primary component (`IQ.tex:1056-1059`). -/
theorem PrimaryDecomposition.mem_comp_iff_of_isIsolatedIndex {I : Order.Ideal Q}
    {d : PrimaryDecomposition I} (hd : d.IsMinimal) {j : d.ι}
    (hj : d.IsIsolatedIndex j) (a : Q) :
    a ∈ d.comp j ↔ ∃ b : Q, b ∉ idealRadical (d.comp j) ∧ a * b ∈ I := by
  classical
  constructor
  · intro ha
    have hex : ∀ i : d.ι, ∃ x : Q, i ≠ j → x ∈ d.comp i ∧ x ∉ idealRadical (d.comp j) := by
      intro i
      by_cases hij : i = j
      · exact ⟨⊤, fun h ↦ (h hij).elim⟩
      · obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.not_le_iff_exists.mp
          (not_comp_le_idealRadical_of_isIsolatedIndex hd hj hij)
        exact ⟨x, fun _ ↦ ⟨hx1, hx2⟩⟩
    choose b hb using hex
    let B : Q := ∏ i ∈ Finset.univ.erase j, b i
    refine ⟨B, prod_notMem_of_isPrimeIdeal (d.primary j).isPrimeIdeal_idealRadical.1
      (Finset.univ.erase j) b fun i hi ↦ (hb i (Finset.mem_erase.mp hi).1).2, ?_⟩
    exact d.inf_eq.le (mem_iInf_ideal_iff.mpr fun i ↦ by
      by_cases hij : i = j
      · subst hij
        exact (d.comp i).lower (mul_le_left a B) ha
      · have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have hB_le : B ≤ b i := by
          dsimp [B]
          rw [← Finset.mul_prod_erase (Finset.univ.erase j) b hi]
          exact mul_le_left _ _
        exact (d.comp i).lower ((mul_le_right a B).trans hB_le) (hb i hij).1)
  · rintro ⟨b, hb_rad, habI⟩
    have habj : a * b ∈ d.comp j := (d.inf_eq.symm.le.trans (iInf_le d.comp j)) habI
    have hj_prim := (isPrimaryIdeal_def _).mp (d.primary j)
    rcases hj_prim.2 a b habj with haj | ⟨n, hn, hbn⟩
    · exact haj
    · apply False.elim
      apply hb_rad
      rw [mem_idealRadical_iff]
      exact ⟨n, hn, hbn⟩

/-- Lemma (`IQ.tex:1056-1059`): if `d` is a minimal primary decomposition of `I` and `j` is an
isolated index, then `d.comp j` consists of all `a : Q` for which there exists
`b ∉ idealRadical (d.comp j)` with `a * b ∈ I`. -/
theorem PrimaryDecomposition.coe_comp_of_isIsolatedIndex {I : Order.Ideal Q}
    {d : PrimaryDecomposition I} (hd : d.IsMinimal) {j : d.ι}
    (hj : d.IsIsolatedIndex j) :
    (d.comp j : Set Q) = {a : Q | ∃ b : Q, b ∉ idealRadical (d.comp j) ∧ a * b ∈ I} := by
  ext a
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  exact d.mem_comp_iff_of_isIsolatedIndex hd hj a

/-- Second Uniqueness Theorem (`IQ.tex:1079-1082`): the isolated primary components in any two
minimal primary decompositions of a decomposable ideal `I` are uniquely determined by their
associated isolated prime ideals. -/
theorem PrimaryDecomposition.comp_eq_of_isIsolatedIndex {I : Order.Ideal Q}
    {d₁ d₂ : PrimaryDecomposition I} (hd₁ : d₁.IsMinimal) (hd₂ : d₂.IsMinimal)
    {j₁ : d₁.ι} {j₂ : d₂.ι} (hj₁ : d₁.IsIsolatedIndex j₁) (hj₂ : d₂.IsIsolatedIndex j₂)
    (hrad : idealRadical (d₁.comp j₁) = idealRadical (d₂.comp j₂)) :
    d₁.comp j₁ = d₂.comp j₂ := by
  ext a
  simp only [SetLike.mem_coe]
  rw [d₁.mem_comp_iff_of_isIsolatedIndex hd₁ hj₁, d₂.mem_comp_iff_of_isIsolatedIndex hd₂ hj₂,
    hrad]

end PrimaryDecompositionTheorems

end Papers.arxiv_2308_03069
