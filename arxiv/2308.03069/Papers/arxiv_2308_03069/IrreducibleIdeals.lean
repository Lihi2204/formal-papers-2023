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

import Mathlib.Order.Zorn

/-!
# Irreducible and Strongly Irreducible Ideals in Quantales

This module formalizes Section 2.4 (`\label{isii}`) of Amartya Goswami,
*On ideals in quantales, I* (`arXiv:2308.03069`), establishing elementwise characterizations,
Zorn-lemma existence theorems, Noetherian finite irreducible decompositions, relationships with
prime and radical ideals, and the characterization of arithmetic quantales.

## Main declarations

- `isStronglyIrreducibleIdeal_iff_principal`: Proposition `abi` (`IQ.tex:1102-1105`).
- `exists_isIrreducibleIdeal_le_notMem`: Lemma `lir` (`IQ.tex:1117-1120`).
- `eq_sInf_isIrreducibleIdeal`: Proposition (`IQ.tex:1131-1134`).
- `exists_finset_isIrreducibleIdeal_inf_eq`: Proposition (`IQ.tex:1146-1149`).
- `isPrimeIdeal_iff_isRadicalIdeal_of_stronglyIrreducible`,
  `not_prime_iff_radical_of_stronglyIrreducible_top`: Proposition `prira` (`IQ.tex:1167-1172`)
  and counterexample for the improper ideal `⊤`.
- `exists_minimal_isStronglyIrreducibleIdeal`: Proposition (`IQ.tex:1183-1186`).
- `forall_isStronglyIrreducibleIdeal_iff_total`: Proposition (`IQ.tex:1198-1201`).
- `isArithmeticQuantale_iff_irreducible_iff_stronglyIrreducible`,
  `eq_sInf_isStronglyIrreducibleIdeal_of_arithmetic`,
  `not_isArithmeticQuantale_of_exists_irreducible_stronglyIrreducible`:
  Theorem (`IQ.tex:1208-1214`), Corollary (`IQ.tex:1217-1220`), and counterexample to an
  existential reading of `IQ.tex:1211-1213`.

## Source correspondence

- Definition `doi` (`IQ.tex:1089-1097`): `IsIrreducibleIdeal`, `IsStronglyIrreducibleIdeal`
  (defined in `Papers.«arxiv-2308.03069».Basic`).
- Proposition `abi` (`IQ.tex:1102-1105`): `isStronglyIrreducibleIdeal_iff_principal`.
- Lemma `lir` (`IQ.tex:1117-1120`): `exists_isIrreducibleIdeal_le_notMem`.
- Proposition (`IQ.tex:1131-1134`): `eq_sInf_isIrreducibleIdeal`.
- Proposition (`IQ.tex:1146-1149`): `exists_finset_isIrreducibleIdeal_inf_eq`.
- Proposition `prira` (`IQ.tex:1167-1172`):
  `isPrimeIdeal_iff_isRadicalIdeal_of_stronglyIrreducible`.
- Proposition (`IQ.tex:1183-1186`): `exists_minimal_isStronglyIrreducibleIdeal`.
- Proposition (`IQ.tex:1198-1201`): `forall_isStronglyIrreducibleIdeal_iff_total`.
- Theorem (`IQ.tex:1208-1214`) and Corollary (`IQ.tex:1217-1220`):
  `isArithmeticQuantale_iff_irreducible_iff_stronglyIrreducible`,
  `eq_sInf_isStronglyIrreducibleIdeal_of_arithmetic`. (`IsArithmeticQuantale` supplies the
  standard ideal-lattice distributivity definition from Iséki 1956, cited in `IQ.tex:1205`.)
-/

public section

namespace Papers.arxiv_2308_03069

/-- Proposition `abi` (`IQ.tex:1102-1105`): an ideal `I` is strongly irreducible if and only if
for all `a, b : Q`, `principal a ⊓ principal b ≤ I` implies `a ∈ I ∨ b ∈ I`. -/
theorem isStronglyIrreducibleIdeal_iff_principal {Q : Type*} [CompleteLattice Q]
    (I : Order.Ideal Q) :
    IsStronglyIrreducibleIdeal I ↔
      ∀ a b : Q, Order.Ideal.principal a ⊓ Order.Ideal.principal b ≤ I → a ∈ I ∨ b ∈ I := by
  rw [isStronglyIrreducibleIdeal_def]
  constructor
  · intro hI a b hab
    rcases hI (Order.Ideal.principal a) (Order.Ideal.principal b) hab with ha | hb
    · exact Or.inl (Order.Ideal.principal_le_iff.mp ha)
    · exact Or.inr (Order.Ideal.principal_le_iff.mp hb)
  · intro h J K hJK
    by_cases hJI : J ≤ I
    · exact Or.inl hJI
    · right
      rw [IsConcreteLE.not_le_iff_exists] at hJI
      obtain ⟨j, hjJ, hjI⟩ := hJI
      intro k hkK
      have hjk : Order.Ideal.principal j ⊓ Order.Ideal.principal k ≤ I :=
        (inf_le_inf (Order.Ideal.principal_le_iff.mpr hjJ)
          (Order.Ideal.principal_le_iff.mpr hkK)).trans hJK
      exact (h j k hjk).resolve_left hjI

/-- Lemma `lir` (`IQ.tex:1117-1120`): if `x ∉ I`, there exists an irreducible ideal `J` with
`I ≤ J` and `x ∉ J` (which in particular holds whenever `I` is proper and `x ∉ I`). -/
theorem exists_isIrreducibleIdeal_le_notMem {Q : Type*} [CompleteLattice Q]
    {I : Order.Ideal Q} {x : Q} (hx : x ∉ I) :
    ∃ J : Order.Ideal Q, IsIrreducibleIdeal J ∧ I ≤ J ∧ x ∉ J := by
  let S : Set (Order.Ideal Q) := {K : Order.Ideal Q | I ≤ K ∧ x ∉ K}
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ K₀ ∈ C, ∃ ub ∈ S, ∀ K ∈ C, K ≤ ub := by
    intro C hCS hC K₀ hK₀
    have hCne : C.Nonempty := ⟨K₀, hK₀⟩
    refine ⟨sSup C, ⟨(hCS hK₀).1.trans (le_sSup hK₀), ?_⟩, fun K hK ↦ le_sSup hK⟩
    intro hxSup
    have hdir : DirectedOn (· ⊆ ·) (SetLike.coe '' C) := by
      rintro s₁ ⟨K₁, hK₁, rfl⟩ s₂ ⟨K₂, hK₂, rfl⟩
      rcases hC.total hK₁ hK₂ with h12 | h21
      · exact ⟨K₂, ⟨K₂, hK₂, rfl⟩, h12, subset_rfl⟩
      · exact ⟨K₁, ⟨K₁, hK₁, rfl⟩, subset_rfl, h21⟩
    have hidl := Order.isIdeal_sUnion_of_directedOn
      (fun s hs ↦ by rcases hs with ⟨K, _, rfl⟩; exact K.isIdeal) hdir (hCne.image _)
    have heq : sSup C = hidl.toIdeal := by
      apply le_antisymm
      · refine sSup_le fun K hK y hyK ↦ ?_
        exact Set.mem_sUnion.mpr ⟨(K : Set Q), ⟨K, hK, rfl⟩, hyK⟩
      · intro y hy
        rcases Set.mem_sUnion.mp hy with ⟨s, ⟨K, hK, rfl⟩, hyK⟩
        exact le_sSup hK hyK
    rw [heq] at hxSup
    rcases Set.mem_sUnion.mp hxSup with ⟨s, ⟨K, hK, rfl⟩, hxK⟩
    exact (hCS hK).2 hxK
  obtain ⟨J, _, hJmax⟩ := zorn_le_nonempty₀ S hchain I ⟨le_rfl, hx⟩
  have hJS : J ∈ S := hJmax.prop
  refine ⟨J, ?_, hJS.1, hJS.2⟩
  rw [isIrreducibleIdeal_def]
  intro J₁ J₂ hJ₁₂
  by_contra hne
  push Not at hne
  have hlt₁ : J < J₁ := (hJ₁₂ ▸ inf_le_left).lt_of_ne (Ne.symm hne.1)
  have hlt₂ : J < J₂ := (hJ₁₂ ▸ inf_le_right).lt_of_ne (Ne.symm hne.2)
  have hx₁ : x ∈ J₁ := by
    by_contra hx₁
    exact hlt₁.not_ge (hJmax.le_of_ge ⟨hJS.1.trans hlt₁.le, hx₁⟩ hlt₁.le)
  have hx₂ : x ∈ J₂ := by
    by_contra hx₂
    exact hlt₂.not_ge (hJmax.le_of_ge ⟨hJS.1.trans hlt₂.le, hx₂⟩ hlt₂.le)
  have hxJ : x ∈ J := by
    rw [← hJ₁₂, Order.Ideal.mem_inf]
    exact ⟨hx₁, hx₂⟩
  exact hJS.2 hxJ

/-- Proposition (`IQ.tex:1131-1134`): every ideal `I` is the infimum of all irreducible
ideals containing `I` (stated in `IQ.tex:1133` for proper ideals; holds for all ideals since `⊤` is
irreducible). -/
theorem eq_sInf_isIrreducibleIdeal {Q : Type*} [CompleteLattice Q] (I : Order.Ideal Q) :
    I = sInf {J : Order.Ideal Q | IsIrreducibleIdeal J ∧ I ≤ J} := by
  apply le_antisymm
  · rw [le_sInf_iff]
    exact fun J hJ ↦ hJ.2
  · intro x hx
    by_contra hxI
    obtain ⟨J, hJirr, hIJ, hxJ⟩ := exists_isIrreducibleIdeal_le_notMem hxI
    have hJmem : J ∈ {K : Order.Ideal Q | IsIrreducibleIdeal K ∧ I ≤ K} := ⟨hJirr, hIJ⟩
    exact hxJ (sInf_le hJmem hx)

/-- Proposition (`IQ.tex:1146-1149`): in a Noetherian quantale, every ideal can be expressed as
the infimum of a finite set of irreducible ideals. -/
theorem exists_finset_isIrreducibleIdeal_inf_eq {Q : Type*} [CompleteLattice Q]
    (hNoeth : IsNoetherianQuantale Q) (I : Order.Ideal Q) :
    ∃ s : Finset (Order.Ideal Q), (∀ J ∈ s, IsIrreducibleIdeal J) ∧ s.inf id = I := by
  classical
  rw [isNoetherianQuantale_def] at hNoeth
  refine hNoeth.induction
    (C := fun K ↦ ∃ s : Finset (Order.Ideal Q), (∀ J ∈ s, IsIrreducibleIdeal J) ∧ s.inf id = K)
    I fun K ih ↦ ?_
  by_cases hKirr : IsIrreducibleIdeal K
  · exact ⟨{K}, by simp [hKirr], by simp⟩
  · rw [isIrreducibleIdeal_def] at hKirr
    push Not at hKirr
    obtain ⟨J₁, J₂, hJ₁₂, hne₁, hne₂⟩ := hKirr
    have hlt₁ : K < J₁ := (hJ₁₂ ▸ inf_le_left).lt_of_ne (Ne.symm hne₁)
    have hlt₂ : K < J₂ := (hJ₁₂ ▸ inf_le_right).lt_of_ne (Ne.symm hne₂)
    obtain ⟨s₁, hs₁, hinf₁⟩ := ih J₁ hlt₁
    obtain ⟨s₂, hs₂, hinf₂⟩ := ih J₂ hlt₂
    refine ⟨s₁ ∪ s₂, fun M hM ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hM with hM | hM
      · exact hs₁ M hM
      · exact hs₂ M hM
    · rw [Finset.inf_union, hinf₁, hinf₂, hJ₁₂]

/-- Every prime ideal is strongly irreducible. -/
theorem IsPrimeIdeal.isStronglyIrreducible {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {P : Order.Ideal Q} (hP : IsPrimeIdeal P) :
    IsStronglyIrreducibleIdeal P := by
  rw [isPrimeIdeal_def] at hP
  rw [isStronglyIrreducibleIdeal_def]
  intro J K hJK
  by_cases hJP : J ≤ P
  · exact Or.inl hJP
  · right
    rw [IsConcreteLE.not_le_iff_exists] at hJP
    obtain ⟨j, hjJ, hjP⟩ := hJP
    intro k hkK
    have hjkP : j * k ∈ P := by
      apply hJK
      rw [Order.Ideal.mem_inf]
      exact ⟨J.lower (mul_le_left j k) hjJ, K.lower (mul_le_right j k) hkK⟩
    exact (hP.2 j k hjkP).resolve_left hjP

/-- Every prime ideal is a radical ideal. -/
theorem IsPrimeIdeal.isRadical {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {P : Order.Ideal Q} (hP : IsPrimeIdeal P) :
    IsRadicalIdeal P := by
  rw [isPrimeIdeal_def] at hP
  rw [isRadicalIdeal_def]
  apply le_antisymm
  · intro x hx
    rw [mem_idealRadical_iff] at hx
    obtain ⟨n, hn, hxn⟩ := hx
    induction n with
    | zero => exact (lt_irrefl 0 hn).elim
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hxn
      · rw [pow_succ'] at hxn
        rcases hP.2 x (x ^ k) hxn with hx | hxk
        · exact hx
        · exact ih hkpos hxk
  · intro x hx
    rw [mem_idealRadical_iff]
    exact ⟨1, Nat.one_pos, by simpa using hx⟩

/-- Proposition `prira` (`IQ.tex:1167-1172`, repaired): if `P` is a proper strongly irreducible
ideal in an integral commutative quantale, then `P` is prime if and only if `P` is radical. -/
theorem isPrimeIdeal_iff_isRadicalIdeal_of_stronglyIrreducible {Q : Type*} [CommMonoid Q]
    [CompleteLattice Q] [IsQuantale Q] [IsIntegralQuantale Q] {P : Order.Ideal Q}
    (hprop : P.IsProper) (hsirr : IsStronglyIrreducibleIdeal P) :
    IsPrimeIdeal P ↔ IsRadicalIdeal P := by
  refine ⟨fun hP ↦ hP.isRadical, fun hrad ↦ ?_⟩
  rw [isPrimeIdeal_def]
  rw [isRadicalIdeal_def] at hrad
  rw [isStronglyIrreducibleIdeal_def] at hsirr
  refine ⟨hprop, fun x y hxy ↦ ?_⟩
  have hinf : Order.Ideal.principal x ⊓ Order.Ideal.principal y ≤ P := by
    intro z hz
    rw [Order.Ideal.mem_inf, Order.Ideal.mem_principal, Order.Ideal.mem_principal] at hz
    have hz2 : z ^ 2 ∈ P := by
      rw [sq]
      exact P.lower (mul_mono_both hz.1 hz.2) hxy
    rw [← hrad, mem_idealRadical_iff]
    exact ⟨2, Nat.two_pos, hz2⟩
  rcases hsirr (Order.Ideal.principal x) (Order.Ideal.principal y) hinf with hxP | hyP
  · exact Or.inl (Order.Ideal.principal_le_iff.mp hxP)
  · exact Or.inr (Order.Ideal.principal_le_iff.mp hyP)

/-- Counterexample to unguarded Proposition `prira` (`IQ.tex:1171`): on `Set (Fin 1)` (`* = ∩`),
the improper ideal `⊤` is strongly irreducible and radical, yet not prime. -/
theorem not_prime_iff_radical_of_stronglyIrreducible_top :
    let cm := frameCommMonoid (Set (Fin 1))
    let iq := isQuantale_of_frame (Set (Fin 1))
    let iiq := isIntegralQuantale_of_frame (Set (Fin 1))
    IsStronglyIrreducibleIdeal (⊤ : Order.Ideal (Set (Fin 1))) ∧
      @IsRadicalIdeal _ cm inferInstance iq iiq (⊤ : Order.Ideal (Set (Fin 1))) ∧
      ¬ @IsPrimeIdeal _ cm.toMul inferInstance (⊤ : Order.Ideal (Set (Fin 1))) := by
  let cm := frameCommMonoid (Set (Fin 1))
  let iq := isQuantale_of_frame (Set (Fin 1))
  let iiq := isIntegralQuantale_of_frame (Set (Fin 1))
  refine ⟨?_, ?_, ?_⟩
  · rw [isStronglyIrreducibleIdeal_def]
    exact fun _ _ _ ↦ Or.inl le_top
  · rw [@isRadicalIdeal_def _ cm inferInstance iq iiq]
    apply le_antisymm le_top
    intro x _
    rw [@mem_idealRadical_iff _ cm inferInstance iq iiq]
    exact ⟨1, Nat.one_pos, trivial⟩
  · intro h
    rw [@isPrimeIdeal_def _ cm.toMul inferInstance] at h
    exact h.1.ne_top rfl

private theorem isPrimeIdeal_of_isMaximal {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {M : Order.Ideal Q} (hMmax : M.IsMaximal) :
    IsPrimeIdeal M := by
  rw [isPrimeIdeal_def]
  refine ⟨hMmax.toIsProper, fun x y hxy ↦ ?_⟩
  by_contra hneither
  push Not at hneither
  have hlt : M < M ⊔ Order.Ideal.principal x :=
    Order.Ideal.lt_sup_principal_of_notMem hneither.1
  have htop : M ⊔ Order.Ideal.principal x = ⊤ :=
    Order.Ideal.ext (hMmax.maximal_proper hlt)
  have h1 : (1 : Q) ∈ M ⊔ Order.Ideal.principal x := by
    rw [htop]
    trivial
  rw [Order.Ideal.mem_sup] at h1
  obtain ⟨m, hm, a, ha, h1ma⟩ := h1
  rw [Order.Ideal.mem_principal] at ha
  have hy : y ≤ m * y ⊔ x * y := by
    calc
      y = 1 * y := (one_mul y).symm
      _ ≤ (m ⊔ a) * y := mul_mono_left h1ma y
      _ = m * y ⊔ a * y := Quantale.sup_mul_distrib
      _ ≤ m * y ⊔ x * y := sup_le_sup le_rfl (mul_mono_left ha y)
  exact hneither.2 (M.lower hy (M.sup_mem (M.lower (mul_le_left m y) hm) hxy))

/-- Proposition (`IQ.tex:1183-1186`): every proper ideal `I` is contained in a minimal strongly
irreducible ideal over `I`. -/
theorem exists_minimal_isStronglyIrreducibleIdeal {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I : Order.Ideal Q} (hI : I.IsProper) :
    ∃ J : Order.Ideal Q,
      Minimal (fun K : Order.Ideal Q ↦ I ≤ K ∧ IsStronglyIrreducibleIdeal K) J := by
  let E : Set (Order.Ideal Q) := {K : Order.Ideal Q | I ≤ K ∧ IsStronglyIrreducibleIdeal K}
  have hchain : ∀ C ⊆ E, IsChain (fun K₁ K₂ ↦ K₂ ≤ K₁) C → ∀ K₀ ∈ C,
      ∃ lb ∈ E, ∀ K ∈ C, lb ≤ K := by
    intro C hCE hC K₀ _
    refine ⟨sInf C, ⟨le_sInf fun K hK ↦ (hCE hK).1, ?_⟩, fun K hK ↦ sInf_le hK⟩
    rw [isStronglyIrreducibleIdeal_def]
    intro A B hAB
    by_contra hneither
    push Not at hneither
    rw [IsConcreteLE.not_le_iff_exists, IsConcreteLE.not_le_iff_exists] at hneither
    obtain ⟨⟨a, haA, haInf⟩, ⟨b, hbB, hbInf⟩⟩ := hneither
    rw [Order.Ideal.mem_sInf] at haInf hbInf
    push Not at haInf hbInf
    obtain ⟨K₁, hK₁, haK₁⟩ := haInf
    obtain ⟨K₂, hK₂, hbK₂⟩ := hbInf
    have hmin : ∃ K₃ ∈ C, a ∉ K₃ ∧ b ∉ K₃ := by
      rcases hC.total hK₁ hK₂ with h12 | h21
      · exact ⟨K₂, hK₂, fun ha ↦ haK₁ (h12 ha), hbK₂⟩
      · exact ⟨K₁, hK₁, haK₁, fun hb ↦ hbK₂ (h21 hb)⟩
    obtain ⟨K₃, hK₃, haK₃, hbK₃⟩ := hmin
    have hK₃sirr := (hCE hK₃).2
    rw [isStronglyIrreducibleIdeal_def] at hK₃sirr
    rcases hK₃sirr A B (hAB.trans (sInf_le hK₃)) with hAK₃ | hBK₃
    · exact haK₃ (hAK₃ haA)
    · exact hbK₃ (hBK₃ hbB)
  obtain ⟨M, hIM, hMmax⟩ := hI.exists_le_maximal
  obtain ⟨J, _, hJmin⟩ :=
    zorn_ge_nonempty₀ E hchain M ⟨hIM, (isPrimeIdeal_of_isMaximal hMmax).isStronglyIrreducible⟩
  exact ⟨J, ⟨hJmin.1, fun K hKE hKJ ↦ hJmin.2 hKE hKJ⟩⟩

/-- Proposition (`IQ.tex:1198-1201`): every ideal in `Q` is strongly irreducible if and only if
`Order.Ideal Q` is totally ordered. -/
theorem forall_isStronglyIrreducibleIdeal_iff_total {Q : Type*} [CompleteLattice Q] :
    (∀ I : Order.Ideal Q, IsStronglyIrreducibleIdeal I) ↔
      ∀ I J : Order.Ideal Q, I ≤ J ∨ J ≤ I := by
  simp_rw [isStronglyIrreducibleIdeal_def]
  constructor
  · intro hall I J
    rcases hall (I ⊓ J) I J le_rfl with h | h
    · exact Or.inl (h.trans inf_le_right)
    · exact Or.inr (h.trans inf_le_left)
  · intro htot I J K hJK
    rcases htot J K with hle | hge
    · exact Or.inl ((inf_of_le_left hle) ▸ hJK)
    · exact Or.inr ((inf_of_le_right hge) ▸ hJK)

/-- Theorem (`IQ.tex:1208-1214`, forward direction): in an arithmetic quantale, an ideal is
irreducible if and only if it is strongly irreducible. -/
theorem isIrreducibleIdeal_iff_isStronglyIrreducibleIdeal_of_arithmetic {Q : Type*}
    [CompleteLattice Q] (harith : IsArithmeticQuantale Q) (I : Order.Ideal Q) :
    IsIrreducibleIdeal I ↔ IsStronglyIrreducibleIdeal I := by
  rw [isArithmeticQuantale_def] at harith
  rw [isIrreducibleIdeal_def, isStronglyIrreducibleIdeal_def]
  refine ⟨fun hI J K hJK ↦ ?_, fun hI J K hJK ↦ ?_⟩
  · have hinf : (I ⊔ J) ⊓ (I ⊔ K) = I := by
      have hdist : I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
        apply le_antisymm
        · exact le_inf (sup_le_sup_left inf_le_left I) (sup_le_sup_left inf_le_right I)
        · calc
            (I ⊔ J) ⊓ (I ⊔ K) = ((I ⊔ J) ⊓ I) ⊔ ((I ⊔ J) ⊓ K) := harith (I ⊔ J) I K
            _ = I ⊔ ((I ⊔ J) ⊓ K) := by rw [inf_of_le_right le_sup_left]
            _ = I ⊔ (K ⊓ (I ⊔ J)) := by rw [inf_comm (I ⊔ J) K]
            _ = I ⊔ ((K ⊓ I) ⊔ (K ⊓ J)) := by rw [harith K I J]
            _ ≤ I ⊔ (J ⊓ K) := by
              rw [inf_comm K J]
              exact sup_le le_sup_left (sup_le (inf_le_right.trans le_sup_left) le_sup_right)
      rw [← hdist, sup_of_le_left hJK]
    rcases hI (I ⊔ J) (I ⊔ K) hinf with hIJ | hIK
    · exact Or.inl (le_sup_right.trans hIJ.le)
    · exact Or.inr (le_sup_right.trans hIK.le)
  · rcases hI J K hJK.le with hJI | hKI
    · exact Or.inl (le_antisymm hJI (hJK ▸ inf_le_left))
    · exact Or.inr (le_antisymm hKI (hJK ▸ inf_le_right))

/-- Theorem (`IQ.tex:1208-1214`, converse): if every irreducible ideal in `Q` is strongly
irreducible, then `Q` is an arithmetic quantale. -/
theorem isArithmeticQuantale_of_irreducible_imp_stronglyIrreducible {Q : Type*}
    [CompleteLattice Q]
    (h : ∀ I : Order.Ideal Q, IsIrreducibleIdeal I → IsStronglyIrreducibleIdeal I) :
    IsArithmeticQuantale Q := by
  rw [isArithmeticQuantale_def]
  intro I J K
  apply le_antisymm
  · rw [eq_sInf_isIrreducibleIdeal ((I ⊓ J) ⊔ (I ⊓ K)), le_sInf_iff]
    rintro M ⟨hMirr, hLM⟩
    have hMsirr := h M hMirr
    rw [isStronglyIrreducibleIdeal_def] at hMsirr
    have hIJM : I ⊓ J ≤ M := le_sup_left.trans hLM
    have hIKM : I ⊓ K ≤ M := le_sup_right.trans hLM
    rcases hMsirr I J hIJM with hIM | hJM
    · exact inf_le_left.trans hIM
    · rcases hMsirr I K hIKM with hIM | hKM
      · exact inf_le_left.trans hIM
      · exact inf_le_right.trans (sup_le hJM hKM)
  · exact sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right)

/-- Theorem (`IQ.tex:1208-1214`, equivalence): `Q` is an arithmetic quantale if and only if
irreducible and strongly irreducible ideals in `Q` coincide. -/
theorem isArithmeticQuantale_iff_irreducible_iff_stronglyIrreducible {Q : Type*}
    [CompleteLattice Q] :
    IsArithmeticQuantale Q ↔
      ∀ I : Order.Ideal Q, IsIrreducibleIdeal I ↔ IsStronglyIrreducibleIdeal I :=
  ⟨fun harith I ↦ isIrreducibleIdeal_iff_isStronglyIrreducibleIdeal_of_arithmetic harith I,
    fun h ↦ isArithmeticQuantale_of_irreducible_imp_stronglyIrreducible fun I hI ↦ (h I).mp hI⟩

/-- Corollary (`IQ.tex:1217-1220`): in an arithmetic quantale, any ideal is the infimum
of all strongly irreducible ideals containing it. -/
theorem eq_sInf_isStronglyIrreducibleIdeal_of_arithmetic {Q : Type*} [CompleteLattice Q]
    (harith : IsArithmeticQuantale Q) (I : Order.Ideal Q) :
    I = sInf {J : Order.Ideal Q | IsStronglyIrreducibleIdeal J ∧ I ≤ J} := by
  have heq : {J : Order.Ideal Q | IsStronglyIrreducibleIdeal J ∧ I ≤ J} =
      {J : Order.Ideal Q | IsIrreducibleIdeal J ∧ I ≤ J} := by
    ext J
    simp [isIrreducibleIdeal_iff_isStronglyIrreducibleIdeal_of_arithmetic harith J]
  rw [heq]
  exact eq_sInf_isIrreducibleIdeal I

/-! #### Counterexample to an Existential Reading of `IQ.tex:1211-1213` -/

private inductive SixElemQuantale : Type
  | bot | a | b | c | u | top
  deriving DecidableEq

private def sixElemLE : SixElemQuantale → SixElemQuantale → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .u => true
  | .b, .b | .b, .u => true
  | .c, .c | .c, .u => true
  | .u, .u => true
  | _, _ => false

private def sixElemSup (x y : SixElemQuantale) : SixElemQuantale :=
  if x = .top ∨ y = .top then .top
  else if x = .bot then y
  else if y = .bot then x
  else if x = y then x
  else .u

private def sixElemInf (x y : SixElemQuantale) : SixElemQuantale :=
  if x = .bot ∨ y = .bot then .bot
  else if x = .top then y
  else if y = .top then x
  else if x = .u then y
  else if y = .u then x
  else if x = y then x
  else .bot

private noncomputable def sixElemSSup (S : Set SixElemQuantale) : SixElemQuantale := by
  classical
  exact if .top ∈ S then .top
  else if .u ∈ S ∨ (.a ∈ S ∧ .b ∈ S) ∨ (.a ∈ S ∧ .c ∈ S) ∨ (.b ∈ S ∧ .c ∈ S) then .u
  else if .a ∈ S then .a
  else if .b ∈ S then .b
  else if .c ∈ S then .c
  else .bot

private noncomputable def sixElemSInf (S : Set SixElemQuantale) : SixElemQuantale := by
  classical
  exact if .bot ∈ S then .bot
  else if (.a ∈ S ∧ .b ∈ S) ∨ (.a ∈ S ∧ .c ∈ S) ∨ (.b ∈ S ∧ .c ∈ S) then .bot
  else if .a ∈ S then .a
  else if .b ∈ S then .b
  else if .c ∈ S then .c
  else if .u ∈ S then .u
  else .top

private noncomputable instance instCompleteLatticeSixElemQuantale :
    CompleteLattice SixElemQuantale where
  le x y := sixElemLE x y = true
  lt x y := sixElemLE x y = true ∧ ¬ sixElemLE y x = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup := sixElemSup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := sixElemInf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  top := .top
  le_top x := by cases x <;> decide
  bot := .bot
  bot_le x := by cases x <;> decide
  sSup := sixElemSSup
  sInf := sixElemSInf
  isLUB_sSup S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · change sixElemLE x (sixElemSSup S) = true
      dsimp only [sixElemSSup]; split_ifs with h1 h2 h3 h4 h5
      all_goals cases x <;> first | decide | tauto
    · change sixElemLE (sixElemSSup S) x = true
      dsimp only [sixElemSSup]; split_ifs with h1 h2 h3 h4 h5
      · exact hx h1
      · rcases h2 with hu | ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · exact hx hu
        · have hxa := hx ha; have hxb := hx hb; cases x <;> first | decide | contradiction
        · have hxa := hx ha; have hxc := hx hc; cases x <;> first | decide | contradiction
        · have hxb := hx hb; have hxc := hx hc; cases x <;> first | decide | contradiction
      · exact hx h3
      · exact hx h4
      · exact hx h5
      · cases x <;> decide
  isGLB_sInf S := by
    classical
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · change sixElemLE (sixElemSInf S) x = true
      dsimp only [sixElemSInf]; split_ifs with h1 h2 h3 h4 h5 h6
      all_goals cases x <;> first | decide | tauto
    · change sixElemLE x (sixElemSInf S) = true
      dsimp only [sixElemSInf]; split_ifs with h1 h2 h3 h4 h5 h6
      · exact hx h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have hxa := hx ha; have hxb := hx hb; cases x <;> first | decide | contradiction
        · have hxa := hx ha; have hxc := hx hc; cases x <;> first | decide | contradiction
        · have hxb := hx hb; have hxc := hx hc; cases x <;> first | decide | contradiction
      · exact hx h3
      · exact hx h4
      · exact hx h5
      · exact hx h6
      · cases x <;> decide

private def sixElemMul : SixElemQuantale → SixElemQuantale → SixElemQuantale
  | .top, x => x
  | x, .top => x
  | _, _ => .bot

private instance instCommMonoidSixElemQuantale : CommMonoid SixElemQuantale where
  mul := sixElemMul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one := .top
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl

private theorem sixElem_mul_sSup (x : SixElemQuantale) (S : Set SixElemQuantale) :
    x * sSup S = ⨆ s ∈ S, x * s := by
  cases x with
  | top =>
    have h1 : ∀ s : SixElemQuantale, SixElemQuantale.top * s = s := fun s ↦ by cases s <;> rfl
    simp [h1, sSup_eq_iSup]
  | _ =>
    let _ := Classical.dec (SixElemQuantale.top ∈ S)
    by_cases htop : SixElemQuantale.top ∈ S
    · have hsup : sSup S = .top := by
        change sixElemSSup S = .top; simp [sixElemSSup, htop]
      rw [hsup]
      apply le_antisymm
      · exact le_iSup₂ (f := fun s _ ↦ _ * s) SixElemQuantale.top htop
      · refine iSup₂_le fun s _ ↦ ?_
        change sixElemLE (sixElemMul _ s) (sixElemMul _ .top) = true
        cases s <;> decide
    · have hsup_ne : sSup S ≠ .top := by
        change sixElemSSup S ≠ .top; dsimp only [sixElemSSup]; split_ifs <;> decide
      have hmul_bot : ∀ p q : SixElemQuantale, p ≠ .top → q ≠ .top → p * q = .bot := by
        intro p q hp hq; cases p <;> cases q <;> first | contradiction | rfl
      rw [hmul_bot _ (sSup S) (by decide) hsup_ne]
      exact le_antisymm bot_le (iSup₂_le fun s hs ↦
        le_of_eq (hmul_bot _ s (by decide) fun h ↦ htop (h ▸ hs)))

private noncomputable instance instIsQuantaleSixElemQuantale : IsQuantale SixElemQuantale where
  mul_sSup_distrib := sixElem_mul_sSup
  sSup_mul_distrib S y := by
    rw [mul_comm, sixElem_mul_sSup]
    exact iSup_congr fun s ↦ iSup_congr fun _ ↦ mul_comm y s

private noncomputable instance instIsIntegralQuantaleSixElemQuantale :
    IsIntegralQuantale SixElemQuantale where
  one_eq_top := rfl

/-- Counterexample showing that the converse in `IQ.tex:1211-1213` ("if an irreducible ideal in a
quantale `Q` is strongly irreducible, then `Q` is arithmetic") must be read universally (`∀ I`)
rather than existentially (`∃ I`): in the 6-element integral commutative quantale
`{bot, a, b, c, u, top}` (`bot < a, b, c < u < top`, `top * x = x * top = x`, and `x * y = bot`
for `x, y ≠ top`), `⊤` is both irreducible and strongly irreducible, while `Order.Ideal Q` is not
distributive (`principal a ⊓ (principal b ⊔ principal c) ≠ (principal a ⊓ principal b) ⊔
(principal a ⊓ principal c)`). -/
theorem not_isArithmeticQuantale_of_exists_irreducible_stronglyIrreducible :
    ∃ (Q : Type) (_ : CommMonoid Q) (_ : CompleteLattice Q) (_ : IsQuantale Q)
      (_ : IsIntegralQuantale Q),
      (∃ I : Order.Ideal Q, IsIrreducibleIdeal I ∧ IsStronglyIrreducibleIdeal I) ∧
      ¬ IsArithmeticQuantale Q := by
  refine ⟨SixElemQuantale, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨⊤, ?_, ?_⟩
    · rw [isIrreducibleIdeal_def]
      intro J K hJK
      exact Or.inl (top_le_iff.mp (hJK ▸ inf_le_left))
    · rw [isStronglyIrreducibleIdeal_def]
      exact fun _ _ _ ↦ Or.inl le_top
  · intro harith
    rw [isArithmeticQuantale_def] at harith
    let Ia : Order.Ideal SixElemQuantale := Order.Ideal.principal .a
    let Ib : Order.Ideal SixElemQuantale := Order.Ideal.principal .b
    let Ic : Order.Ideal SixElemQuantale := Order.Ideal.principal .c
    have hLHS : SixElemQuantale.a ∈ Ia ⊓ (Ib ⊔ Ic) := by
      rw [Order.Ideal.mem_inf, Order.Ideal.mem_sup]
      refine ⟨Order.Ideal.mem_principal_self,
        .b, Order.Ideal.mem_principal_self, .c, Order.Ideal.mem_principal_self, ?_⟩
      change sixElemLE .a (sixElemSup .b .c) = true
      decide
    have hRHS : SixElemQuantale.a ∉ (Ia ⊓ Ib) ⊔ (Ia ⊓ Ic) := by
      rw [Order.Ideal.mem_sup]
      rintro ⟨x, hxab, y, hxac, hle⟩
      rw [Order.Ideal.mem_inf, Order.Ideal.mem_principal, Order.Ideal.mem_principal] at hxab hxac
      have hxbot : x = .bot := by
        have h1 := hxab.1; have h2 := hxab.2
        change sixElemLE x .a = true at h1; change sixElemLE x .b = true at h2
        cases x <;> first | rfl | contradiction
      have hybot : y = .bot := by
        have h1 := hxac.1; have h2 := hxac.2
        change sixElemLE y .a = true at h1; change sixElemLE y .c = true at h2
        cases y <;> first | rfl | contradiction
      subst hxbot; subst hybot
      change sixElemLE .a (sixElemSup .bot .bot) = true at hle
      contradiction
    rw [harith Ia Ib Ic] at hLHS
    exact hRHS hLHS

end Papers.arxiv_2308_03069
