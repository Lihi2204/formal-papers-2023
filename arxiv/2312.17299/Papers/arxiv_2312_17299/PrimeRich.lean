module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymur Bavula, "The minimal primes of
   localizations of rings", arXiv:2312.17299 (arXiv:2312.17299v1),
   https://arxiv.org/abs/2312.17299v1, DOI: https://doi.org/10.1016/j.jpaa.2024.107776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_17299.Defs

/-!
# Prime-Rich Rings and Ideal-Preserving Left Localizations (`arXiv:2312.17299v1`)

Section 1 (`main.tex:1438-1486`) and Section 2 (`main.tex:1986-2143`) of V. V. Bavula, *The minimal
primes of localizations of rings* (`arXiv:2312.17299v1`) under standard Lean axioms: prime-richness
of one-sided Noetherian rings, finite prime-product bounds, the three-way characterization of
prime-rich rings via minimal-prime products and nilpotent quotient prime radicals, central and left
Noetherian ideal-preserving denominator sets, and the description of $\min(S^{-1}R)$ when $R$ is
prime rich and $S$ respects prime ideals.

## Main declarations

`isPrimeRich_mulOpposite_iff`, `isPrimeRich_iff_of_ringEquiv`, `isPrimeRich_of_isNoetherianRing`,
`isPrimeRich_of_isRightNoetherianRing`, `minimalPrimes_bot_subset_minimal_of_list_prod_eq_bot`,
`minimalPrimes_bot_of_list_prod_eq_bot`, `IsPrimeRich.minimalPrimes_finite`,
`isPrimeRich_iff_forall_exists_minimalPrimes_prod_le`,
`isPrimeRich_iff_forall_minimalPrimes_finite_and_isNilpotent_primeRadical`, `isPrimeRich_tfae`,
`IsPrimeRich.isNilpotent_primeRadical_bot`, `respectsIdealStructure_of_subset_center`,
`isIPLRing_of_commRing`, `respectsIdealStructure_of_isNoetherianRing_oreLocalization`,
`isIPLRing_of_isNoetherianRing`, `extMinDisjoint`, `minimalPrimes_oreLocalization_of_isPrimeRich`,
`minimalPrimes_oreLocalization_eq_range_iff_isAntichain`,
`minimalPrimes_oreLocalization_eq_range_of_fg`, `minDisjointEquivMinimalPrimesOfFG`,
`minimalPrimes_oreLocalization_of_isRightNoetherian`, `minDisjointEquivMinimalPrimesOfNoetherian`,
`minimalPrimes_oreLocalization_of_isRightNoetherian_withAss_bot`,
`minimalPrimes_oreLocalization_of_isTwoSidedNoetherian`.

## Source correspondence (`main.tex`)

* Example (`main.tex:1453`, `2005-2007`): `isPrimeRich_of_isNoetherianRing`,
  `isPrimeRich_of_isRightNoetherianRing`.
*  (`main.tex:2012-2026`):
  `minimalPrimes_bot_subset_minimal_of_list_prod_eq_bot`, `minimalPrimes_bot_of_list_prod_eq_bot`,
  `IsPrimeRich.minimalPrimes_finite`.
*  (`main.tex:1442-1452`, `2031-2044`):
  `isPrimeRich_iff_forall_exists_minimalPrimes_prod_le`,
  `isPrimeRich_iff_forall_minimalPrimes_finite_and_isNilpotent_primeRadical`, `isPrimeRich_tfae`.
* Example &  (`main.tex:2057-2072`): `respectsIdealStructure_of_subset_center`,
  `isIPLRing_of_commRing`, `respectsIdealStructure_of_isNoetherianRing_oreLocalization`,
  `isIPLRing_of_isNoetherianRing`.
*  &  (`main.tex:1459-1482`, `2093-2142`):
  `minimalPrimes_oreLocalization_of_isPrimeRich`,
  `minimalPrimes_oreLocalization_eq_range_iff_isAntichain`,
  `minimalPrimes_oreLocalization_eq_range_of_fg`, `minDisjointEquivMinimalPrimesOfFG`,
  `minimalPrimes_oreLocalization_of_isRightNoetherian`,
  `minDisjointEquivMinimalPrimesOfNoetherian`,
  `minimalPrimes_oreLocalization_of_isRightNoetherian_withAss_bot`,
  `minimalPrimes_oreLocalization_of_isTwoSidedNoetherian`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_17299

open OreLocalization

section PrimeRichNoetherian

variable {R : Type*} [Ring R]

private lemma unop_list_prod :
    ∀ L : List (TwoSidedIdeal Rᵐᵒᵖ),
      L.prod.unop = (L.reverse.map TwoSidedIdeal.unop).prod
  | [] => by
    simp only [List.prod_nil, TwoSidedIdeal.one_eq_top, List.reverse_nil, List.map_nil]
    exact TwoSidedIdeal.opOrderIso.symm.map_top
  | J :: L => by
    rw [List.prod_cons, TwoSidedIdeal.unop_mul, unop_list_prod L, List.reverse_cons,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

private lemma op_list_prod :
    ∀ L : List (TwoSidedIdeal R),
      L.prod.op = (L.reverse.map TwoSidedIdeal.op).prod
  | [] => by
    simp only [List.prod_nil, TwoSidedIdeal.one_eq_top, List.reverse_nil, List.map_nil]
    exact TwoSidedIdeal.opOrderIso.map_top
  | J :: L => by
    rw [List.prod_cons, TwoSidedIdeal.op_mul, op_list_prod L, List.reverse_cons,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- The opposite ring $R^{\mathrm{op}}$ is prime rich if and only if $R$ is prime rich. -/
theorem isPrimeRich_mulOpposite_iff : IsPrimeRich Rᵐᵒᵖ ↔ IsPrimeRich R := by
  rw [isPrimeRich_iff, isPrimeRich_iff]
  refine ⟨fun h I ↦ ?_, fun h I ↦ ?_⟩
  · obtain ⟨L, hL, hprod⟩ := h I.op
    refine ⟨L.reverse.map TwoSidedIdeal.unop, fun Q hQ ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hQ with ⟨K, hK, rfl⟩
      have hKL := hL K (List.mem_reverse.mp hK)
      have hKeq : K.unop.op = K := TwoSidedIdeal.opOrderIso.right_inv K
      have hKp : K.unop.IsPrime := by
        rw [← TwoSidedIdeal.op_isPrime_iff, hKeq]
        exact hKL.1
      exact ⟨hKp, TwoSidedIdeal.opOrderIso.symm.monotone hKL.2⟩
    · rw [← unop_list_prod]
      exact TwoSidedIdeal.opOrderIso.symm.monotone hprod
  · obtain ⟨L, hL, hprod⟩ := h I.unop
    have hIeq : I.unop.op = I := TwoSidedIdeal.opOrderIso.right_inv I
    refine ⟨L.reverse.map TwoSidedIdeal.op, fun Q hQ ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hQ with ⟨K, hK, rfl⟩
      have hKL := hL K (List.mem_reverse.mp hK)
      refine ⟨TwoSidedIdeal.op_isPrime_iff.mpr hKL.1, ?_⟩
      exact hIeq ▸ TwoSidedIdeal.opOrderIso.monotone hKL.2
    · rw [← op_list_prod]
      exact hIeq ▸ TwoSidedIdeal.opOrderIso.monotone hprod

private lemma map_ringEquiv_list_prod {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) :
    ∀ L : List (TwoSidedIdeal A), (L.map (TwoSidedIdeal.map f)).prod = L.prod.map f
  | [] => by
    simp only [List.map_nil, List.prod_nil, TwoSidedIdeal.one_eq_top]
    exact (TwoSidedIdeal.map_top_of_surjective f f.surjective).symm
  | J :: L => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, map_ringEquiv_list_prod f L,
      TwoSidedIdeal.map_mul_of_surjective f f.surjective]

/-- A ring isomorphism preserves and reflects `IsPrimeRich`. -/
theorem isPrimeRich_iff_of_ringEquiv {S : Type*} [Ring S] (e : R ≃+* S) :
    IsPrimeRich R ↔ IsPrimeRich S := by
  rw [isPrimeRich_iff, isPrimeRich_iff]
  refine ⟨fun h J ↦ ?_, fun h I ↦ ?_⟩
  · obtain ⟨L, hL, hprod⟩ := h (J.map e.symm)
    refine ⟨L.map (TwoSidedIdeal.map e), fun Q hQ ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hQ with ⟨K, hK, rfl⟩
      refine ⟨(TwoSidedIdeal.isPrime_map_ringEquiv_iff e).mpr (hL K hK).1, ?_⟩
      simpa [TwoSidedIdeal.map_ringEquiv_map_symm] using TwoSidedIdeal.map_mono e (hL K hK).2
    · rw [map_ringEquiv_list_prod e L]
      simpa [TwoSidedIdeal.map_ringEquiv_map_symm] using TwoSidedIdeal.map_mono e hprod
  · obtain ⟨L, hL, hprod⟩ := h (I.map e)
    refine ⟨L.map (TwoSidedIdeal.map e.symm), fun Q hQ ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hQ with ⟨K, hK, rfl⟩
      refine ⟨(TwoSidedIdeal.isPrime_map_ringEquiv_iff e.symm).mpr (hL K hK).1, ?_⟩
      simpa [TwoSidedIdeal.map_ringEquiv_symm_map] using TwoSidedIdeal.map_mono e.symm (hL K hK).2
    · rw [map_ringEquiv_list_prod e.symm L]
      simpa [TwoSidedIdeal.map_ringEquiv_symm_map] using TwoSidedIdeal.map_mono e.symm hprod

private lemma sup_mul_sup_le_of_mul_le {I A B : TwoSidedIdeal R} (hAB : A * B ≤ I) :
    (I ⊔ A) * (I ⊔ B) ≤ I := by
  refine TwoSidedIdeal.mul_le.mpr fun x hx y hy ↦ ?_
  rcases TwoSidedIdeal.mem_sup.mp hx with ⟨i₁, hi₁, a, ha, rfl⟩
  rcases TwoSidedIdeal.mem_sup.mp hy with ⟨i₂, hi₂, b, hb, rfl⟩
  have hexp : (i₁ + a) * (i₂ + b) = i₁ * (i₂ + b) + a * i₂ + a * b := by
    rw [add_mul, mul_add a i₂ b, ← add_assoc]
  rw [hexp]
  exact I.add_mem (I.add_mem (I.mul_mem_right _ _ hi₁) (I.mul_mem_left _ _ hi₂))
    (hAB (TwoSidedIdeal.mul_mem_mul ha hb))

/-- Every left Noetherian ring is prime rich. -/
theorem isPrimeRich_of_isNoetherianRing [IsNoetherianRing R] : IsPrimeRich R := by
  rw [isPrimeRich_iff]
  have hwf_ideal : WellFounded (fun L₁ L₂ : Ideal R ↦ L₂ < L₁) := wellFounded_gt
  have hwf : WellFounded (fun J I : TwoSidedIdeal R ↦ I < J) :=
    Subrelation.wf
      (fun {J I} (h : I < J) ↦ lt_of_le_of_ne (TwoSidedIdeal.asIdeal.monotone h.le)
        fun heq ↦ h.ne (TwoSidedIdeal.asIdeal_injective heq))
      (InvImage.wf TwoSidedIdeal.asIdeal hwf_ideal)
  intro I
  induction I using hwf.induction with
  | h I ih =>
    by_cases htop : I = ⊤
    · subst htop
      exact ⟨[], fun _ hQ ↦ False.elim (List.not_mem_nil hQ), by simp [TwoSidedIdeal.one_eq_top]⟩
    · by_cases hP : I.IsPrime
      · exact ⟨[I], fun Q hQ ↦ by rw [List.mem_singleton.mp hQ]; exact ⟨hP, le_rfl⟩, by simp⟩
      · have hnot : ¬ ∀ ⦃A B : TwoSidedIdeal R⦄, A * B ≤ I → A ≤ I ∨ B ≤ I :=
          fun hall ↦ hP (TwoSidedIdeal.isPrime_iff.mpr ⟨htop, hall⟩)
        push Not at hnot
        rcases hnot with ⟨A, B, hAB, hA, hB⟩
        have hIA : I < I ⊔ A :=
          lt_of_le_of_ne le_sup_left fun heq ↦ hA (le_sup_right.trans heq.symm.le)
        have hIB : I < I ⊔ B :=
          lt_of_le_of_ne le_sup_left fun heq ↦ hB (le_sup_right.trans heq.symm.le)
        obtain ⟨L₁, hL₁, hprod₁⟩ := ih (I ⊔ A) hIA
        obtain ⟨L₂, hL₂, hprod₂⟩ := ih (I ⊔ B) hIB
        refine ⟨L₁ ++ L₂, fun Q hQ ↦ ?_, ?_⟩
        · rcases List.mem_append.mp hQ with hQ₁ | hQ₂
          · exact ⟨(hL₁ Q hQ₁).1, le_sup_left.trans (hL₁ Q hQ₁).2⟩
          · exact ⟨(hL₂ Q hQ₂).1, le_sup_left.trans (hL₂ Q hQ₂).2⟩
        · rw [List.prod_append]
          exact (TwoSidedIdeal.mul_le_mul hprod₁ hprod₂).trans (sup_mul_sup_le_of_mul_le hAB)

/-- Every right Noetherian ring (`[IsNoetherianRing Rᵐᵒᵖ]`) is prime rich. -/
theorem isPrimeRich_of_isRightNoetherianRing [IsNoetherianRing Rᵐᵒᵖ] : IsPrimeRich R :=
  isPrimeRich_mulOpposite_iff.mp isPrimeRich_of_isNoetherianRing

end PrimeRichNoetherian

section PrimeRichCharacterizations

variable {R : Type*} [Ring R]

/-- If a finite list `L` of prime two-sided ideals of `R` satisfies `L.prod = ⊥`, then every
minimal prime of `R` is a minimal element of `L`. -/
theorem minimalPrimes_bot_subset_minimal_of_list_prod_eq_bot {L : List (TwoSidedIdeal R)}
    (hL : ∀ P ∈ L, P.IsPrime) (hprod : L.prod = ⊥) :
    (⊥ : TwoSidedIdeal R).minimalPrimes ⊆ {P : TwoSidedIdeal R | Minimal (· ∈ L) P} :=
  (TwoSidedIdeal.minimalPrimes_bot_eq_minimal_of_list_prod_eq_bot hL hprod).subset

/-- If a finite list `L` of prime two-sided ideals of `R` satisfies `L.prod = ⊥`, then
`(⊥ : TwoSidedIdeal R).minimalPrimes` equals the minimal elements of `L`, is finite, and has
cardinality at most `L.length`. -/
theorem minimalPrimes_bot_of_list_prod_eq_bot {L : List (TwoSidedIdeal R)}
    (hL : ∀ P ∈ L, P.IsPrime) (hprod : L.prod = ⊥) :
    (⊥ : TwoSidedIdeal R).minimalPrimes = {P : TwoSidedIdeal R | Minimal (· ∈ L) P} ∧
      (⊥ : TwoSidedIdeal R).minimalPrimes.Finite ∧
      (⊥ : TwoSidedIdeal R).minimalPrimes.ncard ≤ L.length :=
  ⟨TwoSidedIdeal.minimalPrimes_bot_eq_minimal_of_list_prod_eq_bot hL hprod,
    TwoSidedIdeal.minimalPrimes_bot_finite_of_list_prod_eq_bot hL hprod,
    TwoSidedIdeal.ncard_minimalPrimes_bot_le_of_list_prod_eq_bot hL hprod⟩

/-- Every two-sided ideal of a prime-rich ring has only finitely many minimal prime ideals above
it. -/
theorem IsPrimeRich.minimalPrimes_finite (hR : IsPrimeRich R) (I : TwoSidedIdeal R) :
    I.minimalPrimes.Finite := by
  obtain ⟨L, hL, hprod⟩ := hR.exists_list_isPrime_prod_le I
  exact TwoSidedIdeal.minimalPrimes_finite_of_list_prod_le hL hprod

/-- Every prime-rich ring has only finitely many minimal prime two-sided ideals. -/
theorem IsPrimeRich.minimalPrimes_bot_finite (hR : IsPrimeRich R) :
    (⊥ : TwoSidedIdeal R).minimalPrimes.Finite :=
  hR.minimalPrimes_finite ⊥

private lemma primeRadical_bot_quotient_eq_map (I : TwoSidedIdeal R) :
    (⊥ : TwoSidedIdeal (R ⧸ I)).primeRadical =
      I.primeRadical.map (TwoSidedIdeal.Quotient.mk I) := by
  let π := TwoSidedIdeal.Quotient.mk I
  have hsurj := TwoSidedIdeal.Quotient.mk_surjective I
  refine le_antisymm (fun y hy ↦ ?_) (TwoSidedIdeal.span_le.mpr ?_)
  · obtain ⟨x, rfl⟩ := hsurj y
    refine TwoSidedIdeal.subset_span ⟨x, TwoSidedIdeal.mem_primeRadical_iff.mpr fun P hP hIP ↦ ?_,
      rfl⟩
    have hcom := TwoSidedIdeal.comap_map_eq_self_of_ker_le π hsurj
      ((TwoSidedIdeal.Quotient.ker_mk I).trans_le hIP)
    have hPbar : (P.map π).IsPrime := by
      rw [← TwoSidedIdeal.comap_isPrime_iff_of_surjective π hsurj, hcom]
      exact hP
    have hx_map : π x ∈ P.map π :=
      TwoSidedIdeal.mem_primeRadical_iff.mp hy (P.map π) hPbar bot_le
    exact hcom ▸ (TwoSidedIdeal.mem_comap π).mpr hx_map
  · rintro _ ⟨x, hx, rfl⟩
    refine TwoSidedIdeal.mem_primeRadical_iff.mpr fun Q hQ _ ↦ ?_
    have hQP : (Q.comap π).IsPrime :=
      (TwoSidedIdeal.comap_isPrime_iff_of_surjective π hsurj).mpr hQ
    have hIQ : I ≤ Q.comap π := fun z hz ↦ (TwoSidedIdeal.mem_comap π).mpr <| by
      rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hz]; exact Q.zero_mem
    exact (TwoSidedIdeal.mem_comap π).mp (TwoSidedIdeal.mem_primeRadical_iff.mp hx _ hQP hIQ)

private lemma map_pow_succ_of_surjective {A B F : Type*} [Ring A] [Ring B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] (f : F) (hf : Function.Surjective f) (J : TwoSidedIdeal A) :
    ∀ k : ℕ, (J.map f) ^ (k + 1) = (J ^ (k + 1)).map f
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ (J.map f) (k + 1), map_pow_succ_of_surjective f hf J k,
      ← TwoSidedIdeal.map_mul_of_surjective f hf, ← pow_succ J (k + 1)]

private lemma pow_length_le_list_prod (J : TwoSidedIdeal R) :
    ∀ {L : List (TwoSidedIdeal R)}, (∀ Q ∈ L, J ≤ Q) → J ^ L.length ≤ L.prod
  | [], _ => by simp
  | Q :: L, hL => by
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact TwoSidedIdeal.mul_le_mul (hL Q List.mem_cons_self)
      (pow_length_le_list_prod J fun K hK ↦ hL K (List.mem_cons_of_mem Q hK))

private lemma pow_mono_twoSidedIdeal {A B : TwoSidedIdeal R} (h : A ≤ B) :
    ∀ n : ℕ, A ^ n ≤ B ^ n
  | 0 => le_rfl
  | n + 1 => by
    rw [pow_succ', pow_succ']
    exact TwoSidedIdeal.mul_le_mul h (pow_mono_twoSidedIdeal h n)

private lemma list_replicate_flatten_prod (L₀ : List (TwoSidedIdeal R)) :
    ∀ n : ℕ, (List.replicate n L₀).flatten.prod = L₀.prod ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.prod_append,
      list_replicate_flatten_prod L₀ n, pow_succ']

private lemma list_prod_le_of_mem_local {Q : TwoSidedIdeal R} :
    ∀ {L : List (TwoSidedIdeal R)}, Q ∈ L → L.prod ≤ Q
  | [], h => False.elim (List.not_mem_nil h)
  | K :: L, h => by
    rw [List.prod_cons]
    exact (List.mem_cons.mp h).elim (fun hQK ↦ hQK ▸ TwoSidedIdeal.mul_le_left)
      fun hL ↦ TwoSidedIdeal.mul_le_right.trans (list_prod_le_of_mem_local hL)

private lemma exists_minimalPrimes_list_of_pow_le {I : TwoSidedIdeal R}
    (hfin : I.minimalPrimes.Finite) {n : ℕ} (hpow : I.primeRadical ^ n ≤ I) :
    ∃ L : List (TwoSidedIdeal R), (∀ P ∈ L, P ∈ I.minimalPrimes) ∧ L.prod ≤ I := by
  classical
  let L₀ : List (TwoSidedIdeal R) := hfin.toFinset.toList
  have hL₀_le : L₀.prod ≤ I.primeRadical := by
    rw [TwoSidedIdeal.primeRadical_eq_sInf_minimalPrimes]
    exact le_sInf fun P hP ↦
      list_prod_le_of_mem_local (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hP))
  refine ⟨(List.replicate n L₀).flatten, fun P hP ↦ ?_, ?_⟩
  · rcases List.mem_flatten.mp hP with ⟨M, hM, hPM⟩
    rw [List.eq_of_mem_replicate hM] at hPM
    exact hfin.mem_toFinset.mp (Finset.mem_toList.mp hPM)
  · rw [list_replicate_flatten_prod]
    exact (pow_mono_twoSidedIdeal hL₀_le n).trans hpow

/-- A ring `R` is prime rich if and only if every two-sided ideal `I` contains a finite product of
minimal primes over `I`. -/
theorem isPrimeRich_iff_forall_exists_minimalPrimes_prod_le :
    IsPrimeRich R ↔
      ∀ I : TwoSidedIdeal R,
        ∃ L : List (TwoSidedIdeal R), (∀ P ∈ L, P ∈ I.minimalPrimes) ∧ L.prod ≤ I := by
  refine ⟨fun hR I ↦ ?_, fun h ↦ isPrimeRich_iff.mpr fun I ↦ ?_⟩
  · obtain ⟨L₁, hL₁, hprod₁⟩ := hR.exists_list_isPrime_prod_le I
    exact exists_minimalPrimes_list_of_pow_le (hR.minimalPrimes_finite I)
      ((pow_length_le_list_prod I.primeRadical fun Q hQ ↦
        TwoSidedIdeal.primeRadical_le_of_isPrime (hL₁ Q hQ).1 (hL₁ Q hQ).2).trans hprod₁)
  · obtain ⟨L, hL, hprod⟩ := h I
    exact ⟨L, fun P hP ↦ ⟨TwoSidedIdeal.isPrime_of_mem_minimalPrimes (hL P hP),
      TwoSidedIdeal.le_of_mem_minimalPrimes (hL P hP)⟩, hprod⟩

/-- A ring `R` is prime rich if and only if for every two-sided ideal `I`, `I.minimalPrimes` is
finite and the prime radical of `R ⧸ I` is nilpotent. -/
theorem isPrimeRich_iff_forall_minimalPrimes_finite_and_isNilpotent_primeRadical :
    IsPrimeRich R ↔
      ∀ I : TwoSidedIdeal R,
        I.minimalPrimes.Finite ∧ IsNilpotent (⊥ : TwoSidedIdeal (R ⧸ I)).primeRadical := by
  refine ⟨fun hR I ↦ ⟨hR.minimalPrimes_finite I, ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨L, hL, hprod⟩ := hR.exists_list_isPrime_prod_le I
    have hrad_pow : I.primeRadical ^ (L.length + 1) ≤ I := by
      rw [pow_succ]
      exact TwoSidedIdeal.mul_le_left.trans
        ((pow_length_le_list_prod I.primeRadical fun Q hQ ↦
          TwoSidedIdeal.primeRadical_le_of_isPrime (hL Q hQ).1 (hL Q hQ).2).trans hprod)
    refine ⟨L.length + 1, ?_⟩
    rw [primeRadical_bot_quotient_eq_map I,
      map_pow_succ_of_surjective _ (TwoSidedIdeal.Quotient.mk_surjective I)
        I.primeRadical L.length,
      TwoSidedIdeal.zero_eq_bot, eq_bot_iff, TwoSidedIdeal.map, TwoSidedIdeal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact (TwoSidedIdeal.mem_bot _).mpr (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hrad_pow hx))
  · rw [isPrimeRich_iff_forall_exists_minimalPrimes_prod_le]
    intro I
    obtain ⟨hfin, ⟨n, hn⟩⟩ := h I
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [pow_zero, TwoSidedIdeal.one_eq_top, TwoSidedIdeal.zero_eq_bot] at hn
      have hItop : I = ⊤ := by
        rw [← TwoSidedIdeal.one_mem_iff, ← TwoSidedIdeal.Quotient.eq_zero_iff_mem,
          ← TwoSidedIdeal.mem_bot]
        exact hn ▸ TwoSidedIdeal.mem_top (R ⧸ I)
      subst hItop
      exact ⟨[], fun _ hP ↦ False.elim (List.not_mem_nil hP), by simp [TwoSidedIdeal.one_eq_top]⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [primeRadical_bot_quotient_eq_map I,
        map_pow_succ_of_surjective _ (TwoSidedIdeal.Quotient.mk_surjective I) I.primeRadical k,
        TwoSidedIdeal.zero_eq_bot] at hn
      refine exists_minimalPrimes_list_of_pow_le hfin (n := k + 1) fun x hx ↦ ?_
      rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← TwoSidedIdeal.mem_bot, ← hn]
      exact TwoSidedIdeal.subset_span ⟨x, hx, rfl⟩

variable (R) in
/-- Three-way equivalence characterizing prime-rich rings via products of minimal primes and via
finiteness of minimal primes together with nilpotence of quotient prime radicals. -/
theorem isPrimeRich_tfae :
    List.TFAE [
      IsPrimeRich R,
      ∀ I : TwoSidedIdeal R,
        ∃ L : List (TwoSidedIdeal R), (∀ P ∈ L, P ∈ I.minimalPrimes) ∧ L.prod ≤ I,
      ∀ I : TwoSidedIdeal R,
        I.minimalPrimes.Finite ∧ IsNilpotent (⊥ : TwoSidedIdeal (R ⧸ I)).primeRadical] := by
  tfae_have 1 ↔ 2 := isPrimeRich_iff_forall_exists_minimalPrimes_prod_le
  tfae_have 1 ↔ 3 := isPrimeRich_iff_forall_minimalPrimes_finite_and_isNilpotent_primeRadical
  tfae_finish

/-- In any prime-rich ring `R`, the prime radical of every quotient `R ⧸ I` is nilpotent. -/
theorem IsPrimeRich.isNilpotent_primeRadical_quotient (hR : IsPrimeRich R) (I : TwoSidedIdeal R) :
    IsNilpotent (⊥ : TwoSidedIdeal (R ⧸ I)).primeRadical :=
  ((isPrimeRich_iff_forall_minimalPrimes_finite_and_isNilpotent_primeRadical.mp hR) I).2

/-- In any prime-rich ring `R`, the prime radical `(⊥ : TwoSidedIdeal R).primeRadical` is
nilpotent. -/
theorem IsPrimeRich.isNilpotent_primeRadical_bot (hR : IsPrimeRich R) :
    IsNilpotent (⊥ : TwoSidedIdeal R).primeRadical := by
  obtain ⟨L, hL, hprod⟩ := hR.exists_list_isPrime_prod_le ⊥
  refine ⟨L.length, ?_⟩
  rw [TwoSidedIdeal.zero_eq_bot, eq_bot_iff]
  exact (pow_length_le_list_prod (⊥ : TwoSidedIdeal R).primeRadical fun Q hQ ↦
    TwoSidedIdeal.primeRadical_le_of_isPrime (hL Q hQ).1 bot_le).trans hprod

/-- In any left Noetherian ring `R`, `(⊥ : TwoSidedIdeal R).primeRadical` is nilpotent. -/
theorem isNilpotent_primeRadical_bot_of_isNoetherianRing [IsNoetherianRing R] :
    IsNilpotent (⊥ : TwoSidedIdeal R).primeRadical :=
  isPrimeRich_of_isNoetherianRing.isNilpotent_primeRadical_bot

/-- In any right Noetherian ring `R` (`[IsNoetherianRing Rᵐᵒᵖ]`),
`(⊥ : TwoSidedIdeal R).primeRadical` is nilpotent. -/
theorem isNilpotent_primeRadical_bot_of_isRightNoetherianRing [IsNoetherianRing Rᵐᵒᵖ] :
    IsNilpotent (⊥ : TwoSidedIdeal R).primeRadical :=
  isPrimeRich_of_isRightNoetherianRing.isNilpotent_primeRadical_bot

/-- Every left Noetherian ring has only finitely many minimal prime two-sided ideals. -/
theorem minimalPrimes_bot_finite_of_isNoetherianRing [IsNoetherianRing R] :
    (⊥ : TwoSidedIdeal R).minimalPrimes.Finite :=
  isPrimeRich_of_isNoetherianRing.minimalPrimes_bot_finite

/-- Every right Noetherian ring (`[IsNoetherianRing Rᵐᵒᵖ]`) has only finitely many minimal prime
two-sided ideals. -/
theorem minimalPrimes_bot_finite_of_isRightNoetherianRing [IsNoetherianRing Rᵐᵒᵖ] :
    (⊥ : TwoSidedIdeal R).minimalPrimes.Finite :=
  isPrimeRich_of_isRightNoetherianRing.minimalPrimes_bot_finite

end PrimeRichCharacterizations

section IdealPreservingDenominators

section Ring

variable {R : Type*} [Ring R]

/-- Every Ore submonoid contained in `Subring.center R` respects the ideal structure of `R`. -/
theorem respectsIdealStructure_of_subset_center {S : Submonoid R} [OreSet S]
    (hcent : (S : Set R) ⊆ Subring.center R) : RespectsIdealStructure S := by
  rw [respectsIdealStructure_iff_forall_mul_mem]
  intro I r s hs hrs
  exact ⟨s, hs, by rwa [← (Subring.mem_center_iff.mp (hcent hs)) r]⟩

/-- Every left denominator set contained in `Subring.center R` is ideal-preserving. -/
theorem isIdealPreservingLeftDenomSet_of_subset_center {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) (hcent : (S : Set R) ⊆ Subring.center R) :
    IsIdealPreservingLeftDenomSet S :=
  let _ := hS.oreSet
  (isIdealPreservingLeftDenomSet_iff hS).mpr (respectsIdealStructure_of_subset_center hcent)

/-- If `R[S⁻¹]` is left Noetherian, then `S` respects the ideal structure of `R` (and hence
respects prime ideals). -/
theorem respectsIdealStructure_of_isNoetherianRing_oreLocalization {S : Submonoid R} [OreSet S]
    [IsNoetherianRing R[S⁻¹]] : RespectsIdealStructure S := by
  rw [respectsIdealStructure_iff]
  intro I
  by_contra hnot
  exact (not_isNoetherianRing_of_not_mapLeftIdeal_isTwoSided hnot).2 inferInstance

/-- If `hS : IsLeftDenominatorSet S` has a left Noetherian Ore localization `R[S⁻¹]`, then `S` is
an ideal-preserving left denominator set. -/
theorem isIdealPreservingLeftDenomSet_of_isNoetherianRing_oreLocalization {S : Submonoid R}
    (hS : IsLeftDenominatorSet S)
    (hnoeth : let _ := hS.oreSet; IsNoetherianRing R[S⁻¹]) :
    IsIdealPreservingLeftDenomSet S :=
  let _ := hS.oreSet
  (isIdealPreservingLeftDenomSet_iff hS).mpr
    respectsIdealStructure_of_isNoetherianRing_oreLocalization

/-- Over a left Noetherian ring `R`, every Ore set respects the ideal structure of `R`. -/
theorem respectsIdealStructure_of_isNoetherianRing [IsNoetherianRing R] (S : Submonoid R)
    [OreSet S] : RespectsIdealStructure S :=
  respectsIdealStructure_of_isNoetherianRing_oreLocalization (S := S)

variable (R) in
/-- Every left Noetherian ring is an ipl-ring (`IsIPLRing R`). -/
theorem isIPLRing_of_isNoetherianRing [IsNoetherianRing R] : IsIPLRing R :=
  isIPLRing_iff.mpr fun _ hS ↦
    isIdealPreservingLeftDenomSet_of_isNoetherianRing_oreLocalization hS
      (let _ := hS.oreSet; inferInstance)

end Ring

section CommRing

/-- Over a commutative ring `R`, every Ore set respects the ideal structure of `R`. -/
theorem respectsIdealStructure_of_commRing {R : Type*} [CommRing R] (S : Submonoid R) [OreSet S] :
    RespectsIdealStructure S :=
  respectsIdealStructure_of_subset_center (S := S)
    fun s _ ↦ Subring.mem_center_iff.mpr fun r ↦ mul_comm r s

/-- Every commutative ring is an ipl-ring (`IsIPLRing R`). -/
theorem isIPLRing_of_commRing (R : Type*) [CommRing R] : IsIPLRing R :=
  isIPLRing_iff.mpr fun _ hS ↦
    let _ := hS.oreSet
    (isIdealPreservingLeftDenomSet_iff hS).mpr (respectsIdealStructure_of_commRing _)

end CommRing

end IdealPreservingDenominators

section MinimalPrimesPrimeRichLocalization

variable {R : Type*} [Ring R]

/-- Extension map sending a minimal prime `P ∈ minDisjoint R S` to the two-sided ideal
$S^{-1}P$ of `R[S⁻¹]` when `S` respects prime ideals. -/
def extMinDisjoint {S : Submonoid R} [OreSet S] (hresp : RespectsPrimeIdeals S)
    (P : minDisjoint R S) : TwoSidedIdeal R[S⁻¹] :=
  mapTwoSidedIdeal S P.1 (respectsPrimeIdeals_iff.mp hresp P.1 (isPrime_of_mem_minDisjoint P.2))

theorem extMinDisjoint_def {S : Submonoid R} [OreSet S] (hresp : RespectsPrimeIdeals S) :
    extMinDisjoint hresp = fun P : minDisjoint R S ↦
      mapTwoSidedIdeal S P.1
        (respectsPrimeIdeals_iff.mp hresp P.1 (isPrime_of_mem_minDisjoint P.2)) := by
  unfold extMinDisjoint; rfl

@[simp, grind =]
theorem extMinDisjoint_apply {S : Submonoid R} [OreSet S] (hresp : RespectsPrimeIdeals S)
    (P : minDisjoint R S) :
    extMinDisjoint hresp P =
      mapTwoSidedIdeal S P.1
        (respectsPrimeIdeals_iff.mp hresp P.1 (isPrime_of_mem_minDisjoint P.2)) := by
  unfold extMinDisjoint; rfl

private lemma mapLeftIdeal_list_prod_isTwoSided {S : Submonoid R} [OreSet S] :
    ∀ {L : List (TwoSidedIdeal R)},
      (∀ Q ∈ L, (mapLeftIdeal S Q.asIdeal).IsTwoSided) →
        (mapLeftIdeal S L.prod.asIdeal).IsTwoSided
  | [], _ => by
    rw [List.prod_nil, TwoSidedIdeal.one_eq_top, TwoSidedIdeal.top_asIdeal, mapLeftIdeal_top]
    infer_instance
  | Q :: L, hL => by
    rw [List.prod_cons]
    exact mapTwoSidedIdeal_mul_isTwoSided S Q L.prod (hL Q List.mem_cons_self)
      (mapLeftIdeal_list_prod_isTwoSided fun K hK ↦ hL K (List.mem_cons_of_mem Q hK))

private lemma exists_mem_list_mapTwoSidedIdeal_le_of_isPrime {S : Submonoid R} [OreSet S]
    {M : TwoSidedIdeal R[S⁻¹]} (hM : M.IsPrime) :
    ∀ {L : List (TwoSidedIdeal R)}
      (hL : ∀ Q ∈ L, (mapLeftIdeal S Q.asIdeal).IsTwoSided),
      mapTwoSidedIdeal S L.prod (mapLeftIdeal_list_prod_isTwoSided hL) ≤ M →
        ∃ (Q : TwoSidedIdeal R) (hQ : Q ∈ L), mapTwoSidedIdeal S Q (hL Q hQ) ≤ M
  | [], hL, hle => by
    have h1 : (1 : R[S⁻¹]) ∈ mapTwoSidedIdeal S [].prod (mapLeftIdeal_list_prod_isTwoSided hL) :=
      (mem_mapTwoSidedIdeal_iff _ _ _).mpr
        ⟨1, 1, by simp [TwoSidedIdeal.one_eq_top], OreLocalization.one_def⟩
    exact False.elim (hM.ne_top (M.one_mem_iff.mp (hle h1)))
  | Q :: L, hL, hle => by
    have hQ2 := hL Q List.mem_cons_self
    have hL2 : ∀ K ∈ L, (mapLeftIdeal S K.asIdeal).IsTwoSided :=
      fun K hK ↦ hL K (List.mem_cons_of_mem Q hK)
    have hmul : mapTwoSidedIdeal S Q hQ2 *
        mapTwoSidedIdeal S L.prod (mapLeftIdeal_list_prod_isTwoSided hL2) ≤ M := by
      rw [mapTwoSidedIdeal_mul S Q L.prod hQ2 (mapLeftIdeal_list_prod_isTwoSided hL2)]
      exact hle
    rcases hM.le_or_le hmul with hQM | hLM
    · exact ⟨Q, List.mem_cons_self, hQM⟩
    · obtain ⟨K, hKL, hKM⟩ := exists_mem_list_mapTwoSidedIdeal_le_of_isPrime hM hL2 hLM
      exact ⟨K, List.mem_cons_of_mem Q hKL, hKM⟩

/-- Minimal primes of `R[S⁻¹]` over a prime-rich ring `R` at a left denominator set `S` that
respects prime ideals and maps each `P ∈ minDisjoint R S` to a prime ideal of `R[S⁻¹]`. -/
theorem minimalPrimes_oreLocalization_of_isPrimeRich (hR : IsPrimeRich R) {S : Submonoid R}
    [OreSet S] (hS : IsLeftDenominatorSet S) (hresp : RespectsPrimeIdeals S)
    (hspec : ∀ P : minDisjoint R S, (extMinDisjoint hresp P).IsPrime) :
    (minDisjoint R S).Finite ∧
      (⊥ : TwoSidedIdeal R).minimalPrimes.Finite ∧
      1 ≤ (minDisjoint R S).ncard ∧
      (minDisjoint R S).ncard ≤ (⊥ : TwoSidedIdeal R).minimalPrimes.ncard ∧
      (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes =
        {Q | Minimal (· ∈ Set.range (extMinDisjoint hresp)) Q} ∧
      (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes.Finite ∧
      (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes.ncard ≤ (minDisjoint R S).ncard := by
  have hfin_bot : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite := hR.minimalPrimes_bot_finite
  have hfin_disj : (minDisjoint R S).Finite :=
    hfin_bot.subset (minDisjoint_subset_minimalPrimes S)
  have hle_bot : (minDisjoint R S).ncard ≤ (⊥ : TwoSidedIdeal R).minimalPrimes.ncard :=
    Set.ncard_le_ncard (minDisjoint_subset_minimalPrimes S) hfin_bot
  let ℐ : Set (TwoSidedIdeal R[S⁻¹]) := Set.range (extMinDisjoint hresp)
  have hsub : (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes ⊆ {Q | Minimal (· ∈ ℐ) Q} := by
    intro Q hQ
    have hQp : Q.IsPrime := TwoSidedIdeal.isPrime_of_mem_minimalPrimes hQ
    obtain ⟨L, hL, hprod⟩ := hR.exists_list_isPrime_prod_le (contractTwoSidedIdeal S Q)
    have hL2 : ∀ K ∈ L, (mapLeftIdeal S K.asIdeal).IsTwoSided :=
      fun K hK ↦ respectsPrimeIdeals_iff.mp hresp K (hL K hK).1
    have hprod_le : mapTwoSidedIdeal S L.prod (mapLeftIdeal_list_prod_isTwoSided hL2) ≤ Q :=
      (mapTwoSidedIdeal_mono S hprod _ (mapLeftIdeal_contractTwoSidedIdeal_isTwoSided S Q)).trans
        (mapTwoSidedIdeal_contractTwoSidedIdeal S Q).le
    obtain ⟨Pᵢ, hPᵢL, hPᵢQ⟩ := exists_mem_list_mapTwoSidedIdeal_le_of_isPrime hQp hL2 hprod_le
    obtain ⟨P, hPmin, hPPᵢ⟩ :=
      TwoSidedIdeal.exists_mem_minimalPrimes_le (I := ⊥) (hL Pᵢ hPᵢL).1 bot_le
    have hP2 : (mapLeftIdeal S P.asIdeal).IsTwoSided :=
      respectsPrimeIdeals_iff.mp hresp P (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hPmin)
    have hPQ : mapTwoSidedIdeal S P hP2 ≤ Q :=
      (mapTwoSidedIdeal_mono S hPPᵢ hP2 (hL2 Pᵢ hPᵢL)).trans hPᵢQ
    have hdisj : Disjoint (P : Set R) (S : Set R) := by
      by_contra hndisj
      have htop : mapLeftIdeal S P.asIdeal = ⊤ :=
        (mapLeftIdeal_eq_top_iff_not_disjoint S P.asIdeal).mpr hndisj
      refine hQp.ne_top (top_unique fun w _ ↦ ?_)
      have hw : w ∈ mapLeftIdeal S P.asIdeal := htop ▸ Submodule.mem_top
      rcases (mem_mapLeftIdeal_iff S).mp hw with ⟨a, s, ha, rfl⟩
      exact hPQ ((mem_mapTwoSidedIdeal_iff S P hP2).mpr
        ⟨a, s, TwoSidedIdeal.mem_asIdeal.mp ha, rfl⟩)
    let Psub : minDisjoint R S := ⟨P, mem_minDisjoint_iff.mpr ⟨hPmin, hdisj⟩⟩
    have hPeq : extMinDisjoint hresp Psub = Q :=
      TwoSidedIdeal.eq_of_mem_minimalPrimes_of_le hQ (hspec Psub) bot_le hPQ
    refine ⟨⟨Psub, hPeq⟩, ?_⟩
    rintro K ⟨P', rfl⟩ hKQ
    exact (TwoSidedIdeal.eq_of_mem_minimalPrimes_of_le hQ (hspec P') bot_le hKQ).symm.le
  have heq : (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes = {Q | Minimal (· ∈ ℐ) Q} := by
    refine Set.Subset.antisymm hsub fun Q hQmin ↦ ?_
    rcases hQmin.prop with ⟨P, rfl⟩
    refine TwoSidedIdeal.mem_minimalPrimes_bot_iff.mpr ⟨hspec P, fun K hK hKQ ↦ ?_⟩
    obtain ⟨M, hM, hMK⟩ := TwoSidedIdeal.exists_mem_minimalPrimes_le (I := ⊥) hK bot_le
    have hle : extMinDisjoint hresp P ≤ M := hQmin.le_of_le (hsub hM).prop (hMK.trans hKQ)
    exact le_antisymm hKQ (hle.trans hMK)
  have _ : Finite (minDisjoint R S) := hfin_disj.to_subtype
  have hfin_range : ℐ.Finite := Set.finite_range _
  have hfin_loc : (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes.Finite :=
    heq ▸ hfin_range.subset fun _ h ↦ h.prop
  have hncard_loc : (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes.ncard ≤ (minDisjoint R S).ncard := by
    classical
    let g : TwoSidedIdeal R → TwoSidedIdeal R[S⁻¹] := fun P ↦
      if h : P ∈ minDisjoint R S then extMinDisjoint hresp ⟨P, h⟩ else ⊥
    have hℐ_img : ℐ = g '' minDisjoint R S := by
      ext Q
      simp only [ℐ, Set.mem_range, Set.mem_image, Subtype.exists]
      refine ⟨fun ⟨P, hP, hPQ⟩ ↦ ⟨P, hP, ?_⟩, fun ⟨P, hP, hPQ⟩ ↦ ⟨P, hP, ?_⟩⟩
      · dsimp only [g]; split_ifs; exact hPQ
      · dsimp only [g] at hPQ; split_ifs at hPQ; exact hPQ
    calc
      (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes.ncard
        ≤ ℐ.ncard := heq ▸ Set.ncard_le_ncard (fun _ h ↦ h.prop) hfin_range
      _ = (g '' minDisjoint R S).ncard := congrArg Set.ncard hℐ_img
      _ ≤ (minDisjoint R S).ncard := Set.ncard_image_le hfin_disj
  have _ : Nontrivial R[S⁻¹] := OreLocalization.nontrivial_iff.mpr hS.isLeftOreSet.zero_notMem
  obtain ⟨Q₀, hQ₀⟩ := TwoSidedIdeal.minimalPrimes_bot_nonempty (R := R[S⁻¹])
  rcases (hsub hQ₀).prop with ⟨P₀, _⟩
  have hpos : 1 ≤ (minDisjoint R S).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hfin_disj).mpr ⟨P₀.1, P₀.2⟩)
  exact ⟨hfin_disj, hfin_bot, hpos, hle_bot, heq, hfin_loc, hncard_loc⟩

/-- Under the hypotheses of `minimalPrimes_oreLocalization_of_isPrimeRich`, the minimal primes of
`R[S⁻¹]` coincide with `{S⁻¹P | P ∈ minDisjoint R S}` if and only if those extended ideals form an
antichain. -/
theorem minimalPrimes_oreLocalization_eq_range_iff_isAntichain (hR : IsPrimeRich R)
    {S : Submonoid R} [OreSet S] (hS : IsLeftDenominatorSet S) (hresp : RespectsPrimeIdeals S)
    (hspec : ∀ P : minDisjoint R S, (extMinDisjoint hresp P).IsPrime) :
    (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes = Set.range (extMinDisjoint hresp) ↔
      IsAntichain (· ≤ ·) (Set.range (extMinDisjoint hresp)) := by
  rw [(minimalPrimes_oreLocalization_of_isPrimeRich hR hS hresp hspec).2.2.2.2.1]
  let ℐ := Set.range (extMinDisjoint hresp)
  refine ⟨fun h Q₁ h₁ Q₂ h₂ hne hle ↦ hne ?_, fun h ↦ ?_⟩
  · have h₂' : Minimal (· ∈ ℐ) Q₂ := by
      have : Q₂ ∈ {Q | Minimal (· ∈ ℐ) Q} := h.symm ▸ h₂
      exact this
    exact le_antisymm hle (h₂'.le_of_le h₁ hle)
  · refine Set.Subset.antisymm (fun _ hQ ↦ hQ.prop) fun Q hQ ↦ ⟨hQ, fun K hK hKQ ↦ ?_⟩
    by_contra hnot
    exact h hK hQ (fun heq ↦ hnot heq.symm.le) hKQ

/-- When `R` is prime rich, `S` respects prime ideals, and `saturateTwoSidedIdeal S P` is finitely
generated as a right ideal for every `P ∈ minDisjoint R S`, the minimal primes of `R[S⁻¹]` are
precisely `{S⁻¹P | P ∈ minDisjoint R S}` and `extMinDisjoint` is injective. -/
theorem minimalPrimes_oreLocalization_eq_range_of_fg (hR : IsPrimeRich R) {S : Submonoid R}
    [OreSet S] (hS : IsLeftDenominatorSet S) (hresp : RespectsPrimeIdeals S)
    (hfg : ∀ P ∈ minDisjoint R S, (saturateTwoSidedIdeal S P).op.asIdeal.FG) :
    (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes = Set.range (extMinDisjoint hresp) ∧
      Function.Injective (extMinDisjoint hresp) := by
  have hsat : ∀ P : minDisjoint R S, saturateTwoSidedIdeal S P.1 = P.1 := fun P ↦
    saturateTwoSidedIdeal_eq_self_of_fg (isPrime_of_mem_minDisjoint P.2)
      (disjoint_of_mem_minDisjoint P.2) (hfg P.1 P.2)
  have hspec : ∀ P : minDisjoint R S, (extMinDisjoint hresp P).IsPrime := fun P ↦
    mapTwoSidedIdeal_isPrime_of_saturate_eq (isPrime_of_mem_minDisjoint P.2) (hsat P) _
  have hle_imp_eq : ∀ P₁ P₂ : minDisjoint R S,
      extMinDisjoint hresp P₁ ≤ extMinDisjoint hresp P₂ → P₁ = P₂ := by
    intro P₁ P₂ hle
    have hcle := contractTwoSidedIdeal_mono S hle
    rw [extMinDisjoint_apply, extMinDisjoint_apply, contractTwoSidedIdeal_mapTwoSidedIdeal,
      contractTwoSidedIdeal_mapTwoSidedIdeal, hsat P₁, hsat P₂] at hcle
    exact Subtype.ext (TwoSidedIdeal.eq_of_mem_minimalPrimes_of_le
      (mem_minimalPrimes_of_mem_minDisjoint P₂.2) (isPrime_of_mem_minDisjoint P₁.2) bot_le hcle)
  have hanti : IsAntichain (· ≤ ·) (Set.range (extMinDisjoint hresp)) := by
    rintro _ ⟨P₁, rfl⟩ _ ⟨P₂, rfl⟩ hne hle
    exact hne (congrArg (extMinDisjoint hresp) (hle_imp_eq P₁ P₂ hle))
  exact ⟨(minimalPrimes_oreLocalization_eq_range_iff_isAntichain hR hS hresp hspec).mpr hanti,
    fun P₁ P₂ heq ↦ hle_imp_eq P₁ P₂ heq.le⟩

/-- Canonical bijection `minDisjoint R S ≃ (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes` when `R` is
prime rich, `S` respects prime ideals, and each `saturateTwoSidedIdeal S P` (`P ∈ minDisjoint R S`)
is finitely generated as a right ideal. -/
def minDisjointEquivMinimalPrimesOfFG (hR : IsPrimeRich R) {S : Submonoid R} [OreSet S]
    (hS : IsLeftDenominatorSet S) (hresp : RespectsPrimeIdeals S)
    (hfg : ∀ P ∈ minDisjoint R S, (saturateTwoSidedIdeal S P).op.asIdeal.FG) :
    minDisjoint R S ≃ (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes where
  toFun P := ⟨extMinDisjoint hresp P,
    (minimalPrimes_oreLocalization_eq_range_of_fg hR hS hresp hfg).1.symm ▸ ⟨P, rfl⟩⟩
  invFun Q := ⟨contractTwoSidedIdeal S Q.1, by
    have hQ : Q.1 ∈ Set.range (extMinDisjoint hresp) :=
      (minimalPrimes_oreLocalization_eq_range_of_fg hR hS hresp hfg).1 ▸ Q.2
    rcases hQ with ⟨P, hPQ⟩
    rw [← hPQ, extMinDisjoint_apply, contractTwoSidedIdeal_mapTwoSidedIdeal,
      saturateTwoSidedIdeal_eq_self_of_fg (isPrime_of_mem_minDisjoint P.2)
        (disjoint_of_mem_minDisjoint P.2) (hfg P.1 P.2)]
    exact P.2⟩
  left_inv P := Subtype.ext <| by
    dsimp only
    rw [extMinDisjoint_apply, contractTwoSidedIdeal_mapTwoSidedIdeal,
      saturateTwoSidedIdeal_eq_self_of_fg (isPrime_of_mem_minDisjoint P.2)
        (disjoint_of_mem_minDisjoint P.2) (hfg P.1 P.2)]
  right_inv Q := Subtype.ext (mapTwoSidedIdeal_contractTwoSidedIdeal S Q.1)

@[simp, grind =]
theorem minDisjointEquivMinimalPrimesOfFG_apply (hR : IsPrimeRich R) {S : Submonoid R} [OreSet S]
    (hS : IsLeftDenominatorSet S) (hresp : RespectsPrimeIdeals S)
    (hfg : ∀ P ∈ minDisjoint R S, (saturateTwoSidedIdeal S P).op.asIdeal.FG)
    (P : minDisjoint R S) :
    (minDisjointEquivMinimalPrimesOfFG hR hS hresp hfg P : TwoSidedIdeal R[S⁻¹]) =
      extMinDisjoint hresp P := by
  unfold minDisjointEquivMinimalPrimesOfFG; rfl

@[simp, grind =]
theorem minDisjointEquivMinimalPrimesOfFG_symm_apply (hR : IsPrimeRich R) {S : Submonoid R}
    [OreSet S] (hS : IsLeftDenominatorSet S) (hresp : RespectsPrimeIdeals S)
    (hfg : ∀ P ∈ minDisjoint R S, (saturateTwoSidedIdeal S P).op.asIdeal.FG)
    (Q : (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes) :
    ((minDisjointEquivMinimalPrimesOfFG hR hS hresp hfg).symm Q : TwoSidedIdeal R) =
      contractTwoSidedIdeal S Q.1 := by
  unfold minDisjointEquivMinimalPrimesOfFG; rfl

/-- If `R` is right Noetherian and `R[S⁻¹]` is left Noetherian for a left denominator set `S`,
then `S` respects the ideal structure of `R`, `(minDisjoint R S).Nonempty`, and the minimal primes
of `R[S⁻¹]` are `{S⁻¹P | P ∈ minDisjoint R S}` with equal finite cardinalities. -/
theorem minimalPrimes_oreLocalization_of_isRightNoetherian [IsNoetherianRing Rᵐᵒᵖ]
    {S : Submonoid R} [OreSet S] (hS : IsLeftDenominatorSet S) [IsNoetherianRing R[S⁻¹]] :
    RespectsIdealStructure S ∧
      (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes =
        Set.range (extMinDisjoint
          respectsIdealStructure_of_isNoetherianRing_oreLocalization.respectsPrimeIdeals) ∧
      (minDisjoint R S).Nonempty ∧
      (minDisjoint R S).Finite ∧
      (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes.ncard = (minDisjoint R S).ncard := by
  have hR : IsPrimeRich R := isPrimeRich_of_isRightNoetherianRing
  have hI : RespectsIdealStructure S := respectsIdealStructure_of_isNoetherianRing_oreLocalization
  have hfg : ∀ P ∈ minDisjoint R S, (saturateTwoSidedIdeal S P).op.asIdeal.FG :=
    fun _ _ ↦ IsNoetherian.noetherian _
  have heq := (minimalPrimes_oreLocalization_eq_range_of_fg hR hS hI.respectsPrimeIdeals hfg).1
  let e := minDisjointEquivMinimalPrimesOfFG hR hS hI.respectsPrimeIdeals hfg
  have _ : Nontrivial R[S⁻¹] := OreLocalization.nontrivial_iff.mpr hS.isLeftOreSet.zero_notMem
  obtain ⟨Q₀, hQ₀⟩ := TwoSidedIdeal.minimalPrimes_bot_nonempty (R := R[S⁻¹])
  exact ⟨hI, heq, ⟨(e.symm ⟨Q₀, hQ₀⟩).1, (e.symm ⟨Q₀, hQ₀⟩).2⟩,
    hR.minimalPrimes_bot_finite.subset (minDisjoint_subset_minimalPrimes S),
    (Set.ncard_congr' e).symm⟩

/-- Canonical bijection `minDisjoint R S ≃ (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes` when `R` is
right Noetherian and `R[S⁻¹]` is left Noetherian. -/
def minDisjointEquivMinimalPrimesOfNoetherian [IsNoetherianRing Rᵐᵒᵖ] {S : Submonoid R}
    [OreSet S] (hS : IsLeftDenominatorSet S) [IsNoetherianRing R[S⁻¹]] :
    minDisjoint R S ≃ (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes :=
  minDisjointEquivMinimalPrimesOfFG isPrimeRich_of_isRightNoetherianRing hS
    respectsIdealStructure_of_isNoetherianRing_oreLocalization.respectsPrimeIdeals
    fun _ _ ↦ IsNoetherian.noetherian _

/-- Specialization of `minimalPrimes_oreLocalization_of_isRightNoetherian` to regular left
denominator sets (`IsLeftDenominatorSetWithAss S ⊥`). -/
theorem minimalPrimes_oreLocalization_of_isRightNoetherian_withAss_bot [IsNoetherianRing Rᵐᵒᵖ]
    {S : Submonoid R} [OreSet S] (hS : IsLeftDenominatorSetWithAss S ⊥)
    [IsNoetherianRing R[S⁻¹]] :
    (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes =
      Set.range (extMinDisjoint
        respectsIdealStructure_of_isNoetherianRing_oreLocalization.respectsPrimeIdeals) ∧
      (minDisjoint R S).Nonempty := by
  obtain ⟨hDen, _⟩ := isLeftDenominatorSetWithAss_iff.mp hS
  have h := minimalPrimes_oreLocalization_of_isRightNoetherian hDen
  exact ⟨h.2.1, h.2.2.1⟩

/-- Specialization of `minimalPrimes_oreLocalization_of_isRightNoetherian` to two-sided Noetherian
rings (`[IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]`). -/
theorem minimalPrimes_oreLocalization_of_isTwoSidedNoetherian [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] {S : Submonoid R} [OreSet S] (hS : IsLeftDenominatorSet S) :
    (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes =
      Set.range (extMinDisjoint
        respectsIdealStructure_of_isNoetherianRing_oreLocalization.respectsPrimeIdeals) ∧
      (minDisjoint R S).Nonempty ∧
      (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes.ncard = (minDisjoint R S).ncard := by
  have h := minimalPrimes_oreLocalization_of_isRightNoetherian hS
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩

end MinimalPrimesPrimeRichLocalization

section Witnesses

private lemma isPrimeRich_zmod6 : IsPrimeRich (ZMod 6) := by
  let P₂ : TwoSidedIdeal (ZMod 6) := (Ideal.span {(2 : ZMod 6)}).toTwoSided
  let P₃ : TwoSidedIdeal (ZMod 6) := (Ideal.span {(3 : ZMod 6)}).toTwoSided
  have hP₂ : P₂.IsPrime := TwoSidedIdeal.isPrime_of_mem_minimalPrimes (I := ⊥)
    (TwoSidedIdeal.minimalPrimes_bot_zmod_six.symm ▸ Set.mem_insert _ _)
  have hP₃ : P₃.IsPrime := TwoSidedIdeal.isPrime_of_mem_minimalPrimes (I := ⊥)
    (TwoSidedIdeal.minimalPrimes_bot_zmod_six.symm ▸ Or.inr rfl)
  have h32 : (3 : ZMod 6) - 2 = 1 := by decide
  have h4 : ((4 : ℕ) : ZMod 6) = 2 * 2 := by decide
  have h52 : (5 : ZMod 6) + 2 = 1 := by decide
  have h44 : (4 : ZMod 6) + 4 = 2 := by decide
  have h53 : (5 : ZMod 6) + 3 = 2 := by decide
  have h5 : -(5 : ZMod 6) = 1 := by decide
  have h23 : (2 : ZMod 6) * 3 = 0 := by decide
  refine isPrimeRich_iff.mpr fun I ↦ ?_
  by_cases h1 : (1 : ZMod 6) ∈ I
  · have htop : I = ⊤ := I.one_mem_iff.mp h1
    exact ⟨[], by simp, by simp [htop]⟩
  by_cases h2 : (2 : ZMod 6) ∈ I
  · refine ⟨[P₂], fun Q hQ ↦ ?_, ?_⟩
    · rw [List.mem_singleton.mp hQ]
      refine ⟨hP₂, fun x hx ↦ ?_⟩
      have hlt := ZMod.val_lt x
      rw [← ZMod.natCast_zmod_val x] at hx ⊢
      interval_cases x.val
      · exact P₂.zero_mem
      · exact False.elim (h1 hx)
      · exact Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl)
      · exact False.elim (h1 (h32 ▸ I.sub_mem hx h2))
      · rw [h4]
        exact P₂.mul_mem_right 2 2 (Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl))
      · exact False.elim (h1 (h52 ▸ I.add_mem hx h2))
    · simp only [List.prod_cons, List.prod_nil, mul_one]
      intro x hx
      rcases Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx) with ⟨c, rfl⟩
      exact I.mul_mem_right 2 c h2
  by_cases h3 : (3 : ZMod 6) ∈ I
  · refine ⟨[P₃], fun Q hQ ↦ ?_, ?_⟩
    · rw [List.mem_singleton.mp hQ]
      refine ⟨hP₃, fun x hx ↦ ?_⟩
      have hlt := ZMod.val_lt x
      rw [← ZMod.natCast_zmod_val x] at hx ⊢
      interval_cases x.val
      · exact P₃.zero_mem
      · exact False.elim (h1 hx)
      · exact False.elim (h2 hx)
      · exact Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl)
      · exact False.elim (h2 (h44 ▸ I.add_mem hx hx))
      · exact False.elim (h2 (h53 ▸ I.add_mem hx h3))
    · simp only [List.prod_cons, List.prod_nil, mul_one]
      intro x hx
      rcases Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx) with ⟨c, rfl⟩
      exact I.mul_mem_right 3 c h3
  have hbot : I = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have hlt := ZMod.val_lt x
    rw [← ZMod.natCast_zmod_val x] at hx ⊢
    interval_cases x.val
    · exact (⊥ : TwoSidedIdeal (ZMod 6)).zero_mem
    · exact False.elim (h1 hx)
    · exact False.elim (h2 hx)
    · exact False.elim (h3 hx)
    · exact False.elim (h2 (h44 ▸ I.add_mem hx hx))
    · exact False.elim (h1 (h5 ▸ I.neg_mem hx))
  subst hbot
  refine ⟨[P₂, P₃], fun Q hQ ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl
    · exact ⟨hP₂, bot_le⟩
    · exact ⟨hP₃, bot_le⟩
  · rw [List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    refine TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ ?_
    rcases Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp ha) with ⟨u, rfl⟩
    rcases Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hb) with ⟨v, rfl⟩
    have hzero : (2 * u) * (3 * v) = 0 := by
      rw [mul_assoc, ← mul_assoc u 3 v, mul_comm u 3, ← mul_assoc, ← mul_assoc, h23,
        zero_mul, zero_mul]
    rw [hzero]
    exact (⊥ : TwoSidedIdeal (ZMod 6)).zero_mem

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition 1.2
(`minimalPrimes_oreLocalization_eq_range_of_fg`) on the non-regular Ore localization of
$\mathbb{Z}/6\mathbb{Z}$ at $S = \{2^k\}$, where $\mathrm{ass}_l(S) = (3) \ne 0$,
$|\min(\mathbb{Z}/6\mathbb{Z})| = 2$, and $\min(\mathbb{Z}/6\mathbb{Z}, S) = \{(3)\}$. -/
theorem witness_prop_1_2_zmod6 :
    let S := Submonoid.powers (2 : ZMod 6)
    let hS := isDenominatorSet_powers_two_zmod6.isLeftDenominatorSet
    let _ := hS.oreSet
    ∃ (_ : IsPrimeRich (ZMod 6)) (hresp : RespectsPrimeIdeals S)
      (_ : ∀ P ∈ minDisjoint (ZMod 6) S, (saturateTwoSidedIdeal S P).op.asIdeal.FG),
      IsLeftDenominatorSet S ∧
      leftAssocIdeal hS.satisfiesLeftOre = TwoSidedIdeal.span {(3 : ZMod 6)} ∧
      leftAssocIdeal hS.satisfiesLeftOre ≠ ⊥ ∧
      (⊥ : TwoSidedIdeal (ZMod 6)).minimalPrimes.ncard = 2 ∧
      minDisjoint (ZMod 6) S = {(Ideal.span {(3 : ZMod 6)}).toTwoSided} ∧
      (⊥ : TwoSidedIdeal (ZMod 6)[S⁻¹]).minimalPrimes = Set.range (extMinDisjoint hresp) ∧
      Function.Injective (extMinDisjoint hresp) := by
  classical
  intro S hS _
  have hfg : ∀ P ∈ minDisjoint (ZMod 6) S, (saturateTwoSidedIdeal S P).op.asIdeal.FG :=
    fun P _ ↦ ⟨((Finset.univ : Finset (ZMod 6)).image MulOpposite.op).filter
      (· ∈ (saturateTwoSidedIdeal S P).op.asIdeal), le_antisymm
        (Ideal.span_le.mpr fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        fun x hx ↦ Ideal.subset_span (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨x.unop, Finset.mem_univ _, MulOpposite.op_unop x⟩, hx⟩)⟩
  refine ⟨isPrimeRich_zmod6,
    (respectsIdealStructure_of_commRing S).respectsPrimeIdeals,
    hfg, hS,
    leftAssocIdeal_powers_two_zmod6_eq_span_three, ?_,
    TwoSidedIdeal.ncard_minimalPrimes_bot_zmod_six, minDisjoint_powers_two_zmod6,
    minimalPrimes_oreLocalization_eq_range_of_fg isPrimeRich_zmod6 hS
      (respectsIdealStructure_of_commRing S).respectsPrimeIdeals hfg⟩
  rw [leftAssocIdeal_powers_two_zmod6_eq_span_three]
  intro hbot
  have h3 : (3 : ZMod 6) ∈ (⊥ : TwoSidedIdeal (ZMod 6)) :=
    hbot ▸ TwoSidedIdeal.subset_span (Set.mem_singleton (3 : ZMod 6))
  exact absurd ((TwoSidedIdeal.mem_bot (ZMod 6)).mp h3) (by decide)

end Witnesses

end Papers.arxiv_2312_17299
