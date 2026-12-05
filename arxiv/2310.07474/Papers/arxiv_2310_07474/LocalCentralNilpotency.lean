module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.GeneralizedNilpotency

/-!
# Local Central Nilpotency, Chief Factors, and Hypercentral Intersections

Second part of Section 4 (`\label{sec:nilp}`, lines 482–533) of arXiv:2310.07474:
Theorem `\label{locallnilp}` on minimal ideals and maximal subbraces of locally centrally nilpotent
skew left braces, Corollary `\label{localezetanilp}` ($\mathbf{L}$-centrally nilpotent implies
$\zeta$-nilpotent), the Remark on $\mathbf{L}\mathfrak{Z} = \mathfrak{Z}$ for braces with central
chief factors, Lemma `\label{dontworry}` on nontrivial intersections with the center in
hypercentral braces, and Corollary `\label{cor:caract_nil-chieffact}` characterizing central
nilpotency and hypercentrality via chief series.

## Main declarations and source correspondence

- `main.tex` (arXiv:2310.07474):
  - **Theorem `\label{locallnilp}`** (lines 482–499):
    `IsLocallyCentrallyNilpotent.minimalIdeal_le_center`,
    `IsLocallyCentrallyNilpotent.minimalIdeal_prime_card`,
    `IsLocallyCentrallyNilpotent.maximalSubbrace_isIdeal`,
    `IsLocallyCentrallyNilpotent.derivedIdeal_le_maximalSubbrace`.
  - **Corollary `\label{localezetanilp}`** (lines 506–508):
    `IsLocallyCentrallyNilpotent.isZetaNilpotent`.
  - **Remark ($\mathbf{L}\mathfrak{Z} = \mathfrak{Z}$, lines 511–517)**:
    `HasCentralChiefFactors`, `HasCentralChiefFactors.of_surjective`,
    `hasCentralChiefFactors_of_local`, `hasCentralChiefFactors_iff_local`.
  - **Lemma `\label{dontworry}`** (lines 524–529): `IsHypercentral.inf_center_ne_bot`.
  - **Corollary `\label{cor:caract_nil-chieffact}`** (lines 531–533):
    `isCentrallyNilpotent_iff_chiefSeries_isCFactor`,
    `isHypercentral_iff_ascendingChiefSeries_isCFactor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

universe u

/-! ### 1. Theorem `\label{locallnilp}`: Minimal Ideals and Maximal Subbraces -/

section LocalCentralNilpotency

variable {A : Type*} [SkewLeftBrace A]

private lemma mem_sSup_chain_subbrace_iff {𝒮 : Set (Subbrace A)}
    (hchain : IsChain (· ≤ ·) 𝒮) (hne : 𝒮.Nonempty) {a : A} :
    a ∈ sSup 𝒮 ↔ ∃ K ∈ 𝒮, a ∈ K := by
  let U : Subbrace A :=
    { carrier := {x : A | ∃ K ∈ 𝒮, x ∈ K}
      zero_mem' := hne.elim fun K hK ↦ ⟨K, hK, zero_mem K⟩
      add_mem' := fun ⟨K₁, h₁, ha⟩ ⟨K₂, h₂, hb⟩ ↦ (hchain.total h₁ h₂).elim
        (fun h ↦ ⟨K₂, h₂, add_mem (h ha) hb⟩) (fun h ↦ ⟨K₁, h₁, add_mem ha (h hb)⟩)
      neg_mem' := fun ⟨K, hK, ha⟩ ↦ ⟨K, hK, neg_mem ha⟩
      mul_mem' := fun ⟨K₁, h₁, ha⟩ ⟨K₂, h₂, hb⟩ ↦ (hchain.total h₁ h₂).elim
        (fun h ↦ ⟨K₂, h₂, mul_mem (h ha) hb⟩) (fun h ↦ ⟨K₁, h₁, mul_mem ha (h hb)⟩)
      inv_mem' := fun ⟨K, hK, ha⟩ ↦ ⟨K, hK, inv_mem ha⟩ }
  have hU : sSup 𝒮 = U :=
    le_antisymm (sSup_le fun K hK _ hx ↦ ⟨K, hK, hx⟩) (fun _ ⟨K, hK, hx⟩ ↦ le_sSup hK hx)
  exact SetLike.ext_iff.mp hU a

private lemma exists_witness_of_not_mem_center {I : Ideal A} {x : A}
    (hx : x ∈ I) (hnc : x ∉ center A) :
    ∃ b c : A, c ≠ 0 ∧ c ∈ I ∧
      ∀ (S : Subbrace A) (hxS : x ∈ S), b ∈ S →
        ∃ hcS : c ∈ S,
          (⟨c, hcS⟩ : S) ∈ idealCommutator (Ideal.closure ({⟨x, hxS⟩} : Set S)) ⊤ ∧
          ∀ r : ℕ, (⟨x, hxS⟩ : S) ∈ upperCentralSeries S (r + 1) →
            (⟨c, hcS⟩ : S) ∈ upperCentralSeries S r := by
  rw [mem_center_iff_star_eq_zero] at hnc
  by_cases h1 : ∀ b : A, star x b = 0
  · by_cases h2 : ∀ b : A, star b x = 0
    · have h3 : ¬ ∀ b : A, x + b - x - b = 0 := fun h3 ↦ hnc ⟨h1, h2, h3⟩
      push Not at h3; obtain ⟨b, hb⟩ := h3
      refine ⟨b, x + b - x - b, hb, ?_, fun S hxS hbS ↦ ?_⟩
      · exact (by simp [sub_eq_add_neg, add_assoc] : x + b - x - b = x + (b + (-x) + -b)) ▸
          add_mem hx (I.add_conj_mem (neg_mem hx) b)
      · have hcS : x + b - x - b ∈ S := sub_mem (sub_mem (add_mem hxS hbS) hxS) hbS
        have hEq : (⟨x + b - x - b, hcS⟩ : S) =
            (⟨x, hxS⟩ : S) + ⟨b, hbS⟩ - ⟨x, hxS⟩ - ⟨b, hbS⟩ :=
          S.subtype_injective (by simp [S.subtype.map_sub, Subbrace.subtype_apply])
        refine ⟨hcS, ?_, fun r hr ↦ by
          rw [hEq]; exact (mem_upperCentralSeries_succ_iff.mp hr).2.2 ⟨b, hbS⟩⟩
        rw [hEq]; exact addComm_mem_idealCommutator
          (Ideal.subset_closure rfl) (Ideal.mem_top (⟨b, hbS⟩ : S))
    · push Not at h2; obtain ⟨b, hb⟩ := h2
      refine ⟨b, star b x, hb, I.star_mem_left b hx, fun S hxS hbS ↦ ?_⟩
      have hEq : (⟨star b x, S.star_mem hbS hxS⟩ : S) = star ⟨b, hbS⟩ ⟨x, hxS⟩ :=
        S.subtype_injective (by simp [Subbrace.subtype_apply])
      refine ⟨S.star_mem hbS hxS, ?_, fun r hr ↦ by
        rw [hEq]; exact (mem_upperCentralSeries_succ_iff.mp hr).2.1 ⟨b, hbS⟩⟩
      rw [hEq]; exact star_mem_idealCommutator_right
        (Ideal.subset_closure rfl) (Ideal.mem_top (⟨b, hbS⟩ : S))
  · push Not at h1; obtain ⟨b, hb⟩ := h1
    refine ⟨b, star x b, hb, I.star_mem_right hx b, fun S hxS hbS ↦ ?_⟩
    have hEq : (⟨star x b, S.star_mem hxS hbS⟩ : S) = star ⟨x, hxS⟩ ⟨b, hbS⟩ :=
      S.subtype_injective (by simp [Subbrace.subtype_apply])
    refine ⟨S.star_mem hxS hbS, ?_, fun r hr ↦ by
      rw [hEq]; exact (mem_upperCentralSeries_succ_iff.mp hr).1 ⟨b, hbS⟩⟩
    rw [hEq]; exact star_mem_idealCommutator_left
      (Ideal.subset_closure rfl) (Ideal.mem_top (⟨b, hbS⟩ : S))

private lemma prime_card_of_minimal_le_center {I : Ideal A}
    (hI : IsAtom I) (hIc : I ≤ center A) : Nat.Prime (Nat.card I) := by
  have hmin : Ideal.IsMinimal I := Ideal.isAtom_iff_isMinimal.mp hI
  have hadd_dich : ∀ H : AddSubgroup I, H = ⊥ ∨ H = ⊤ := fun H ↦ by
    let H' : AddSubgroup A := H.map I.subtype.toAddMonoidHom
    have hH'_le : ∀ {x : A}, x ∈ H' → x ∈ I := by rintro _ ⟨y, _, rfl⟩; exact y.2
    let K : Ideal A :=
      { carrier := (H' : Set A), zero_mem' := H'.zero_mem, add_mem' := H'.add_mem
        neg_mem' := H'.neg_mem
        mul_mem' := fun {x y} hx hy ↦ by
          rw [(mem_center_iff_eq.mp (hIc (hH'_le hx)) y).1]; exact H'.add_mem hx hy
        inv_mem' := fun {x} hx ↦ (inv_eq_of_mul_eq_one_right <| by
          rw [(mem_center_iff_eq.mp (hIc (hH'_le hx)) (-x)).1, add_neg_cancel, one_eq_zero]) ▸
            H'.neg_mem hx
        add_normal' := fun n hn g ↦ by
          rw [((mem_center_iff.mp (hIc (hH'_le hn))).2.1 g).symm, add_assoc, add_neg_cancel,
            add_zero]; exact hn
        lambda_mem' := fun g x hx ↦ by
          have hs := (mem_center_iff_star_eq_zero.mp (hIc (hH'_le hx))).2.1 g
          rw [star_eq_lambdaFun_sub] at hs; exact (sub_eq_zero.mp hs).symm ▸ hx
        star_right_mem' := fun u hu g ↦ by
          rw [(mem_center_iff_star_eq_zero.mp (hIc (hH'_le hu))).1 g]; exact H'.zero_mem }
    rcases hmin.2 K (fun _ hx ↦ hH'_le hx) with hbot | htop
    · exact Or.inl (eq_bot_iff.mpr fun y hy ↦ AddSubgroup.mem_bot.mpr
        (Subtype.ext (Ideal.mem_bot.mp (hbot ▸ (⟨y, hy, rfl⟩ : (y : A) ∈ K)))))
    · refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
      rcases AddSubgroup.mem_map.mp (show (y : A) ∈ K from htop.symm ▸ y.2) with ⟨z, hz, hzy⟩
      exact Subtype.ext hzy ▸ hz
  obtain ⟨a, ha⟩ : ∃ a : I, a ≠ 0 := by
    by_contra hall; push Not at hall
    exact hmin.1 (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (congrArg Subtype.val (hall ⟨x, hx⟩)))
  have hzmult_top : ∀ {x : I}, x ≠ 0 → AddSubgroup.zmultiples x = ⊤ := fun {x} hx ↦
    (hadd_dich (AddSubgroup.zmultiples x)).resolve_left fun hbot ↦
      hx (AddSubgroup.mem_bot.mp (hbot ▸ AddSubgroup.mem_zmultiples x))
  have hzsmul_natAbs : ∀ (z : ℤ), z • a = 0 → z.natAbs • a = 0 := fun z hz ↦ by
    rcases Int.natAbs_eq z with h | h
    · exact (natCast_zsmul a z.natAbs).symm.trans (h ▸ hz)
    · have h' : (-(z.natAbs : ℤ)) • a = 0 := h ▸ hz
      rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at h'; exact h'
  have hfin : IsOfFinAddOrder a := by
    by_contra hinf
    have h2ne : (2 : ℕ) • a ≠ 0 := fun h2 ↦
      hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, h2⟩)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((hzmult_top h2ne).symm ▸ AddSubgroup.mem_top a)
    have hsub : (k * 2 - 1) • a = 0 := by
      rw [sub_zsmul, one_zsmul, mul_zsmul, add_neg_eq_zero]
      exact (congrArg (k • ·) (natCast_zsmul a 2)).trans hk
    exact hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨_, Int.natAbs_pos.mpr (by omega), hzsmul_natAbs _ hsub⟩)
  set p := addOrderOf a
  have hp_pos : 0 < p := addOrderOf_pos_iff.mpr hfin
  have hcard : Nat.card I = p := by
    let e : Fin p ≃ I := Equiv.ofBijective (fun k : Fin p ↦ k.1 • a)
      ⟨fun j k hjk ↦ by
        dsimp only at hjk
        wlog hle : j.1 ≤ k.1 generalizing j k
        · exact (this k j hjk.symm (le_of_not_ge hle)).symm
        have hsub : (k.1 - j.1) • a = 0 := add_right_cancel <| by
          rw [← add_nsmul, Nat.sub_add_cancel hle, ← hjk, zero_add]
        have h0 := Nat.eq_zero_of_dvd_of_lt (addOrderOf_dvd_of_nsmul_eq_zero hsub) (by omega)
        exact Fin.ext (by omega),
       fun x ↦ by
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp
          ((hzmult_top ha).symm ▸ AddSubgroup.mem_top x)
        have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_pos
        refine ⟨⟨(k % (p : ℤ)).toNat, by have := Int.emod_lt_of_pos k hpZ; omega⟩, ?_⟩
        have hdiv : k = (p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ) := (Int.mul_ediv_add_emod k p).symm
        have hpa : (p : ℤ) • a = 0 := by rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero a
        calc ((k % (p : ℤ)).toNat : ℕ) • a
            = (k % (p : ℤ)) • a := by
              rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg k hpZ.ne')]
          _ = ((p : ℤ) * (k / (p : ℤ))) • a + (k % (p : ℤ)) • a := by
              rw [mul_comm, mul_zsmul, hpa, zsmul_zero, zero_add]
          _ = k • a := by rw [← add_zsmul, ← hdiv]⟩
    rw [Nat.card_congr e.symm, Nat.card_fin]
  rw [hcard, Nat.prime_def]
  refine ⟨?_, fun d hd ↦ ?_⟩
  · by_contra hlt
    have hp1 : p = 1 := by omega
    have h1 : (1 : ℕ) • a = 0 := hp1 ▸ addOrderOf_nsmul_eq_zero a
    exact ha (by simpa using h1)
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · left
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hp_pos.ne' (zero_dvd_iff.mp (h0 ▸ hd))
      have hda_ne : d • a ≠ 0 := fun hda ↦
        (Nat.le_of_dvd hd_pos (addOrderOf_dvd_of_nsmul_eq_zero hda)).not_gt
          (lt_of_le_of_ne (Nat.le_of_dvd hp_pos hd) hdp)
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
        ((hzmult_top hda_ne).symm ▸ AddSubgroup.mem_top a)
      have hsub : (k * (d : ℤ) - 1) • a = 0 := by
        rw [sub_zsmul, one_zsmul, mul_zsmul, natCast_zsmul, add_neg_eq_zero]; exact hk
      have hpZ_dvd : (p : ℤ) ∣ k * (d : ℤ) - 1 :=
        Int.natCast_dvd.mpr (addOrderOf_dvd_of_nsmul_eq_zero (hzsmul_natAbs _ hsub))
      have hdZ_one : (d : ℤ) ∣ 1 := by
        simpa using dvd_sub (dvd_mul_left (d : ℤ) k)
          ((Int.natCast_dvd_natCast.mpr hd).trans hpZ_dvd)
      exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdZ_one)

/-- **Theorem `\label{locallnilp}` (1)** (centrality): every minimal ideal of a locally centrally
nilpotent skew left brace is contained in the center. -/
theorem IsLocallyCentrallyNilpotent.minimalIdeal_le_center (hA : IsLocallyCentrallyNilpotent A)
    {I : Ideal A} (hI : IsAtom I) : I ≤ center A := by
  classical
  by_contra hnot
  obtain ⟨x, hxI, hnc⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  obtain ⟨b, c, hc_ne, hcI, hcb⟩ := exists_witness_of_not_mem_center hxI hnc
  have hcl_eq : Ideal.closure ({c} : Set A) = I :=
    (Ideal.isAtom_iff_isMinimal.mp hI).2 _ (Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr hcI))
      |>.resolve_left fun hbot ↦
        hc_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_closure (Set.mem_singleton c)))
  obtain ⟨s, F, hxF, hs_sub, _, hFfg, hx_clF⟩ := mem_ideal_closure_iff_exists_fg (hcl_eq ▸ hxI)
  let S : Subbrace A := F ⊔ Subbrace.closure ({b, c} : Set A)
  have hFS : F ≤ S := le_sup_left
  have hbS : b ∈ S := (le_sup_right : Subbrace.closure ({b, c} : Set A) ≤ S)
    (Subbrace.subset_closure (by simp))
  have hxS : x ∈ S := hFS hxF
  have hSnil : IsCentrallyNilpotent S :=
    (isLocallyCentrallyNilpotent_iff A).mp hA S (hFfg.sup (isFGSubbrace_iff.mpr ⟨{b, c}, by simp⟩))
  obtain ⟨hcS, hc_comm, hc_step⟩ := hcb S hxS hbS
  let x' : S := ⟨x, hxS⟩; let c' : S := ⟨c, hcS⟩
  let ι : SkewLeftBraceHom F S :=
    { toFun := fun y ↦ ⟨y.1, hFS y.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hx'_cl : x' ∈ Ideal.closure ({c'} : Set S) :=
    (Ideal.closure_le.mpr fun y hy ↦
      Ideal.subset_closure (Set.mem_singleton_iff.mpr
        (Subtype.ext (Set.mem_singleton_iff.mp (hs_sub hy)))) :
      Ideal.closure ({y : F | y.1 ∈ s} : Set F) ≤ (Ideal.closure ({c'} : Set S)).comap ι) hx_clF
  let J : Ideal S := Ideal.closure ({x'} : Set S)
  have hc'_mem_J : c' ∈ J := idealCommutator_le_left J ⊤ hc_comm
  have hJ_eq_c : J = Ideal.closure ({c'} : Set S) :=
    le_antisymm (Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr hx'_cl))
      (Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr hc'_mem_J))
  obtain ⟨m, hm⟩ := (isCentrallyNilpotent_iff S).mp hSnil
  let P : Set ℕ := {i : ℕ | J ≤ upperCentralSeries S i}
  let k : ℕ := sInf P
  have hk_mem : J ≤ upperCentralSeries S k := Nat.sInf_mem (s := P) ⟨m, show J ≤ _ from hm ▸ le_top⟩
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by
    rw [h0, upperCentralSeries_zero] at hk_mem
    exact hc_ne (congrArg Subtype.val (Ideal.mem_bot.mp (hk_mem hc'_mem_J)))
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
  have hr_not : ¬ J ≤ upperCentralSeries S r := fun hle ↦ by
    have hkr : k ≤ r := Nat.sInf_le (s := P) hle; omega
  have hkr1 : J ≤ upperCentralSeries S (r + 1) := by rw [show r + 1 = k by omega]; exact hk_mem
  have hc'_r : c' ∈ upperCentralSeries S r := hc_step r (hkr1 (Ideal.subset_closure rfl))
  exact hr_not (hJ_eq_c.symm ▸ Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr hc'_r))

/-- **Theorem `\label{locallnilp}` (1)** (prime order): every minimal ideal of a locally centrally
nilpotent skew left brace has prime cardinality. -/
theorem IsLocallyCentrallyNilpotent.minimalIdeal_prime_card (hA : IsLocallyCentrallyNilpotent A)
    {I : Ideal A} (hI : IsAtom I) : Nat.Prime (Nat.card I) :=
  prime_card_of_minimal_le_center hI (hA.minimalIdeal_le_center hI)

private lemma mem_subgroup_closure_iff_exists_finset {G : Type*} [Group G] {X : Set G} {g : G} :
    g ∈ Subgroup.closure X ↔
      ∃ s : Finset G, (s : Set G) ⊆ X ∧ g ∈ Subgroup.closure (s : Set G) := by
  classical
  let U : Subgroup G :=
    { carrier := {y : G | ∃ s : Finset G, (s : Set G) ⊆ X ∧ y ∈ Subgroup.closure (s : Set G)}
      one_mem' := ⟨∅, by simp, one_mem _⟩
      mul_mem' := fun ⟨s₁, h₁, hx₁⟩ ⟨s₂, h₂, hx₂⟩ ↦ ⟨s₁ ∪ s₂,
        by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂,
        mul_mem (Subgroup.closure_mono (by simp) hx₁) (Subgroup.closure_mono (by simp) hx₂)⟩
      inv_mem' := fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, inv_mem hx⟩ }
  refine ⟨fun hg ↦ ((Subgroup.closure_le U).mpr fun y hy ↦
      ⟨{y}, by simpa using hy, Subgroup.subset_closure (by simp)⟩) hg,
    fun ⟨s, hs, hg⟩ ↦ Subgroup.closure_mono hs hg⟩

private lemma group_maximal_subgroup_normal_of_locally_nilpotent {G : Type*} [Group G]
    (hloc : ∀ s : Finset G, Group.IsNilpotent (Subgroup.closure (s : Set G)))
    {H : Subgroup G} (hH : IsCoatom H) : H.Normal := by
  classical
  by_contra hnot
  obtain ⟨h, hhH, g, hgh⟩ : ∃ h ∈ H, ∃ g : G, g * h * g⁻¹ ∉ H := by
    by_contra hall; push Not at hall; exact hnot ⟨fun n hn g ↦ hall n hn g⟩
  set x := g * h * g⁻¹
  have htop : Subgroup.closure (insert x (H : Set G)) = ⊤ :=
    hH.2 _ (lt_of_le_of_ne (fun y hy ↦ Subgroup.subset_closure (Or.inr hy)) fun heq ↦
      hgh (heq ▸ Subgroup.subset_closure (Or.inl rfl)))
  obtain ⟨s, hs_sub, hg_s⟩ :=
    mem_subgroup_closure_iff_exists_finset.mp (htop ▸ Subgroup.mem_top g)
  let F : Finset G := insert h (s.erase x)
  have hF_sub : (F : Set G) ⊆ H := fun y hy ↦ by
    simp only [F, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_singleton_iff] at hy
    exact hy.elim (fun hEq ↦ hEq ▸ hhH) fun ⟨hys, hyx⟩ ↦ (hs_sub hys).resolve_left hyx
  let D : Subgroup G := Subgroup.closure (F : Set G)
  let E : Subgroup G := Subgroup.closure ((insert x F : Finset G) : Set G)
  have : Group.IsNilpotent E := hloc (insert x F)
  have hDE : D ≤ E := Subgroup.closure_mono (by simp)
  have hDH : D ≤ H := (Subgroup.closure_le H).mpr hF_sub
  have hxE : x ∈ E := Subgroup.subset_closure (by simp)
  have hgE : g ∈ E := Subgroup.closure_mono (fun y hy ↦ by
    by_cases hyx : y = x <;> simp [F, hy, hyx]) hg_s
  have hhD : h ∈ D := Subgroup.subset_closure (by simp [F])
  let D' : Subgroup E := D.subgroupOf E; let x' : E := ⟨x, hxE⟩
  let 𝒮 : Set (Subgroup E) := {K : Subgroup E | D' ≤ K ∧ x' ∉ K}
  obtain ⟨N, _, hN_max⟩ := zorn_le_nonempty₀ 𝒮 (fun c hc hch K₀ hK₀ ↦
    ⟨sSup c, ⟨(hc hK₀).1.trans (le_sSup hK₀), by
      rw [Subgroup.mem_sSup_of_directedOn ⟨K₀, hK₀⟩ hch.directedOn]
      rintro ⟨K, hKc, hxK⟩; exact (hc hKc).2 hxK⟩, fun K hK ↦ le_sSup hK⟩)
    D' ⟨le_rfl, fun hxD ↦ hgh (hDH hxD)⟩
  have hN_coatom : IsCoatom N := by
    refine ⟨fun htopN ↦ hN_max.1.2 (htopN ▸ Subgroup.mem_top x'), fun K hNK ↦ ?_⟩
    have hxK : x' ∈ K := by
      by_contra hnx; exact hNK.not_ge (hN_max.2 ⟨hN_max.1.1.trans hNK.le, hnx⟩ hNK.le)
    refine eq_top_iff.mpr fun e _ ↦ ?_
    have hE_le : E ≤ K.map E.subtype := (Subgroup.closure_le _).mpr fun y hy ↦ by
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hy
      rcases hy with rfl | hyF
      · exact ⟨x', hxK, rfl⟩
      · have hyD : y ∈ D := Subgroup.subset_closure hyF
        exact ⟨⟨y, hDE hyD⟩, hNK.le (hN_max.1.1 hyD), rfl⟩
    obtain ⟨k, hk, hke⟩ := hE_le e.2; exact Subtype.ext hke ▸ hk
  have hN_norm_top : Subgroup.normalizer (N : Set E) = ⊤ :=
    hN_coatom.2 _ (Group.normalizerCondition_of_isNilpotent N (lt_top_iff_ne_top.mpr hN_coatom.1))
  have hg_norm : (⟨g, hgE⟩ : E) ∈ Subgroup.normalizer (N : Set E) :=
    hN_norm_top ▸ Subgroup.mem_top _
  exact hN_max.1.2 ((Subgroup.mem_normalizer_iff.mp hg_norm ⟨h, hDE hhD⟩).mp (hN_max.1.1 hhD))

private lemma quotient_ideal_eq_top_of_coatom {M : Subbrace A} (hM_coatom : IsCoatom M)
    (hM_ideal : M.IsIdeal) {K : Ideal (A ⧸ (Ideal.ofSubbrace M hM_ideal).toAddSubgroup)}
    (hK : K ≠ ⊥) : K = ⊤ := by
  let Mid : Ideal A := Ideal.ofSubbrace M hM_ideal
  let C : Subbrace A := K.toSubbrace.comap (Ideal.Quotient.mk Mid)
  have hMC : M < C := lt_of_le_of_ne
    (fun y hy ↦ by
      change Ideal.Quotient.mk Mid y ∈ K
      rw [(Ideal.Quotient.mk_eq_zero_iff Mid).mpr hy]; exact zero_mem _)
    fun heq ↦ hK (eq_bot_iff.mpr fun q hq ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective Mid q
      exact Ideal.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff Mid).mpr (show a ∈ M from heq ▸ hq)))
  exact eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective Mid q
    exact show a ∈ C from hM_coatom.2 C hMC ▸ Subbrace.mem_top a

/-- **Theorem `\label{locallnilp}` (2)** (ideality): every maximal subbrace of a locally centrally
nilpotent skew left brace is an ideal. -/
theorem IsLocallyCentrallyNilpotent.maximalSubbrace_isIdeal (hA : IsLocallyCentrallyNilpotent A)
    {M : Subbrace A} (hM : IsMaximalSubbrace M) : M.IsIdeal := by
  classical
  have hM_coatom : IsCoatom M := isMaximalSubbrace_iff.mp hM
  by_cases hstar : starSubgroup (Set.univ : Set A) Set.univ ≤ M.toAddSubgroup
  · have hloc_add : ∀ s : Finset (Multiplicative A),
        Group.IsNilpotent (Subgroup.closure (s : Set (Multiplicative A))) := fun s ↦ by
      let S : Subbrace A := Subbrace.closure ((s.image Multiplicative.toAdd : Finset A) : Set A)
      have : IsCentrallyNilpotent S :=
        (isLocallyCentrallyNilpotent_iff A).mp hA S (isFGSubbrace_iff.mpr ⟨_, rfl⟩)
      have hle : Subgroup.closure (s : Set (Multiplicative A)) ≤ S.toAddSubgroup.toSubgroup :=
        (Subgroup.closure_le _).mpr fun y hy ↦ show y.toAdd ∈ S from Subbrace.subset_closure
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      let f : Subgroup.closure (s : Set (Multiplicative A)) →* Multiplicative S :=
        { toFun := fun y ↦ Multiplicative.ofAdd ⟨y.1.toAdd, hle y.2⟩
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      have hf_inj : Function.Injective f := fun _ _ hxy ↦ Subtype.ext
        (Multiplicative.toAdd.injective (congrArg (fun z : Multiplicative S ↦ z.toAdd.1) hxy))
      exact Subgroup.isNilpotent_of_ker_le_center f fun g hg ↦ Subgroup.mem_center_iff.mpr fun _ ↦
        by rw [hf_inj ((MonoidHom.mem_ker.mp hg).trans f.map_one.symm), one_mul, mul_one]
    have hM_add_coatom : IsCoatom M.toAddSubgroup.toSubgroup := by
      refine ⟨fun htop ↦ hM_coatom.1 (Subbrace.toAddSubgroup_injective <|
          AddSubgroup.toSubgroup.injective (htop.trans (by simp))), fun K hMK ↦ ?_⟩
      let K' : AddSubgroup A := Subgroup.toAddSubgroup' K
      have hlam : ∀ a : A, ∀ y ∈ K', lambdaFun a y ∈ K' := fun a y hy ↦
        (by rw [star_eq_lambdaFun_sub, sub_add_cancel] : lambdaFun a y = star a y + y) ▸
          K'.add_mem (hMK.le (hstar (star_mem_starSubgroup (Set.mem_univ a) (Set.mem_univ y)))) hy
      let T : Subbrace A := Subbrace.ofLambdaInvariant K' hlam
      have hMT : M < T := lt_of_le_of_ne (fun y hy ↦ hMK.le hy) fun heq ↦
        hMK.ne (congrArg (fun U : Subbrace A ↦ U.toAddSubgroup.toSubgroup) heq)
      exact eq_top_iff.mpr fun y _ ↦ (hM_coatom.2 T hMT ▸ Subbrace.mem_top y.toAdd : y.toAdd ∈ T)
    have hnorm_mul := group_maximal_subgroup_normal_of_locally_nilpotent hloc_add hM_add_coatom
    rw [Subbrace.isIdeal_iff_starSubgroup_both]
    exact ⟨⟨fun n hn g ↦ hnorm_mul.conj_mem (Multiplicative.ofAdd n) hn (Multiplicative.ofAdd g)⟩,
      (starSubgroup_mono Set.Subset.rfl (Set.subset_univ _)).trans hstar,
      (starSubgroup_mono (Set.subset_univ _) Set.Subset.rfl).trans hstar⟩
  · exfalso
    rw [starSubgroup_le_iff] at hstar; push Not at hstar
    obtain ⟨u, _, v, _, huv⟩ := hstar; set x := star u v
    have htop : Subbrace.closure (insert x (M : Set A)) = ⊤ :=
      hM_coatom.2 _ (lt_of_le_of_ne (fun y hy ↦ Subbrace.subset_closure (Or.inr hy)) fun heq ↦
        huv (heq ▸ Subbrace.subset_closure (Or.inl rfl)))
    obtain ⟨su, hsu_sub, hu_cl⟩ :=
      mem_subbrace_closure_iff_exists_finset.mp (htop ▸ Subbrace.mem_top u)
    obtain ⟨sv, hsv_sub, hv_cl⟩ :=
      mem_subbrace_closure_iff_exists_finset.mp (htop ▸ Subbrace.mem_top v)
    let F : Finset A := (su ∪ sv).erase x
    have hF_sub : (F : Set A) ⊆ M := fun y hy ↦ by
      simp only [F, Finset.coe_erase, Finset.coe_union, Set.mem_sdiff, Set.mem_union,
        Finset.mem_coe, Set.mem_singleton_iff] at hy
      exact (hy.1.elim (fun h ↦ hsu_sub h) (fun h ↦ hsv_sub h)).resolve_left hy.2
    let D : Subbrace A := Subbrace.closure (F : Set A)
    let E : Subbrace A := Subbrace.closure ((insert x F : Finset A) : Set A)
    have hEnil : IsCentrallyNilpotent E :=
      (isLocallyCentrallyNilpotent_iff A).mp hA E (isFGSubbrace_iff.mpr ⟨insert x F, rfl⟩)
    have hDE : D ≤ E := Subbrace.closure_mono (by simp)
    have hDM : D ≤ M := Subbrace.closure_le.mpr hF_sub
    have hxE : x ∈ E := Subbrace.subset_closure (by simp)
    have huE : u ∈ E :=
      Subbrace.closure_mono (fun y hy ↦ by by_cases hyx : y = x <;> simp [F, hy, hyx]) hu_cl
    have hvE : v ∈ E :=
      Subbrace.closure_mono (fun y hy ↦ by by_cases hyx : y = x <;> simp [F, hy, hyx]) hv_cl
    let D' : Subbrace E := D.comap E.subtype; let x' : E := ⟨x, hxE⟩
    let 𝒮 : Set (Subbrace E) := {K : Subbrace E | D' ≤ K ∧ x' ∉ K}
    obtain ⟨N, _, hN_max⟩ := zorn_le_nonempty₀ 𝒮 (fun c hc hch K₀ hK₀ ↦
      ⟨sSup c, ⟨(hc hK₀).1.trans (le_sSup hK₀), by
        rw [mem_sSup_chain_subbrace_iff hch ⟨K₀, hK₀⟩]
        rintro ⟨K, hKc, hxK⟩; exact (hc hKc).2 hxK⟩, fun K hK ↦ le_sSup hK⟩)
      D' ⟨le_rfl, fun hxD ↦ huv (hDM hxD)⟩
    have hN_coatom : IsCoatom N := by
      refine ⟨fun htopN ↦ hN_max.1.2 (htopN ▸ Subbrace.mem_top x'), fun K hNK ↦ ?_⟩
      have hxK : x' ∈ K := by
        by_contra hnx; exact hNK.not_ge (hN_max.2 ⟨hN_max.1.1.trans hNK.le, hnx⟩ hNK.le)
      refine eq_top_iff.mpr fun e _ ↦ ?_
      have hE_le : E ≤ K.map E.subtype := Subbrace.closure_le.mpr fun y hy ↦ by
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hy
        rcases hy with rfl | hyF
        · exact ⟨x', hxK, rfl⟩
        · have hyD : y ∈ D := Subbrace.subset_closure hyF
          exact ⟨⟨y, hDE hyD⟩, hNK.le (hN_max.1.1 hyD), rfl⟩
      obtain ⟨k, hk, hke⟩ := hE_le e.2; exact Subtype.ext hke ▸ hk
    obtain ⟨m, hm⟩ := (isCentrallyNilpotent_iff E).mp hEnil
    let P : Set ℕ := {i : ℕ | ¬ (upperCentralSeries E i).toSubbrace ≤ N}
    let k : ℕ := sInf P
    have hk : ¬ (upperCentralSeries E k).toSubbrace ≤ N := Nat.sInf_mem (s := P) ⟨m, fun hle ↦
      hN_coatom.1 (top_le_iff.mp ((by rw [hm, Ideal.toSubbrace_top] :
        (upperCentralSeries E m).toSubbrace = ⊤) ▸ hle))⟩
    have hk0 : k ≠ 0 := fun h0 ↦ by
      rw [h0, upperCentralSeries_zero, Ideal.toSubbrace_bot] at hk; exact hk bot_le
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hn1 : ¬ (upperCentralSeries E (n + 1)).toSubbrace ≤ N := by
      rw [← Nat.succ_eq_add_one, ← hn_eq]; exact hk
    have hn : (upperCentralSeries E n).toSubbrace ≤ N := by
      by_contra hnot; have hle := Nat.sInf_le (s := P) hnot; omega
    let Zn1 : Ideal E := upperCentralSeries E (n + 1)
    have hsup_top : N.supIdeal Zn1 = ⊤ :=
      hN_coatom.2 _ (lt_of_le_of_ne (fun y hy ↦ AddSubgroup.mem_sup_left hy) fun heq ↦
        hn1 fun y hy ↦ heq ▸ (AddSubgroup.mem_sup_right hy : y ∈ N.supIdeal Zn1))
    have hsplit : ∀ e : E, ∃ a ∈ N, ∃ z ∈ Zn1, a + z = e := fun e ↦
      (AddSubgroup.mem_sup_of_normal_right (s := N.toAddSubgroup) (t := Zn1.toAddSubgroup)).mp
        (show e ∈ N.supIdeal Zn1 from hsup_top ▸ Subbrace.mem_top e)
    have hN_ideal : N.IsIdeal := by
      rw [Subbrace.isIdeal_iff_starSubgroup_both]
      refine ⟨⟨fun m hm e ↦ ?_⟩, starSubgroup_le_iff.mpr fun e _ m hm ↦ ?_,
        starSubgroup_le_iff.mpr fun m hm e _ ↦ ?_⟩
      · obtain ⟨a, ha, z, hz, rfl⟩ := hsplit e
        have hzm : z + m + -z ∈ N :=
          (by simp [sub_eq_add_neg, add_assoc] : z + m + -z = (z + m - z - m) + m) ▸
            N.add_mem' (hn ((mem_upperCentralSeries_succ_iff.mp hz).2.2 m)) hm
        exact (by simp [neg_add_rev, add_assoc] : a + z + m + -(a + z) = a + (z + m + -z) + -a) ▸
          N.add_mem' (N.add_mem' ha hzm) (N.neg_mem' ha)
      · obtain ⟨a, ha, z, hz, rfl⟩ := hsplit e
        have h1 : star (lambdaFun a⁻¹ z) m ∈ N :=
          hn ((mem_upperCentralSeries_succ_iff.mp (Zn1.lambdaFun_mem a⁻¹ hz)).1 m)
        rw [add_eq_mul_lambdaFun_inv a z, mul_star]
        exact N.add_mem' (N.add_mem' (N.star_mem ha h1) h1) (N.star_mem ha hm)
      · obtain ⟨a, ha, z, hz, rfl⟩ := hsplit e
        have h1 : star m z ∈ N := hn ((mem_upperCentralSeries_succ_iff.mp hz).2.1 m)
        rw [star_add m a z, sub_eq_add_neg]
        exact N.add_mem' (N.add_mem' (N.add_mem' (N.star_mem hm ha) ha) h1) (N.neg_mem' ha)
    let Nid : Ideal E := Ideal.ofSubbrace N hN_ideal
    let Q := E ⧸ Nid.toAddSubgroup
    have hQnil : IsCentrallyNilpotent Q := instIsCentrallyNilpotentQuotient Nid
    have hQ_center_ne : center Q ≠ ⊥ := fun hbot ↦ by
      have hall : ∀ j : ℕ, upperCentralSeries Q j = ⊥ := fun j ↦ by
        induction j with
        | zero => exact upperCentralSeries_zero
        | succ j ih =>
          refine eq_bot_iff.mpr fun y hy ↦ ?_
          rw [mem_upperCentralSeries_succ_iff, ih] at hy
          exact hbot ▸ mem_center_iff_star_eq_zero.mpr
            ⟨fun b ↦ Ideal.mem_bot.mp (hy.1 b), fun b ↦ Ideal.mem_bot.mp (hy.2.1 b),
              fun b ↦ Ideal.mem_bot.mp (hy.2.2 b)⟩
      obtain ⟨r, hr⟩ := (isCentrallyNilpotent_iff Q).mp hQnil
      exact hN_max.1.2 ((Ideal.Quotient.mk_eq_zero_iff Nid).mp
        (Ideal.mem_bot.mp (hall r ▸ hr ▸ Ideal.mem_top (Ideal.Quotient.mk Nid x'))))
    have hQ_center_top : center Q = ⊤ :=
      quotient_ideal_eq_top_of_coatom hN_coatom hN_ideal hQ_center_ne
    have hstar0 : star (Ideal.Quotient.mk Nid ⟨u, huE⟩) (Ideal.Quotient.mk Nid ⟨v, hvE⟩) = 0 :=
      (mem_center_iff_star_eq_zero.mp (hQ_center_top ▸ Ideal.mem_top _)).1 _
    rw [← (Ideal.Quotient.mk Nid).map_star, Ideal.Quotient.mk_eq_zero_iff] at hstar0
    exact hN_max.1.2 hstar0

/-- **Theorem `\label{locallnilp}` (2)** (derived ideal containment): the derived ideal
$\partial(A)$ is contained in every maximal subbrace of a locally centrally nilpotent skew left
brace $A$. -/
theorem IsLocallyCentrallyNilpotent.derivedIdeal_le_maximalSubbrace
    (hA : IsLocallyCentrallyNilpotent A) {M : Subbrace A} (hM : IsMaximalSubbrace M) :
    (derivedIdeal A).toSubbrace ≤ M := by
  have hM_ideal : M.IsIdeal := hA.maximalSubbrace_isIdeal hM
  have hM_coatom : IsCoatom M := isMaximalSubbrace_iff.mp hM
  let Mid : Ideal A := Ideal.ofSubbrace M hM_ideal
  let Q := A ⧸ Mid.toAddSubgroup
  have htop_atom : IsAtom (⊤ : Ideal Q) := Ideal.isAtom_iff_isMinimal.mpr
    ⟨fun hEq ↦ hM_coatom.1 (eq_top_iff.mpr fun a _ ↦ (Ideal.Quotient.mk_eq_zero_iff Mid).mp
        (Ideal.mem_bot.mp (hEq ▸ Ideal.mem_top (Ideal.Quotient.mk Mid a)))),
     fun K _ ↦ (em (K = ⊥)).imp_right (quotient_ideal_eq_top_of_coatom hM_coatom hM_ideal)⟩
  have htop_map : (⊤ : Ideal A).map (Ideal.Quotient.mk_surjective Mid) = ⊤ :=
    eq_top_iff.mpr fun q _ ↦
      let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective Mid q; ⟨a, Ideal.mem_top a, ha⟩
  change derivedIdeal A ≤ Mid
  rw [derivedIdeal_def, ← map_quotient_le_center_iff, htop_map]
  exact (hA.quotient Mid).minimalIdeal_le_center htop_atom

/-- **Corollary `\label{localezetanilp}`**: every locally centrally nilpotent skew left brace is
$\zeta$-nilpotent. -/
theorem IsLocallyCentrallyNilpotent.isZetaNilpotent (hA : IsLocallyCentrallyNilpotent A) :
    IsZetaNilpotent A := by
  obtain ⟨𝒮, _, hch⟩ := exists_isChiefChain A
  obtain ⟨hcomp, hbot, htop, hstep⟩ := isChiefChain_iff.mp hch
  refine (isZetaNilpotent_iff A).mpr ⟨𝒮, isCSeries_iff.mpr ⟨hcomp, hbot, htop, fun J I hcon ↦ ?_⟩⟩
  have hchief : Ideal.IsChiefStep J I := hstep J I hcon
  have hmin : IsAtom (I.map (Ideal.Quotient.mk_surjective J)) :=
    Ideal.isAtom_iff_isMinimal.mpr ((Ideal.isChiefStep_iff_isMinimal_map hchief.le).mp hchief)
  exact ⟨hchief.le, (hA.quotient J).minimalIdeal_le_center hmin⟩

end LocalCentralNilpotency

/-! ### 2. Remark ($\mathbf{L}\mathfrak{Z} = \mathfrak{Z}$): Central Chief Factors -/

section CentralChiefFactors

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

variable (A) in
/-- The class $\mathfrak{Z}$ (`HasCentralChiefFactors A`) of skew left braces in which every
chief factor is central. -/
def HasCentralChiefFactors : Prop :=
  ∀ J I : Ideal A, Ideal.IsChiefStep J I → Ideal.IsCFactor I J

variable (A) in
theorem hasCentralChiefFactors_def :
    HasCentralChiefFactors A =
      (∀ J I : Ideal A, Ideal.IsChiefStep J I → Ideal.IsCFactor I J) := by rfl

variable (A) in
@[simp, grind =]
theorem hasCentralChiefFactors_iff :
    HasCentralChiefFactors A ↔
      ∀ J I : Ideal A, Ideal.IsChiefStep J I → Ideal.IsCFactor I J := Iff.rfl

/-- Surjective skew left brace homomorphisms preserve `HasCentralChiefFactors`. -/
theorem HasCentralChiefFactors.of_surjective (hA : HasCentralChiefFactors A)
    (f : SkewLeftBraceHom A B) (hf : Function.Surjective f) : HasCentralChiefFactors B := by
  intro J₁ I₁ hchief
  have hmap_comap : ∀ K : Ideal B, (K.comap f).map hf = K := fun K ↦
    Ideal.ext fun b ↦ ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha,
      fun hb ↦ let ⟨a, ha⟩ := hf b; ⟨a, show f a ∈ K from ha.symm ▸ hb, ha⟩⟩
  have hcomap_map : ∀ L : Ideal A, f.ker ≤ L → (L.map hf).comap f = L := fun L hker ↦
    Ideal.ext fun a ↦ ⟨fun ⟨b, hb, hEq⟩ ↦ by
        have hdiff : -b + a ∈ f.ker := by
          rw [SkewLeftBraceHom.mem_ker, f.map_add, f.map_neg, hEq, neg_add_cancel]
        exact (by simp only [add_neg_cancel_left] : a = b + (-b + a)) ▸ L.add_mem' hb (hker hdiff),
      fun ha ↦ ⟨a, ha, rfl⟩⟩
  let J₀ : Ideal A := J₁.comap f; let I₀ : Ideal A := I₁.comap f
  have hchief₀ : Ideal.IsChiefStep J₀ I₀ := by
    rw [Ideal.isChiefStep_iff_lt_and_forall_le]
    refine ⟨lt_of_le_of_ne (fun _ hx ↦ hchief.le hx) fun heq ↦ ?_, fun L hJL hLI ↦ ?_⟩
    · have hEq := congrArg (Ideal.map hf) heq
      rw [hmap_comap J₁, hmap_comap I₁] at hEq; exact hchief.ne hEq
    · have hkerL : f.ker ≤ L := fun a ha ↦
        hJL (show f a ∈ J₁ from (SkewLeftBraceHom.mem_ker f).mp ha ▸ zero_mem J₁)
      have hmap₁ : J₁ ≤ L.map hf := hmap_comap J₁ ▸ fun _ ⟨a, ha, hEq⟩ ↦ ⟨a, hJL ha, hEq⟩
      have hmap₂ : L.map hf ≤ I₁ := hmap_comap I₁ ▸ fun _ ⟨a, ha, hEq⟩ ↦ ⟨a, hLI ha, hEq⟩
      rcases hchief.eq_or_eq hmap₁ hmap₂ with h1 | h2
      · exact Or.inl (by rw [← hcomap_map L hkerL, h1])
      · exact Or.inr (by rw [← hcomap_map L hkerL, h2])
  have hcom := (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hA J₀ I₀ hchief₀)).2
  rw [Ideal.isCFactor_iff_idealCommutator_top_le]; refine ⟨hchief.le, ?_⟩
  have htop : (⊤ : Ideal A).map hf = ⊤ :=
    eq_top_iff.mpr fun b _ ↦ let ⟨a, ha⟩ := hf b; ⟨a, Ideal.mem_top a, ha⟩
  rw [← hmap_comap I₁, ← htop, ← map_idealCommutator hf, ← hmap_comap J₁]
  rintro _ ⟨a, ha, rfl⟩; exact ⟨a, hcom ha, rfl⟩

private lemma minimalIdeal_le_center_of_local_hasCentralChiefFactors
    (hloc : ∀ F : Finset A, ∃ C : Subbrace A, (F : Set A) ⊆ C ∧ HasCentralChiefFactors C)
    {I : Ideal A} (hI : IsAtom I) : I ≤ center A := by
  classical
  by_contra hnot
  obtain ⟨x, hxI, hnc⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  obtain ⟨b, c, hc_ne, hcI, hcb⟩ := exists_witness_of_not_mem_center hxI hnc
  have hx_ne : x ≠ 0 := fun hx0 ↦ hnc (hx0 ▸ zero_mem (center A))
  have hcl_eq : Ideal.closure ({c} : Set A) = I :=
    (Ideal.isAtom_iff_isMinimal.mp hI).2 _ (Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr hcI))
      |>.resolve_left fun hbot ↦
        hc_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_closure (Set.mem_singleton c)))
  obtain ⟨s, F, hxF, hs_sub, _, hFfg, hx_clF⟩ := mem_ideal_closure_iff_exists_fg (hcl_eq ▸ hxI)
  obtain ⟨t, ht⟩ := isFGSubbrace_iff.mp hFfg
  obtain ⟨T, hGT, hT_cf⟩ := hloc (insert b (insert c t))
  have hFT : F ≤ T := ht ▸ Subbrace.closure_le.mpr fun y hy ↦ hGT (by simp [hy])
  have hxT : x ∈ T := hFT hxF; have hbT : b ∈ T := hGT (by simp)
  obtain ⟨hcT, hc_comm, _⟩ := hcb T hxT hbT
  let x' : T := ⟨x, hxT⟩; let c' : T := ⟨c, hcT⟩
  let ι : SkewLeftBraceHom F T :=
    { toFun := fun y ↦ ⟨y.1, hFT y.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hx'_cl : x' ∈ Ideal.closure ({c'} : Set T) :=
    (Ideal.closure_le.mpr fun y hy ↦ Ideal.subset_closure (Set.mem_singleton_iff.mpr
      (Subtype.ext (Set.mem_singleton_iff.mp (hs_sub hy)))) :
      Ideal.closure ({y : F | y.1 ∈ s} : Set F) ≤ (Ideal.closure ({c'} : Set T)).comap ι) hx_clF
  let J : Ideal T := Ideal.closure ({x'} : Set T)
  have hJ_le_comm : J ≤ idealCommutator J ⊤ :=
    Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr
      ((Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr hc_comm)) hx'_cl))
  let 𝒮 : Set (Ideal T) := {M : Ideal T | M ≤ J ∧ x' ∉ M}
  obtain ⟨M, _, hM_max⟩ := zorn_le_nonempty₀ 𝒮 (fun ch hch_sub hch K₀ hK₀ ↦
    ⟨sSup ch, ⟨sSup_le fun K hK ↦ (hch_sub hK).1, by
      rw [mem_sSup_chain_ideal_iff hch ⟨K₀, hK₀⟩]
      rintro ⟨K, hKc, hxK⟩; exact (hch_sub hKc).2 hxK⟩, fun K hK ↦ le_sSup hK⟩)
    ⊥ ⟨bot_le, fun h0 ↦ hx_ne (congrArg Subtype.val (Ideal.mem_bot.mp h0))⟩
  have hchief : Ideal.IsChiefStep M J := by
    rw [Ideal.isChiefStep_iff_lt_and_forall_le]
    refine ⟨lt_of_le_of_ne hM_max.1.1 fun heq ↦ hM_max.1.2 (heq ▸ Ideal.subset_closure rfl),
      fun K hMK hKJ ↦ ?_⟩
    by_cases hxK : x' ∈ K
    · exact Or.inr (le_antisymm hKJ (Ideal.closure_le.mpr (Set.singleton_subset_iff.mpr hxK)))
    · exact Or.inl (le_antisymm (hM_max.2 ⟨hKJ, hxK⟩ hMK) hMK)
  have hcom : idealCommutator J ⊤ ≤ M :=
    (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hT_cf M J hchief)).2
  exact hM_max.1.2 (hcom (hJ_le_comm (Ideal.subset_closure rfl)))

/-- **Remark ($\mathbf{L}\mathfrak{Z} = \mathfrak{Z}$, lines 511–517)**: if every finite subset
of $A$ is contained in a subbrace whose chief factors are central, then every chief factor of $A$
is central. -/
theorem hasCentralChiefFactors_of_local
    (hloc : ∀ F : Finset A, ∃ C : Subbrace A, (F : Set A) ⊆ C ∧ HasCentralChiefFactors C) :
    HasCentralChiefFactors A := by
  classical
  intro J I hchief
  let Q := A ⧸ J.toAddSubgroup; let q := Ideal.Quotient.mk J
  have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective J
  have hlocQ : ∀ F : Finset Q, ∃ C : Subbrace Q, (F : Set Q) ⊆ C ∧ HasCentralChiefFactors C := by
    intro F
    obtain ⟨C, hFC, hC_cf⟩ := hloc (F.image (Function.surjInv hq_surj))
    refine ⟨C.map q, fun y hy ↦ ⟨Function.surjInv hq_surj y,
      hFC (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)), Function.surjInv_eq hq_surj y⟩, ?_⟩
    let φ : SkewLeftBraceHom C (C.map q) :=
      { toFun := fun x ↦ ⟨q x.1, ⟨x.1, x.2, rfl⟩⟩
        map_zero' := Subtype.ext q.map_zero, map_add' := fun x y ↦ Subtype.ext (q.map_add x.1 y.1)
        map_one' := Subtype.ext q.map_one, map_mul' := fun x y ↦ Subtype.ext (q.map_mul x.1 y.1) }
    exact hC_cf.of_surjective φ fun ⟨_, x, hx, hEq⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hEq⟩
  have hmin : IsAtom (I.map (Ideal.Quotient.mk_surjective J)) :=
    Ideal.isAtom_iff_isMinimal.mpr ((Ideal.isChiefStep_iff_isMinimal_map hchief.le).mp hchief)
  exact ⟨hchief.le, minimalIdeal_le_center_of_local_hasCentralChiefFactors hlocQ hmin⟩

/-- **Remark ($\mathbf{L}\mathfrak{Z} = \mathfrak{Z}$, equivalence)**: $A \in \mathfrak{Z}$ if and
only if every finite subset of $A$ is contained in a subbrace $C \in \mathfrak{Z}$. -/
theorem hasCentralChiefFactors_iff_local :
    HasCentralChiefFactors A ↔
      ∀ F : Finset A, ∃ C : Subbrace A, (F : Set A) ⊆ C ∧ HasCentralChiefFactors C := by
  refine ⟨fun hA _ ↦ ⟨⊤, fun _ _ ↦ Subbrace.mem_top _, ?_⟩, hasCentralChiefFactors_of_local⟩
  let φ : SkewLeftBraceHom A (⊤ : Subbrace A) :=
    { toFun := fun a ↦ ⟨a, Subbrace.mem_top a⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  exact hA.of_surjective φ fun ⟨a, _⟩ ↦ ⟨a, rfl⟩

end CentralChiefFactors

/-! ### 3. Lemma `\label{dontworry}` and Corollary `\label{cor:caract_nil-chieffact}` -/

section HypercentralChiefFactors

/-- **Lemma `\label{dontworry}`**: in a hypercentral skew left brace $A$, every nonzero ideal $I$
meets the center $\zeta(A)$ nontrivially ($I \cap \zeta(A) \ne 0$). -/
theorem IsHypercentral.inf_center_ne_bot {A : Type u} [SkewLeftBrace A]
    (hA : IsHypercentral A) {I : Ideal A} (hI : I ≠ ⊥) : I ⊓ center A ≠ ⊥ := by
  obtain ⟨μ, J₀, hJ₀⟩ := (isHypercentral_iff A).mp hA
  have hμ : transfiniteUpperCentral A μ = ⊤ :=
    top_le_iff.mp (((isAscendingCSeries_iff (A := A)).mp hJ₀).2.2.1 ▸
      hJ₀.le_transfiniteUpperCentral le_rfl)
  let S : Set Ordinal.{u} := {α : Ordinal.{u} | I ⊓ transfiniteUpperCentral A α ≠ ⊥}
  let α : Ordinal.{u} := sInf S
  have hα_mem : I ⊓ transfiniteUpperCentral A α ≠ ⊥ :=
    csInf_mem (s := S) ⟨μ, show I ⊓ transfiniteUpperCentral A μ ≠ ⊥ by rwa [hμ, inf_top_eq]⟩
  rcases ordinal_zero_or_succ_or_limit α with h0 | ⟨β, hβ⟩ | hlim
  · exfalso; rw [h0, transfiniteUpperCentral_zero, inf_bot_eq] at hα_mem; exact hα_mem rfl
  · have hβ_bot : I ⊓ transfiniteUpperCentral A β = ⊥ := by
      by_contra hne
      have hle : α ≤ β := csInf_le' (s := S) hne; rw [hβ] at hle
      exact (Order.succ_eq_add_one β ▸ Order.lt_succ β).not_ge hle
    let J : Ideal A := I ⊓ transfiniteUpperCentral A α
    have hJ_le_β : idealCommutator J ⊤ ≤ transfiniteUpperCentral A β := by
      have h1 : idealCommutator (transfiniteUpperCentral A (β + 1)) ⊤ ≤
          transfiniteUpperCentral A β := by
        rw [← map_quotient_le_center_iff]
        rintro _ ⟨a, ha, rfl⟩; rw [transfiniteUpperCentral_add_one] at ha; exact ha
      exact (idealCommutator_mono (hβ ▸ inf_le_right) le_rfl).trans h1
    have hJ_comm_bot : idealCommutator J ⊤ = ⊥ :=
      le_bot_iff.mp ((le_inf ((idealCommutator_le_left J ⊤).trans inf_le_left) hJ_le_β).trans
        hβ_bot.le)
    have hJ_le_center : J ≤ center A := fun x hx ↦
      mem_center_iff_star_eq_zero.mpr
        ⟨fun b ↦ Ideal.mem_bot.mp
            (hJ_comm_bot ▸ star_mem_idealCommutator_left hx (Ideal.mem_top b)),
         fun b ↦ Ideal.mem_bot.mp
            (hJ_comm_bot ▸ star_mem_idealCommutator_right hx (Ideal.mem_top b)),
         fun b ↦ Ideal.mem_bot.mp
            (hJ_comm_bot ▸ addComm_mem_idealCommutator hx (Ideal.mem_top b))⟩
    intro hbot
    exact hα_mem (le_bot_iff.mp ((le_inf inf_le_left hJ_le_center).trans hbot.le))
  · exfalso
    obtain ⟨x, ⟨hxI, hxα⟩, hx0⟩ : ∃ x ∈ I ⊓ transfiniteUpperCentral A α, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hα_mem (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
    obtain ⟨β, hβ, hxβ⟩ := (mem_transfiniteUpperCentral_limit_iff hlim).mp hxα
    exact hβ.not_ge (csInf_le' (s := S) fun hbot ↦ hx0 (Ideal.mem_bot.mp (hbot ▸ ⟨hxI, hxβ⟩)))

/-- **Corollary `\label{cor:caract_nil-chieffact}`** (finite chief series): if $A$ has a finite
chief series $\mathcal{I}$, then $A$ is centrally nilpotent if and only if every chief factor of
$\mathcal{I}$ is central. -/
theorem isCentrallyNilpotent_iff_chiefSeries_isCFactor {A : Type*} [SkewLeftBrace A]
    {ℐ : CompositionSeries (Ideal A)} (hℐ : Ideal.IsChiefSeries ℐ) :
    IsCentrallyNilpotent A ↔ ∀ i : Fin ℐ.length, Ideal.IsCFactor (ℐ i.succ) (ℐ i.castSucc) := by
  constructor
  · intro hA i
    have hloc : IsLocallyCentrallyNilpotent A :=
      @isCentrallyNilpotent_isLocallyCentrallyNilpotent A _ hA
    have hstep : Ideal.IsChiefStep (ℐ i.castSucc) (ℐ i.succ) := Ideal.isChiefStep_step ℐ i
    have hmin : IsAtom ((ℐ i.succ).map (Ideal.Quotient.mk_surjective (ℐ i.castSucc))) :=
      Ideal.isAtom_iff_isMinimal.mpr ((Ideal.isChiefStep_iff_isMinimal_map hstep.le).mp hstep)
    exact ⟨hstep.le, (hloc.quotient (ℐ i.castSucc)).minimalIdeal_le_center hmin⟩
  · intro hcf
    have hle : ∀ j : ℕ, (hj : j ≤ ℐ.length) → ℐ ⟨j, by omega⟩ ≤ upperCentralSeries A j := by
      intro j
      induction j with
      | zero => intro _; rw [show ℐ ⟨0, by omega⟩ = ⊥ from hℐ.1, upperCentralSeries_zero]
      | succ j ih =>
        intro hj
        have hcom : idealCommutator (ℐ ⟨j + 1, by omega⟩) ⊤ ≤ upperCentralSeries A j :=
          (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hcf ⟨j, by omega⟩)).2.trans
            (ih (Nat.le_of_succ_le hj))
        have hmap :=
          (map_quotient_le_center_iff (ℐ ⟨j + 1, by omega⟩) (upperCentralSeries A j)).mpr hcom
        intro a ha; rw [upperCentralSeries_succ]; exact hmap ⟨a, ha, rfl⟩
    exact ⟨ℐ.length, top_le_iff.mp (hℐ.2 ▸ hle ℐ.length le_rfl)⟩

/-- **Corollary `\label{cor:caract_nil-chieffact}`** (ascending chief series): if $A$ has an
ascending chief series $\{I_\alpha\}_{\alpha \le \mu}$, then $A$ is hypercentral if and only if
every chief factor $I_{\alpha+1} / I_\alpha$ ($\alpha < \mu$) is central. -/
theorem isHypercentral_iff_ascendingChiefSeries_isCFactor {A : Type u} [SkewLeftBrace A]
    {μ : Ordinal.{u}} {I : Ordinal.{u} → Ideal A} (hI : IsAscendingChiefSeries A μ I) :
    IsHypercentral A ↔ ∀ α < μ, Ideal.IsCFactor (I (α + 1)) (I α) := by
  obtain ⟨hmono, h0, hμ, hstep, hlim⟩ := (isAscendingChiefSeries_iff (A := A)).mp hI
  constructor
  · intro hA α hα
    have hchief : Ideal.IsChiefStep (I α) (I (α + 1)) := hstep α hα
    let M : Ideal (A ⧸ (I α).toAddSubgroup) := (I (α + 1)).map (Ideal.Quotient.mk_surjective (I α))
    have hmin : Ideal.IsMinimal M := (Ideal.isChiefStep_iff_isMinimal_map hchief.le).mp hchief
    have hinf_eq : M ⊓ center (A ⧸ (I α).toAddSubgroup) = M :=
      (hmin.2 _ inf_le_left).resolve_left ((hA.quotient (I α)).inf_center_ne_bot hmin.1)
    exact ⟨hchief.le, show M ≤ center _ from hinf_eq ▸ inf_le_right⟩
  · intro hcf
    exact (isHypercentral_iff A).mpr
      ⟨μ, I, (isAscendingCSeries_iff (A := A)).mpr ⟨hmono, h0, hμ, hcf, hlim⟩⟩

end HypercentralChiefFactors

end Papers.arxiv_2310_07474
