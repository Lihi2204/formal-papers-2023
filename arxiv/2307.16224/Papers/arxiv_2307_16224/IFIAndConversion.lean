module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16224.IFIStructure

/-!
# Main IFI Theorems, Direct-Sum Square Criterion, Full Transitivity, and Conversion

This module completes the IFI/IC/strongly-IFI theory from Sections 1 and 2 of Chekhlov and
Danchev (`arXiv:2307.16224v1`), together with the conversion and simplicity characterizations in
Subsections 2.1 and 2.2:

- Theorem 2.5: classification of IFI-groups (`isIFI_iff`, `isIFI_iff_of_isAddPGroup`) and torsion
  strongly IFI-groups (`isIFI_iff_of_isAddTorsion_strongly`), plus `IsIFI.isIC_of_isAddTorsion`.
- Theorem 2.1: for a $p$-group $G$, $\bigoplus_{i \in \iota} G$ is IFI for all nonempty $\iota$
  when $G$ is IC (`isIFI_directSum_of_isIC`), with sharp finite iff (`isIFI_directSum_iff_isIC`)
  and infinite-index counterexample (`exists_isAddPGroup_isIFI_directSum_not_isIC` for
  $m = \omega$, logged in `README.md#formalization-notes`).
- Full transitivity (`isStronglyIFI_of_isHomogeneous_isFullyTransitive_isIdempotentType`,
  `isIFI_of_isHomogeneous_isFullyTransitive_isIdempotentType`, `IsFullyTransitive.of_isCompl`,
  `isIFI_and_isFullyTransitive_of_isCompl`).
- Conversion and simplicity (`isIFI_iff_of_isAddTorsion_isISI`,
  `exists_isMixed_isISI_and_not_isIFI`,
  `isSISimple_and_idempotent_of_isIFI_of_isAddTorsionFree`,
  `IsFISimple.isAddPGroup_or_isDivisible_isAddTorsionFree`,
  `isSISimple_of_isHomogeneous_isFullyTransitive_isIdempotentType`,
  `isSISimple_iff_of_isAddTorsion`, `IsIFI.isStronglyISI_of_isAddTorsionFree`).

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Section 2, Theorem 2.1 (`main.tex:275, 281-283`): `isIFI_directSum_of_isIC`,
    `isIFI_directSum_iff_isIC`, `exists_isAddPGroup_isIFI_directSum_not_isIC`
  - Section 2, Theorem 2.5 (`main.tex:297-313`): `isIFI_iff`, `isIFI_iff_of_isAddPGroup`,
    `isIFI_iff_of_isAddTorsion_strongly`
  - Section 2, Proposition 2.6 (`main.tex:315-317`) & Corollary 2.7 (`main.tex:319-320`):
    `isIFI_of_isHomogeneous_isFullyTransitive_isIdempotentType`,
    `IsFullyTransitive.of_isCompl`, `isIFI_and_isFullyTransitive_of_isCompl`
  - Section 2, Proposition 2.8 (`main.tex:324-325`): `IsIFI.isIC_of_isAddTorsion`
  - Subsection 2.1, Proposition 2.31 (`main.tex:613-618`): `isIFI_iff_of_isAddTorsion_isISI`,
    `exists_isMixed_isISI_and_not_isIFI`,
    `isSISimple_and_idempotent_of_isIFI_of_isAddTorsionFree`
  - Subsection 2.2 (`main.tex:647-680`): `IsFISimple.isAddPGroup_or_isDivisible_isAddTorsionFree`,
    `isSISimple_of_isHomogeneous_isFullyTransitive_isIdempotentType`,
    `isSISimple_iff_of_isAddTorsion`, `IsIFI.isStronglyISI_of_isAddTorsionFree`

## Formalization Notes

- In Section 2 (`main.tex:275, 281-283`), Theorem 2.1 states that for any ordinal $m \ge 2$
  (finite or infinite) and any $p$-group $G$, $G^{(m)}$ is an IFI-group iff $G$ is an IC-group.
  For infinite $m = \omega$ and $G = (\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$,
  $\bigoplus_{\mathbb{N}} G$ is IFI while $\neg \mathrm{IsIC}(G)$
  (`exists_isAddPGroup_isIFI_directSum_not_isIC`). Both directions hold for every finite
  nonempty index type (`isIFI_directSum_iff_isIC`).
-/

open scoped DirectSum Cardinal

public section

namespace Papers.arxiv_2307_16224

open PaperLib

private lemma exists_mem_ne_zero_of_ne_bot {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (h : H ≠ ⊥) : ∃ x ∈ H, x ≠ 0 := by
  by_contra hno; push Not at hno; exact h (eq_bot_iff.mpr fun x hx ↦ hno x hx)

section MainTheorems

private lemma prime_eq_of_isAddPGroup {G : Type*} [AddCommGroup G] [Nontrivial G] {p q m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hG : IsAddPGroup p G) (hqG : ∀ x : G, q ^ m • x = 0) :
    q = p := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : G); obtain ⟨k, hk⟩ := hG x₀
  have hord1 : addOrderOf x₀ ≠ 1 := fun h1 ↦ hx₀ (by simpa [h1] using addOrderOf_nsmul_eq_zero x₀)
  obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hord1
  have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp
    (hr.dvd_of_dvd_pow (hrdvd.trans (addOrderOf_dvd_of_nsmul_eq_zero (hqG x₀))))
  have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp
    (hr.dvd_of_dvd_pow (hrdvd.trans (addOrderOf_dvd_of_nsmul_eq_zero hk)))
  exact hrq.symm.trans hrp

private lemma isIFI_of_prime_cases {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime)
    (hnt : Nontrivial G)
    (hc : (∀ x : G, p • x = 0) ∨
      ((∀ x : G, p ^ 2 • x = 0) ∧ pGroupRank p G = pGroupRank p (nsmulSubgroup G p))) :
    IsIFI G := by
  rcases hc with hpG | ⟨hp2G, hrank⟩
  · exact (@isFISimple_of_prime_nsmul_eq_zero G _ hnt p hp hpG).isStronglyIFI.isIFI
  · by_cases hpG : ∀ x : G, p • x = 0
    · exact (@isFISimple_of_prime_nsmul_eq_zero G _ hnt p hp hpG).isStronglyIFI.isIFI
    · exact isIFI_of_prime_sq_nsmul_eq_zero_of_rank_eq hp hp2G hpG hrank

/-- Specialization of Theorem 2.5(i) (`main.tex:297-313`) to $p$-groups. -/
theorem isIFI_iff_of_isAddPGroup {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime)
    (hG : IsAddPGroup p G) :
    IsIFI G ↔ Nontrivial G ∧ ((∀ x : G, p • x = 0) ∨
      ((∀ x : G, p ^ 2 • x = 0) ∧ pGroupRank p G = pGroupRank p (nsmulSubgroup G p))) := by
  have htor : IsAddTorsion G := fun x ↦
    let ⟨k, hk⟩ := hG x; isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos hp.pos k, hk⟩
  refine ⟨fun hIFI ↦ ?_, fun ⟨hnt, hc⟩ ↦ isIFI_of_prime_cases hp hnt hc⟩
  have : Nontrivial G := hIFI.1
  obtain ⟨q, hq, _, hqG | hq2G⟩ := (isISI_iff_of_isAddTorsion htor).mp hIFI.isISI
  · have hqp : q = p := prime_eq_of_isAddPGroup hp hq hG (m := 1) (by simpa using hqG)
    subst q; exact ⟨inferInstance, Or.inl hqG⟩
  · have hqp : q = p := prime_eq_of_isAddPGroup hp hq hG hq2G
    subst q
    by_cases hpG : ∀ x : G, p • x = 0
    · exact ⟨inferInstance, Or.inl hpG⟩
    · refine ⟨inferInstance, Or.inr ⟨hq2G, ?_⟩⟩
      push Not at hpG; obtain ⟨x₁, hx₁⟩ := hpG
      have hN_b : nsmulSubgroup G p ≠ ⊥ := fun hb ↦ hx₁ (AddSubgroup.mem_bot.mp (hb ▸ ⟨x₁, rfl⟩))
      have hN_t : nsmulSubgroup G p ≠ ⊤ := fun ht ↦ by
        rcases (ht ▸ trivial : x₁ ∈ nsmulSubgroup G p) with ⟨y, hy⟩
        change p • y = x₁ at hy
        have h1 : p ^ 2 • y = p • x₁ := by rw [sq, mul_nsmul', hy]
        rw [hq2G y] at h1; exact hx₁ h1.symm
      have hS_b : AddCommGroup.pSocle G p ≠ ⊥ := fun hb ↦ hx₁ <| AddSubgroup.mem_bot.mp <| hb ▸
        (show p • x₁ ∈ AddCommGroup.pSocle G p by
          change p • (p • x₁) = 0; rw [← mul_nsmul', ← sq]; exact hq2G x₁)
      have hS_t : AddCommGroup.pSocle G p ≠ ⊤ := fun ht ↦
        hx₁ (show x₁ ∈ AddCommGroup.pSocle G p from ht ▸ trivial)
      obtain ⟨e⟩ := hIFI.2 _ _ (isFullyInvariant_pSocle G p) hS_b hS_t
        (isFullyInvariant_nsmulSubgroup G p) hN_b hN_t
      rw [← pGroupRank_pSocle hp]; exact pGroupRank_congr_same hp e

private lemma isAddTorsionFree_of_isIFI_of_not_isAddTorsion {G : Type*} [AddCommGroup G]
    (hIFI : IsIFI G) (htor : ¬ IsAddTorsion G) : IsAddTorsionFree G := by
  by_contra hntf
  obtain ⟨p, T, R, hp, hTR, hTnt, hpT, _, hRtf, _⟩ :=
    (isISI_iff_of_isMixed ⟨htor, hntf⟩).mp hIFI.isISI
  have hT_eq : T = AddCommGroup.torsion G := le_antisymm
    (fun t ht ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨p, hp.pos, congrArg Subtype.val (hpT ⟨t, ht⟩)⟩)
    fun x hx ↦ by
      rcases AddSubgroup.mem_sup.mp (hTR.sup_eq_top ▸ trivial : x ∈ T ⊔ R) with
        ⟨t, ht, r, hr, rfl⟩
      obtain ⟨n, hn, hnx⟩ := hx.exists_nsmul_eq_zero
      have hnrT : n • r ∈ T := (eq_neg_of_add_eq_zero_right
        (show n • t + n • r = 0 by rw [← nsmul_add, hnx])) ▸ T.neg_mem (T.nsmul_mem ht n)
      have hnr0 : n • r = 0 :=
        AddSubgroup.mem_bot.mp (hTR.disjoint.le_bot ⟨hnrT, R.nsmul_mem hr n⟩)
      have hr0 : r = 0 := congrArg Subtype.val (hRtf.eq_of_nsmul_eq_nsmul_of_addCommute hn.ne'
        (AddCommute.all _ _) (Subtype.ext (hnr0.trans (smul_zero n).symm)) : (⟨r, hr⟩ : R) = 0)
      simpa [hr0] using ht
  have hT_b : T ≠ ⊥ := fun hb ↦
    let ⟨t, ht0⟩ := @exists_ne ↥T hTnt 0; ht0 (Subtype.ext (hb ▸ t.2))
  have hT_t : T ≠ ⊤ := fun ht ↦ htor fun x ↦ by have : x ∈ T := ht ▸ trivial; rwa [hT_eq] at this
  have hR_b : R ≠ ⊥ := fun hb ↦ hT_t (by rw [← hTR.sup_eq_top, hb, sup_bot_eq])
  let pG := nsmulSubgroup G p
  have hpG_b : pG ≠ ⊥ := fun hb ↦ by
    obtain ⟨r, hrR, hr0⟩ := exists_mem_ne_zero_of_ne_bot hR_b
    have hpr : p • r = 0 := AddSubgroup.mem_bot.mp (hb ▸ ⟨r, rfl⟩)
    exact hr0 (congrArg Subtype.val (hRtf.eq_of_nsmul_eq_nsmul_of_addCommute hp.ne_zero
      (AddCommute.all _ _) (Subtype.ext (hpr.trans (smul_zero p).symm)) : (⟨r, hrR⟩ : R) = 0))
  have hpG_R : pG ≤ R := by
    rintro _ ⟨x, rfl⟩
    rcases AddSubgroup.mem_sup.mp (hTR.sup_eq_top ▸ trivial : x ∈ T ⊔ R) with ⟨t, ht, r, hr, rfl⟩
    have hpt0 : p • t = 0 := congrArg Subtype.val (hpT ⟨t, ht⟩)
    change p • (t + r) ∈ R; rw [smul_add, hpt0, zero_add]; exact R.nsmul_mem hr p
  have hpG_t : pG ≠ ⊤ := fun ht ↦ hT_b <| eq_bot_iff.mpr fun t htT ↦
    hTR.disjoint.le_bot ⟨htT, hpG_R (ht ▸ trivial)⟩
  obtain ⟨e⟩ := hIFI.2 T pG (hT_eq ▸ isFullyInvariant_torsion G) hT_b hT_t
    (isFullyInvariant_nsmulSubgroup G p) hpG_b hpG_t
  obtain ⟨t₀, ht₀⟩ := @exists_ne ↥T hTnt 0
  have hpt₀' : p • (e t₀ : G) = 0 :=
    congrArg Subtype.val (by rw [← map_nsmul, hpT t₀, map_zero] : p • e t₀ = 0)
  have hm0 : (⟨(e t₀ : G), hpG_R (e t₀).2⟩ : R) = 0 := hRtf.eq_of_nsmul_eq_nsmul_of_addCommute
    hp.ne_zero (AddCommute.all _ _) (Subtype.ext (hpt₀'.trans (smul_zero p).symm))
  exact ht₀ (e.injective
    (((Subtype.ext (congrArg (Subtype.val : R → G) hm0) : e t₀ = 0)).trans (map_zero e).symm))

/-- Theorem 2.5(i) (`main.tex:297-310`): A non-zero group $G$ is an IFI-group if and only if either:
- for some prime $p$, $pG = \{0\}$, or $p^2 G = \{0\}$ with $\mathrm{rank}(G) = \mathrm{rank}(pG)$;
  or
- $G$ is a homogeneous torsion-free IFI-group of idempotent type. -/
theorem isIFI_iff (G : Type*) [AddCommGroup G] :
    IsIFI G ↔
      (∃ p : ℕ, p.Prime ∧ Nontrivial G ∧
        ((∀ x : G, p • x = 0) ∨
          ((∀ x : G, p ^ 2 • x = 0) ∧
            pGroupRank p G = pGroupRank p (nsmulSubgroup G p)))) ∨
      (IsHomogeneous G ∧ (∀ a : G, a ≠ 0 → IsIdempotentType (baerType G a)) ∧ IsIFI G) := by
  refine ⟨fun hIFI ↦ ?_, ?_⟩
  · by_cases htor : IsAddTorsion G
    · left
      obtain ⟨q, hq, hnt', hq_cases⟩ := (isISI_iff_of_isAddTorsion htor).mp hIFI.isISI
      have hqG : IsAddPGroup q G := by
        rcases hq_cases with h | h
        · exact fun x ↦ ⟨1, by simpa using h x⟩
        · exact fun x ↦ ⟨2, h x⟩
      exact ⟨q, hq, hnt', ((isIFI_iff_of_isAddPGroup hq hqG).mp hIFI).2⟩
    · right
      have htf : IsAddTorsionFree G := isAddTorsionFree_of_isIFI_of_not_isAddTorsion hIFI htor
      have hsis : IsSISimple G := isStronglyISI_iff_isSISimple.mp
        (isIFI_iff_isStronglyIFI_of_isAddTorsionFree.mp hIFI).isStronglyISI
      exact ⟨hsis.isHomogeneous,
        fun a ha ↦ isIdempotentType_of_isIFI_of_isAddTorsionFree hIFI ha, hIFI⟩
  · rintro (⟨p, hp, hnt, hc⟩ | ⟨_, _, hIFI⟩)
    · exact isIFI_of_prime_cases hp hnt hc
    · exact hIFI

/-- Theorem 2.5(ii) (`main.tex:311`): A non-zero torsion group $G$ is a strongly IFI-group if and
only if it is an elementary $p$-group for some prime $p$. -/
theorem isIFI_iff_of_isAddTorsion_strongly {G : Type*} [AddCommGroup G] (htor : IsAddTorsion G) :
    IsStronglyIFI G ↔ ∃ p : ℕ, p.Prime ∧ Nontrivial G ∧ ∀ x : G, p • x = 0 :=
  ⟨fun h ↦ (isStronglyISI_iff_of_isAddTorsion htor).mp h.isStronglyISI,
    fun ⟨_, hp, hnt, hpG⟩ ↦
      let _ : Nontrivial G := hnt
      (isFISimple_of_prime_nsmul_eq_zero hp hpG).isStronglyIFI⟩

/-- Proposition 2.8 (`main.tex:324`): Every torsion IFI-group is an IC-group. -/
theorem IsIFI.isIC_of_isAddTorsion {G : Type*} [AddCommGroup G] (htor : IsAddTorsion G)
    (hG : IsIFI G) :
    IsIC G := by
  rcases (isIFI_iff G).mp hG with ⟨p, hp, hnt, hpG | ⟨hp2G, hrank⟩⟩ | ⟨hhom, _, _⟩
  · exact @isIC_of_prime_nsmul_eq_zero G _ hnt p hp hpG
  · by_cases hpG : ∀ x : G, p • x = 0
    · exact @isIC_of_prime_nsmul_eq_zero G _ hnt p hp hpG
    · exact isIC_of_prime_sq_nsmul_eq_zero_of_rank_eq hp hp2G hpG hrank
  · exfalso; have : Nontrivial G := hhom.1
    obtain ⟨x, hx0⟩ := exists_ne (0 : G); obtain ⟨n, hn, hnx⟩ := (htor x).exists_nsmul_eq_zero
    exact hx0 (hhom.2.1.eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _)
      (hnx.trans (smul_zero n).symm))

private lemma isAddPGroup_directSum {ι G : Type*} [AddCommGroup G] {p : ℕ}
    (hG : IsAddPGroup p G) : IsAddPGroup p (⨁ _ : ι, G) := by
  classical
  intro x
  let k : ι → ℕ := fun i ↦ (hG (x i)).choose
  let K : ℕ := x.support.sup k
  refine ⟨K, DFinsupp.ext fun i ↦ ?_⟩
  rw [DFinsupp.nsmul_apply, DFinsupp.zero_apply]
  by_cases hi : i ∈ x.support
  · have hle : k i ≤ K := Finset.le_sup hi
    rw [← Nat.sub_add_cancel hle, pow_add, mul_nsmul', (hG (x i)).choose_spec, smul_zero]
  · rw [DFinsupp.notMem_support_iff.mp hi, smul_zero]

/-- Theorem 2.1 (`main.tex:281-283`, sufficiency, valid for every nonempty index set $\iota$, finite
or infinite): if $G$ is a $p$-group (`IsAddPGroup p G`) and an IC-group, then
$\bigoplus_{i \in \iota} G$ is an IFI-group. -/
theorem isIFI_directSum_of_isIC {ι G : Type*} [Nonempty ι] [AddCommGroup G] {p : ℕ}
    (hp : p.Prime) (hG : IsAddPGroup p G) (hIC : IsIC G) :
    IsIFI (⨁ _ : ι, G) := by
  classical
  obtain ⟨hnt, hc⟩ := (isIFI_iff_of_isAddPGroup hp hG).mp hIC.isIFI
  have hds_p : IsAddPGroup p (⨁ _ : ι, G) := isAddPGroup_directSum hG
  have hnt_ds : Nontrivial (⨁ _ : ι, G) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨g, hg0⟩ := @exists_ne G hnt 0
    refine ⟨⟨DirectSum.of (fun _ : ι ↦ G) i₀ g, 0, fun h0 ↦ hg0 ?_⟩⟩
    simpa only [DirectSum.of_eq_same, DirectSum.zero_apply] using
      congrArg (fun z : ⨁ _ : ι, G ↦ z i₀) h0
  refine (isIFI_iff_of_isAddPGroup hp hds_p).mpr ⟨hnt_ds, ?_⟩
  rcases hc with hpG | ⟨hp2G, hrank⟩
  · exact Or.inl fun x ↦ DFinsupp.ext fun i ↦ hpG (x i)
  · refine Or.inr ⟨fun x ↦ DFinsupp.ext fun i ↦ hp2G (x i), ?_⟩
    have heq : pGroupRank p (nsmulSubgroup (⨁ _ : ι, G) p) =
        pGroupRank p (⨁ _ : ι, nsmulSubgroup G p) :=
      pGroupRank_congr_same hp (directSumNsmulSubgroupAddEquiv ι G p).symm
    rw [pGroupRank_directSum hp, heq, pGroupRank_directSum hp, hrank]

private lemma mul_left_cancel_natCast_cardinal {m : ℕ} (hm : 0 < m) {a b : Cardinal}
    (h : (m : Cardinal) * a = (m : Cardinal) * b) : a = b := by
  by_cases ha : a < Cardinal.aleph0 <;> by_cases hb : b < Cardinal.aleph0
  · obtain ⟨k₁, rfl⟩ := Cardinal.lt_aleph0.mp ha
    obtain ⟨k₂, rfl⟩ := Cardinal.lt_aleph0.mp hb
    norm_cast at h
    exact congrArg (Nat.cast : ℕ → Cardinal) (Nat.eq_of_mul_eq_mul_left hm h)
  · exfalso
    have hlt : (m : Cardinal) * a < Cardinal.aleph0 :=
      Cardinal.mul_lt_aleph0 Cardinal.natCast_lt_aleph0 ha
    have hge : Cardinal.aleph0 ≤ (m : Cardinal) * b := by
      have hb_le := not_lt.mp hb
      have hm1 : (1 : Cardinal) ≤ (m : Cardinal) := by exact_mod_cast hm
      exact le_trans hb_le (le_mul_of_one_le_left' hm1)
    exact not_le_of_gt hlt (h ▸ hge)
  · exfalso
    have hlt : (m : Cardinal) * b < Cardinal.aleph0 :=
      Cardinal.mul_lt_aleph0 Cardinal.natCast_lt_aleph0 hb
    have hge : Cardinal.aleph0 ≤ (m : Cardinal) * a := by
      have ha_le := not_lt.mp ha
      have hm1 : (1 : Cardinal) ≤ (m : Cardinal) := by exact_mod_cast hm
      exact le_trans ha_le (le_mul_of_one_le_left' hm1)
    exact not_le_of_gt hlt (h.symm ▸ hge)
  · have ha_le := not_lt.mp ha
    have hb_le := not_lt.mp hb
    have hm0 : (m : Cardinal) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [Cardinal.mul_eq_max_of_aleph0_le_right hm0 ha_le,
      Cardinal.mul_eq_max_of_aleph0_le_right hm0 hb_le,
      max_eq_right (le_trans Cardinal.natCast_le_aleph0 ha_le),
      max_eq_right (le_trans Cardinal.natCast_le_aleph0 hb_le)] at h
    exact h

/-- Theorem 2.1 (`main.tex:281-283`, sharp finite characterization): for a $p$-group $G$ and a
finite nonempty index type $\iota$ (in particular, any finite $|\iota| \ge 2$),
$\bigoplus_{i \in \iota} G$ is an IFI-group if and only if $G$ is an IC-group. -/
theorem isIFI_directSum_iff_isIC {ι : Type*} [Finite ι] [Nonempty ι] {G : Type*} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) (hG : IsAddPGroup p G) :
    IsIFI (⨁ _ : ι, G) ↔ IsIC G := by
  classical
  refine ⟨fun hIFI ↦ ?_, isIFI_directSum_of_isIC hp hG⟩
  have hds_p : IsAddPGroup p (⨁ _ : ι, G) := isAddPGroup_directSum hG
  obtain ⟨hnt_ds, hc⟩ := (isIFI_iff_of_isAddPGroup hp hds_p).mp hIFI
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnt : Nontrivial G := by
    by_contra hns
    rw [not_nontrivial_iff_subsingleton] at hns
    obtain ⟨x, hx0⟩ := @exists_ne (⨁ _ : ι, G) hnt_ds 0
    exact hx0 (DFinsupp.ext fun i ↦ Subsingleton.elim (x i) 0)
  rcases hc with hp_ds | ⟨hp2_ds, hrank_ds⟩
  · have hpG : ∀ g : G, p • g = 0 := fun g ↦ by
      have h0 := congrArg (fun z : ⨁ _ : ι, G ↦ z i₀)
        (hp_ds (DirectSum.of (fun _ : ι ↦ G) i₀ g))
      rw [DFinsupp.smul_apply, DirectSum.of_eq_same, DirectSum.zero_apply] at h0
      exact h0
    exact @isIC_of_prime_nsmul_eq_zero G _ hnt p hp hpG
  · have hp2G : ∀ g : G, p ^ 2 • g = 0 := fun g ↦ by
      have h0 := congrArg (fun z : ⨁ _ : ι, G ↦ z i₀)
        (hp2_ds (DirectSum.of (fun _ : ι ↦ G) i₀ g))
      rw [DFinsupp.smul_apply, DirectSum.of_eq_same, DirectSum.zero_apply] at h0
      exact h0
    by_cases hpG : ∀ g : G, p • g = 0
    · exact @isIC_of_prime_nsmul_eq_zero G _ hnt p hp hpG
    · have heq : pGroupRank p (nsmulSubgroup (⨁ _ : ι, G) p) =
          pGroupRank p (⨁ _ : ι, nsmulSubgroup G p) :=
        pGroupRank_congr_same hp (directSumNsmulSubgroupAddEquiv ι G p).symm
      let _ : Fintype ι := Fintype.ofFinite ι
      rw [pGroupRank_directSum hp, heq, pGroupRank_directSum hp] at hrank_ds
      rw [Cardinal.mk_fintype, Cardinal.lift_natCast] at hrank_ds
      have hrankG : pGroupRank p G = pGroupRank p (nsmulSubgroup G p) :=
        Cardinal.lift_inj.mp (mul_left_cancel_natCast_cardinal Fintype.card_pos hrank_ds)
      exact isIC_of_prime_sq_nsmul_eq_zero_of_rank_eq hp hp2G hpG hrankG

/-- Discrepancy witness for Theorem 2.1 (`main.tex:275,281-283`): for the infinite
ordinal $m = \omega$ ($\iota = \mathbb{N}$), the $2$-group $G = (\mathbb{Z}/4\mathbb{Z}) \times
(\mathbb{Z}/2\mathbb{Z})$ is not an IC-group ($\mathrm{rank}(G) = 2 \ne 1 = \mathrm{rank}(2G)$),
yet $\bigoplus_{n \in \mathbb{N}} G$ is an IFI-group because
$\mathrm{rank}(\bigoplus_{\mathbb{N}} G) = \aleph_0 = \mathrm{rank}(2 \bigoplus_{\mathbb{N}} G)$. -/
theorem exists_isAddPGroup_isIFI_directSum_not_isIC :
    ∃ (G : Type) (_ : AddCommGroup G),
      IsAddPGroup 2 G ∧ IsIFI (⨁ _ : ℕ, G) ∧ ¬ IsIC G := by
  have h22 : (2 : ℕ) • ((2 : ZMod 4), (0 : ZMod 2)) = (0, 0) := by decide
  have h21 : (2 : ℕ) • ((1 : ZMod 4), (0 : ZMod 2)) = (2, 0) := by decide
  let G := ZMod 4 × ZMod 2
  have hp2G : ∀ x : G, 2 ^ 2 • x = 0 := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide
  have hG : IsAddPGroup 2 G := fun x ↦ ⟨2, hp2G x⟩
  refine ⟨G, inferInstance, hG, ?_, ?_⟩
  · have hds_p : IsAddPGroup 2 (⨁ _ : ℕ, G) := isAddPGroup_directSum hG
    have hnt_ds : Nontrivial (⨁ _ : ℕ, G) := by
      refine ⟨⟨DirectSum.of (fun _ : ℕ ↦ G) 0 ((1 : ZMod 4), (0 : ZMod 2)), 0, fun h0 ↦ ?_⟩⟩
      have h1 := congrArg (fun z : (⨁ _ : ℕ, G) ↦ (z 0).1) h0
      simp only [DirectSum.of_eq_same, DirectSum.zero_apply, Prod.fst_zero] at h1
      exact (by decide : (1 : ZMod 4) ≠ 0) h1
    refine (isIFI_iff_of_isAddPGroup Nat.prime_two hds_p).mpr
      ⟨hnt_ds, Or.inr ⟨fun x ↦ DFinsupp.ext fun i ↦ hp2G (x i), ?_⟩⟩
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Module (ZMod 2) (AddCommGroup.pSocle G 2) := AddCommGroup.instModuleZModPSocle G 2
    let _ : Module (ZMod 2) (AddCommGroup.pSocle (nsmulSubgroup G 2) 2) :=
      AddCommGroup.instModuleZModPSocle (nsmulSubgroup G 2) 2
    have hnt_S1 : Nontrivial (AddCommGroup.pSocle G 2) :=
      ⟨⟨⟨((2 : ZMod 4), (0 : ZMod 2)), (AddCommGroup.mem_pSocle_iff (A := G)).mpr h22⟩, 0,
        fun h0 ↦ (by decide : (2 : ZMod 4) ≠ 0) (congrArg (fun z ↦ z.1.1) h0)⟩⟩
    have hnt_S2 : Nontrivial (AddCommGroup.pSocle (nsmulSubgroup G 2) 2) :=
      ⟨⟨⟨⟨((2 : ZMod 4), (0 : ZMod 2)), ⟨((1 : ZMod 4), (0 : ZMod 2)), h21⟩⟩,
        (AddCommGroup.mem_pSocle_iff (A := nsmulSubgroup G 2)).mpr (Subtype.ext h22)⟩, 0,
        fun h0 ↦ (by decide : (2 : ZMod 4) ≠ 0) (congrArg (fun z ↦ z.1.1.1) h0)⟩⟩
    have hfin_S1 : Module.Finite (ZMod 2) (AddCommGroup.pSocle G 2) := Module.Finite.of_finite
    have hfin_S2 : Module.Finite (ZMod 2) (AddCommGroup.pSocle (nsmulSubgroup G 2) 2) :=
      Module.Finite.of_finite
    have hr1_ne0 : pGroupRank 2 G ≠ 0 := by rw [pGroupRank_def]; exact rank_pos.ne'
    have hr2_ne0 : pGroupRank 2 (nsmulSubgroup G 2) ≠ 0 := by
      rw [pGroupRank_def]; exact rank_pos.ne'
    have hr1_le : pGroupRank 2 G ≤ Cardinal.aleph0 := by
      rw [pGroupRank_def]; exact (Module.rank_lt_aleph0 (ZMod 2) _).le
    have hr2_le : pGroupRank 2 (nsmulSubgroup G 2) ≤ Cardinal.aleph0 := by
      rw [pGroupRank_def]; exact (Module.rank_lt_aleph0 (ZMod 2) _).le
    have heq : pGroupRank 2 (nsmulSubgroup (⨁ _ : ℕ, G) 2) =
        pGroupRank 2 (⨁ _ : ℕ, nsmulSubgroup G 2) :=
      pGroupRank_congr_same Nat.prime_two (directSumNsmulSubgroupAddEquiv ℕ G 2).symm
    rw [pGroupRank_directSum Nat.prime_two, heq, pGroupRank_directSum Nat.prime_two]
    simp only [Cardinal.lift_id, Cardinal.mk_nat]
    rw [Cardinal.mul_eq_max_of_aleph0_le_left le_rfl hr1_ne0,
      Cardinal.mul_eq_max_of_aleph0_le_left le_rfl hr2_ne0,
      max_eq_left hr1_le, max_eq_left hr2_le]
  · intro hIC
    let S₁ := AddCommGroup.pSocle G 2
    let S₂ := nsmulSubgroup G 2
    have h1b : S₁ ≠ ⊥ := fun hb ↦ by
      have hm : ((2 : ZMod 4), (0 : ZMod 2)) ∈ S₁ := by
        rw [AddCommGroup.mem_pSocle_iff]; exact Prod.ext (by decide) (by decide)
      rw [hb, AddSubgroup.mem_bot] at hm
      exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Prod.fst hm)
    have h1t : S₁ ≠ ⊤ := fun ht ↦ by
      have hm : ((1 : ZMod 4), (0 : ZMod 2)) ∈ S₁ := by rw [ht]; trivial
      rw [AddCommGroup.mem_pSocle_iff] at hm
      exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) (congrArg Prod.fst hm)
    have h2b : S₂ ≠ ⊥ := fun hb ↦ by
      have hm : ((2 : ZMod 4), (0 : ZMod 2)) ∈ S₂ :=
        ⟨((1 : ZMod 4), (0 : ZMod 2)), Prod.ext (by decide) (by decide)⟩
      rw [hb, AddSubgroup.mem_bot] at hm
      exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Prod.fst hm)
    have h2t : S₂ ≠ ⊤ := fun ht ↦ by
      rcases (by rw [ht]; trivial : ((1 : ZMod 4), (0 : ZMod 2)) ∈ S₂) with ⟨⟨a, _⟩, ha⟩
      have ha1 : (2 : ℕ) • a = (1 : ZMod 4) := congrArg Prod.fst ha
      fin_cases a <;> exact (by decide : ¬ _ = (1 : ZMod 4)) ha1
    obtain ⟨e⟩ := hIC.2 S₁ S₂ (isFullyInvariant_pSocle G 2).characteristic h1b h1t
      (isFullyInvariant_nsmulSubgroup G 2).characteristic h2b h2t
    have hS2_cases : ∀ z : S₂, z.1 = ((0 : ZMod 4), (0 : ZMod 2)) ∨
        z.1 = ((2 : ZMod 4), (0 : ZMod 2)) := by
      rintro ⟨⟨a, b⟩, ⟨x, y⟩, hxy⟩
      dsimp only
      have hxy1 : (2 : ℕ) • x = a := congrArg Prod.fst hxy
      have hxy2 : (2 : ℕ) • y = b := congrArg Prod.snd hxy
      have hy0 : b = 0 := by rw [← hxy2]; fin_cases y <;> decide
      subst hy0; rw [← hxy1]
      fin_cases x
      · exact Or.inl (Prod.ext (by decide) rfl)
      · exact Or.inr (Prod.ext (by decide) rfl)
      · exact Or.inl (Prod.ext (by decide) rfl)
      · exact Or.inr (Prod.ext (by decide) rfl)
    let emb : Fin 3 → S₁ := ![
      ⟨((0 : ZMod 4), (0 : ZMod 2)), by
        rw [AddCommGroup.mem_pSocle_iff]; exact Prod.ext (by decide) (by decide)⟩,
      ⟨((2 : ZMod 4), (0 : ZMod 2)), by
        rw [AddCommGroup.mem_pSocle_iff]; exact Prod.ext (by decide) (by decide)⟩,
      ⟨((0 : ZMod 4), (1 : ZMod 2)), by
        rw [AddCommGroup.mem_pSocle_iff]; exact Prod.ext (by decide) (by decide)⟩]
    have hemb_inj : Function.Injective emb := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd (congrArg Subtype.val hij) (by decide)
    let g : S₂ → Fin 2 := fun z ↦ if z.1.1 = 0 then 0 else 1
    have hg_inj : Function.Injective g := fun z₁ z₂ hgz ↦ by
      rcases hS2_cases z₁ with hz1 | hz1 <;> rcases hS2_cases z₂ with hz2 | hz2
      · exact Subtype.ext (hz1.trans hz2.symm)
      · exact absurd (by simpa [g, hz1, hz2] using hgz) (by decide)
      · exact absurd (by simpa [g, hz1, hz2] using hgz) (by decide)
      · exact Subtype.ext (hz1.trans hz2.symm)
    have hfinj : Function.Injective (g ∘ e ∘ emb) := hg_inj.comp (e.injective.comp hemb_inj)
    exact absurd (Fintype.card_le_of_injective _ hfinj) (by decide)

end MainTheorems

section FullTransitivityHeredity

private lemma dvd_nsmul_finset_prod {G : Type*} [AddCommGroup G] (f : Nat.Primes → ℕ)
    (T : Finset Nat.Primes) (z : G) (hz : ∀ p ∈ T, ∃ g : G, (p.1 ^ f p) • g = z) :
    ∃ g : G, (∏ p ∈ T, p.1 ^ f p) • g = z := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨z, by simp⟩
  | insert p T hp ih =>
    rcases hz p (Finset.mem_insert_self p T) with ⟨g₁, hg₁⟩
    rcases ih (fun q hq ↦ hz q (Finset.mem_insert_of_mem hq)) with ⟨g₂, hg₂⟩
    have hcop : Nat.Coprime (p.1 ^ f p) (∏ q ∈ T, q.1 ^ f q) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq ↦
        p.2.coprime_iff_not_dvd.mpr fun hdvd ↦ hp (by
          rw [Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp (p.2.dvd_of_dvd_pow hdvd))]
          exact hq))
    have hbez : (1 : ℤ) = ((p.1 ^ f p : ℕ) : ℤ) * Nat.gcdA (p.1 ^ f p) (∏ q ∈ T, q.1 ^ f q) +
        ((∏ q ∈ T, q.1 ^ f q : ℕ) : ℤ) * Nat.gcdB (p.1 ^ f p) (∏ q ∈ T, q.1 ^ f q) := by
      have h0 := Nat.gcd_eq_gcd_ab (p.1 ^ f p) (∏ q ∈ T, q.1 ^ f q)
      rw [hcop.gcd_eq_one] at h0; exact_mod_cast h0
    let u := Nat.gcdA (p.1 ^ f p) (∏ q ∈ T, q.1 ^ f q)
    let v := Nat.gcdB (p.1 ^ f p) (∏ q ∈ T, q.1 ^ f q)
    refine ⟨u • g₂ + v • g₁, ?_⟩
    rw [Finset.prod_insert hp, ← natCast_zsmul, Nat.cast_mul, zsmul_add]
    have h1 : (((p.1 ^ f p : ℕ) : ℤ) * ((∏ q ∈ T, q.1 ^ f q : ℕ) : ℤ)) • (u • g₂) =
        (((p.1 ^ f p : ℕ) : ℤ) * u) • z := by
      rw [← mul_smul, mul_right_comm, mul_smul, natCast_zsmul, hg₂]
    have h2 : (((p.1 ^ f p : ℕ) : ℤ) * ((∏ q ∈ T, q.1 ^ f q : ℕ) : ℤ)) • (v • g₁) =
        (((∏ q ∈ T, q.1 ^ f q : ℕ) : ℤ) * v) • z := by
      have hcomm : ((p.1 ^ f p : ℕ) : ℤ) * ((∏ q ∈ T, q.1 ^ f q : ℕ) : ℤ) * v =
          (((∏ q ∈ T, q.1 ^ f q : ℕ) : ℤ) * v) * ((p.1 ^ f p : ℕ) : ℤ) := by ring
      rw [← mul_smul, hcomm, mul_smul, natCast_zsmul, hg₁]
    rw [h1, h2, ← add_smul, ← hbez, one_zsmul]

private lemma prime_dvd_finset_prod {α : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset α} {f : α → ℕ} (h : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hxd⟩ := ih h2; exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩

private lemma coe_le_pHeight_finset_prod_nsmul {G : Type*} [AddCommGroup G] (y : G)
    (U : Finset Nat.Primes) (f : Nat.Primes → ℕ) (r : Nat.Primes) (hr : r ∈ U) :
    (f r : ℕ∞) ≤ pHeight G r.1 ((∏ s ∈ U, s.1 ^ f s) • y) := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun s ↦ s.1 ^ f s) hr
  exact (coe_le_pHeight_iff r.1 _ (f r)).mpr ⟨m • y, by rw [← mul_nsmul', ← hm]⟩

/-- Every homogeneous fully transitive torsion-free group of idempotent type is strongly IFI. -/
theorem isStronglyIFI_of_isHomogeneous_isFullyTransitive_isIdempotentType {G : Type*}
    [AddCommGroup G] (hhom : IsHomogeneous G) (hft : IsFullyTransitive G)
    {a : G} (ha : a ≠ 0) (hidem : IsIdempotentType (baerType G a)) :
    IsStronglyIFI G := by
  classical
  have : Nontrivial G := hhom.1
  have htf : IsAddTorsionFree G := hhom.2.1
  refine ⟨‹_›, fun F₁ F₂ hF₁ h1b hF₂ h2b ↦ ?_⟩
  suffices hiso : ∀ F : AddSubgroup G, IsFullyInvariant F → F ≠ ⊥ → Nonempty (G ≃+ F) from
    let ⟨e1⟩ := hiso F₁ hF₁ h1b; let ⟨e2⟩ := hiso F₂ hF₂ h2b; ⟨e1.symm.trans e2⟩
  intro F hFfi hFb
  obtain ⟨x₀, hx₀F, hx₀0⟩ := exists_mem_ne_zero_of_ne_bot hFb
  rcases (hhom.2.2 x₀ a hx₀0 ha).symm ▸ hidem with ⟨χ, hχ_eq, hχ_idem⟩
  have hrel : CharacteristicRel χ (characteristicSeq G x₀) := Quotient.exact hχ_eq
  let S₀ : Finset Nat.Primes := hrel.1.toFinset
  have hp_not_S₀ : ∀ p ∉ S₀, ∀ y : G, y ≠ 0 → pHeight G p.1 x₀ ≤ pHeight G p.1 y := by
    intro p hp y hy0
    have hpeq : χ p = pHeight G p.1 x₀ := by
      by_contra hne; exact hp (hrel.1.mem_toFinset.mpr hne)
    rcases hχ_idem p with h0 | htop
    · rw [← hpeq, h0]; exact bot_le
    · have hy_top : pHeight G p.1 y = ⊤ :=
        ((Quotient.exact (hhom.2.2 y x₀ hy0 hx₀0)).2 p).mpr
          (show characteristicSeq G x₀ p = ⊤ by change pHeight G p.1 x₀ = ⊤; rw [← hpeq, htop])
      rw [hy_top]; exact le_top
  have hS₀_fin : ∀ p ∈ S₀, pHeight G p.1 x₀ ≠ ⊤ := fun p hp htop ↦
    (hrel.1.mem_toFinset.mp hp) (((hrel.2 p).mpr htop).trans htop.symm)
  have hmin_spec : ∀ p ∈ S₀, ∃ (k : ℕ) (x : G), x ∈ F ∧ x ≠ 0 ∧
      pHeight G p.1 x = (k : ℕ∞) ∧ ∀ z ∈ F, z ≠ 0 → (k : ℕ∞) ≤ pHeight G p.1 z := fun p hp ↦ by
    obtain ⟨n₀, hn₀⟩ := WithTop.ne_top_iff_exists.mp (hS₀_fin p hp)
    have hP0 : ∃ m : ℕ, ∃ x ∈ F, x ≠ 0 ∧ pHeight G p.1 x = (m : ℕ∞) :=
      ⟨n₀, x₀, hx₀F, hx₀0, hn₀.symm⟩
    obtain ⟨xp, hxpF, hxp0, hxph⟩ := Nat.find_spec hP0
    refine ⟨Nat.find hP0, xp, hxpF, hxp0, hxph, fun z hzF hz0 ↦ ?_⟩
    by_cases hzt : pHeight G p.1 z = ⊤
    · rw [hzt]; exact le_top
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hzt
      rw [← hm]; exact Nat.cast_le.mpr (Nat.find_min' hP0 ⟨z, hzF, hz0, hm.symm⟩)
  choose k xp hxpF hxp0 hxp_ht hxp_min using hmin_spec
  let kExt : Nat.Primes → ℕ := fun p ↦ if hp : p ∈ S₀ then k p hp else 0
  let M : ℕ := ∏ p ∈ S₀, p.1 ^ kExt p
  have hM_pos : 0 < M := Finset.prod_pos fun p _ ↦ pow_pos p.2.pos _
  have hF_le : F ≤ nsmulSubgroup G M := fun z hzF ↦ by
    by_cases hz0 : z = 0
    · exact hz0 ▸ (nsmulSubgroup G M).zero_mem
    · rw [mem_nsmulSubgroup_iff]
      refine dvd_nsmul_finset_prod kExt S₀ z fun p hp ↦ (coe_le_pHeight_iff p.1 z (kExt p)).mp ?_
      simpa [kExt, hp] using hxp_min p hp z hzF hz0
  have hle_F : nsmulSubgroup G M ≤ F := by
    rintro _ ⟨g, rfl⟩
    by_cases hg0 : g = 0
    · change M • g ∈ F; rw [hg0, smul_zero]; exact F.zero_mem
    · let y := M • g
      have hy0 : y ≠ 0 := fun hy ↦ hg0 (htf.eq_of_nsmul_eq_nsmul_of_addCommute hM_pos.ne'
        (AddCommute.all _ _) (hy.trans (smul_zero M).symm))
      let J : Ideal ℤ :=
        { carrier := {m : ℤ | m • y ∈ F}, zero_mem' := by simp [F.zero_mem],
          add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, add_zsmul]; exact F.add_mem ha hb,
          smul_mem' := fun c _ hx ↦ by
            rw [Set.mem_ofPred_eq, smul_eq_mul, mul_zsmul]; exact F.zsmul_mem hx c }
      let f₀ : Nat.Primes → ℕ := fun p ↦
        if hp : p ∈ S₀ then WithTop.untop (pHeight G p.1 x₀) (hS₀_fin p hp) else 0
      let N₀ : ℕ := ∏ p ∈ S₀, p.1 ^ f₀ p
      have hN₀_pos : 0 < N₀ := Finset.prod_pos fun p _ ↦ pow_pos p.2.pos _
      have hN₀_J : (N₀ : ℤ) ∈ J := by
        change (N₀ : ℤ) • y ∈ F; rw [natCast_zsmul]
        have hNy0 : N₀ • y ≠ 0 := fun h0 ↦ hy0 (htf.eq_of_nsmul_eq_nsmul_of_addCommute hN₀_pos.ne'
          (AddCommute.all _ _) (h0.trans (smul_zero N₀).symm))
        obtain ⟨φ, hφ⟩ := hft x₀ (N₀ • y) hx₀0 fun p ↦ by
          by_cases hp : p ∈ S₀
          · have hdiv := coe_le_pHeight_finset_prod_nsmul y S₀ f₀ p hp
            have hfeq : (f₀ p : ℕ∞) = pHeight G p.1 x₀ := by
              simp only [f₀, hp, ↓reduceDIte]; exact WithTop.coe_untop _ _
            rwa [hfeq] at hdiv
          · exact hp_not_S₀ p hp (N₀ • y) hNy0
        exact hφ ▸ (isFullyInvariant_iff F).mp hFfi φ hx₀F
      have hN₀_supp : ∀ r : Nat.Primes, r.1 ∣ N₀ → r ∈ S₀ := fun r hr ↦ by
        obtain ⟨p, hpS, hpd⟩ := prime_dvd_finset_prod r.2 hr
        exact (Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.2 p.2).mp
          (r.2.dvd_of_dvd_pow hpd))) ▸ hpS
      have hNq : ∀ p ∈ S₀, ∃ Nq : ℕ, ¬ p.1 ∣ Nq ∧ (Nq : ℤ) ∈ J := fun q hq ↦ by
        let U := (Quotient.exact (hhom.2.2 (xp q hq) y (hxp0 q hq) hy0)).1.toFinset.filter
          fun r ↦ ¬ pHeight G r.1 (xp q hq) ≤ pHeight G r.1 y
        have hU_fin : ∀ r ∈ U, pHeight G r.1 (xp q hq) ≠ ⊤ := fun r hr htop ↦ by
          have hrel_yx := (Quotient.exact (hhom.2.2 y (xp q hq) hy0 (hxp0 q hq))).2 r
          simp only [characteristicSeq_apply] at hrel_yx
          exact (Finset.mem_filter.mp hr).2 (hrel_yx.mpr htop ▸ le_top)
        let fq : Nat.Primes → ℕ := fun r ↦
          if hr : r ∈ U then WithTop.untop (pHeight G r.1 (xp q hq)) (hU_fin r hr) else 0
        let Nq : ℕ := ∏ r ∈ U, r.1 ^ fq r
        have hq_not_U : q ∉ U := fun hqU ↦ (Finset.mem_filter.mp hqU).2 <| by
          have hdvd : q.1 ^ k q hq ∣ M := by
            convert Finset.dvd_prod_of_mem (fun p ↦ p.1 ^ kExt p) hq using 1; simp [kExt, hq]
          rcases hdvd with ⟨m, hm⟩; rw [hxp_ht q hq]
          exact (coe_le_pHeight_iff q.1 y (k q hq)).mpr ⟨m • g, by rw [← mul_nsmul', ← hm]⟩
        refine ⟨Nq, fun hdvd ↦ ?_, ?_⟩
        · obtain ⟨r, hrU, hrd⟩ := prime_dvd_finset_prod q.2 hdvd
          exact hq_not_U ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 r.2).mp
            (q.2.dvd_of_dvd_pow hrd))) ▸ hrU)
        · change (Nq : ℤ) • y ∈ F; rw [natCast_zsmul]
          obtain ⟨φ, hφ⟩ := hft (xp q hq) (Nq • y) (hxp0 q hq) fun r ↦ by
            by_cases hrU : r ∈ U
            · have hdiv := coe_le_pHeight_finset_prod_nsmul y U fq r hrU
              have hfeq : (fq r : ℕ∞) = pHeight G r.1 (xp q hq) := by
                simp only [fq, hrU, ↓reduceDIte]; exact WithTop.coe_untop _ _
              rwa [hfeq] at hdiv
            · have hle_y : pHeight G r.1 (xp q hq) ≤ pHeight G r.1 y := by
                by_contra hnot
                exact hrU (Finset.mem_filter.mpr ⟨(Quotient.exact (hhom.2.2 (xp q hq) y
                  (hxp0 q hq) hy0)).1.mem_toFinset.mpr fun heq ↦ hnot (le_of_eq heq), hnot⟩)
              exact le_trans hle_y (pHeight_le_map (nsmulAddMonoidHom Nq) r.1 y)
          exact hφ ▸ (isFullyInvariant_iff F).mp hFfi φ (hxpF q hq)
      choose Nq hNq_ndvd hNq_J using hNq
      let d := Submodule.IsPrincipal.generator J
      have hd_span : Ideal.span ({d} : Set ℤ) = J := Ideal.span_singleton_generator J
      have hd_dvd_N₀ : d ∣ (N₀ : ℤ) := Ideal.mem_span_singleton.mp (hd_span ▸ hN₀_J)
      have hd0 : d ≠ 0 := fun hd ↦ by rw [hd, zero_dvd_iff] at hd_dvd_N₀; omega
      have hd_unit : IsUnit d := Int.isUnit_iff_natAbs_eq.mpr <| by
        by_contra hd1
        obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hd1
        have hrS₀ : ⟨r, hr⟩ ∈ S₀ := hN₀_supp ⟨r, hr⟩
          (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd.mpr hrdvd).trans hd_dvd_N₀))
        exact hNq_ndvd ⟨r, hr⟩ hrS₀ (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd.mpr hrdvd).trans
          (Ideal.mem_span_singleton.mp (hd_span ▸ hNq_J ⟨r, hr⟩ hrS₀))))
      have h1J : (1 : ℤ) ∈ J := hd_span ▸ Ideal.mem_span_singleton.mpr hd_unit.dvd
      change (1 : ℤ) • y ∈ F at h1J; rwa [one_zsmul] at h1J
  have he : G ≃+ nsmulSubgroup G M := AddEquiv.ofBijective
    ((nsmulAddMonoidHom M).codRestrict (nsmulSubgroup G M) fun x ↦ ⟨x, rfl⟩)
    ⟨fun a b hab ↦ htf.eq_of_nsmul_eq_nsmul_of_addCommute hM_pos.ne' (AddCommute.all _ _)
      (congrArg Subtype.val hab), fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  exact ⟨he.trans (AddEquiv.addSubgroupCongr (le_antisymm hF_le hle_F).symm)⟩

/-- Section 2 (Proposition): Every homogeneous fully transitive torsion-free group of idempotent
type is an IFI-group. -/
theorem isIFI_of_isHomogeneous_isFullyTransitive_isIdempotentType {G : Type*} [AddCommGroup G]
    (hhom : IsHomogeneous G) (hft : IsFullyTransitive G) {a : G} (ha : a ≠ 0)
    (hidem : IsIdempotentType (baerType G a)) :
    IsIFI G :=
  (isStronglyIFI_of_isHomogeneous_isFullyTransitive_isIdempotentType hhom hft ha hidem).isIFI

/-- A direct summand of a fully transitive group is fully transitive. -/
theorem IsFullyTransitive.of_isCompl {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    (hAB : IsCompl A B) (hG : IsFullyTransitive G) :
    IsFullyTransitive A := by
  intro x y hx hxy
  let e : A × B ≃+ G := addProdEquivOfIsCompl hAB
  let πA : G →+ A := (AddMonoidHom.fst A B).comp e.symm.toAddMonoidHom
  have hπA : ∀ a : A, πA (a : G) = a := fun a ↦ by
    have hs := congrArg e.symm (by simp [e] : e (a, 0) = (a : G))
    rw [AddEquiv.symm_apply_apply] at hs; exact (congrArg Prod.fst hs).symm
  have hp_eq : ∀ (a : A) (p : ℕ), pHeight G p (a : G) = pHeight A p a := fun a p ↦
    le_antisymm (by simpa [hπA a] using pHeight_le_map πA p (a : G))
      (pHeight_le_map A.subtype p a)
  obtain ⟨φ, hφ⟩ := hG x.1 y.1 (Subtype.coe_ne_coe.mpr hx) fun p ↦ by
    rw [hp_eq, hp_eq]; exact hxy p
  refine ⟨πA.comp (φ.comp A.subtype), ?_⟩
  change πA (φ x.1) = y; rw [hφ, hπA]

/-- Section 2 (Corollary): A direct summand of a fully transitive torsion-free IFI-group is
again a fully transitive IFI-group. -/
theorem isIFI_and_isFullyTransitive_of_isCompl {G : Type*} [AddCommGroup G]
    {A B : AddSubgroup G} (hAB : IsCompl A B) (hG : IsIFI G) (hft : IsFullyTransitive G)
    [IsAddTorsionFree G] [Nontrivial A] :
    IsIFI A ∧ IsFullyTransitive A := by
  have hftA : IsFullyTransitive A := hft.of_isCompl hAB
  obtain ⟨a, ha0⟩ := exists_ne (0 : A); have haG0 : (a : G) ≠ 0 := Subtype.coe_ne_coe.mpr ha0
  rcases (isIFI_iff G).mp hG with ⟨p, _, _, hpG | ⟨hp2G, _⟩⟩ | ⟨hhom, hidem, _⟩
  · exfalso; exact haG0 (‹IsAddTorsionFree G›.eq_of_nsmul_eq_nsmul_of_addCommute
      (Nat.Prime.ne_zero ‹_›) (AddCommute.all _ _) (by simp [hpG]))
  · exfalso; exact haG0 (‹IsAddTorsionFree G›.eq_of_nsmul_eq_nsmul_of_addCommute
      (pow_ne_zero 2 (Nat.Prime.ne_zero ‹_›)) (AddCommute.all _ _) (by simp [hp2G]))
  · let e : A × B ≃+ G := addProdEquivOfIsCompl hAB
    let πA : G →+ A := (AddMonoidHom.fst A B).comp e.symm.toAddMonoidHom
    have hπA : ∀ z : A, πA (z : G) = z := fun z ↦ by
      have hs := congrArg e.symm (by simp [e] : e (z, 0) = (z : G))
      rw [AddEquiv.symm_apply_apply] at hs; exact (congrArg Prod.fst hs).symm
    have htype_eq : ∀ z : A, baerType A z = baerType G (z : G) := fun z ↦
      le_antisymm (baerType_le_map A.subtype z)
        (by simpa [hπA z] using baerType_le_map πA (z : G))
    have hhomA : IsHomogeneous A := ⟨inferInstance, inferInstance, fun x y hx hy ↦ by
      rw [htype_eq, htype_eq]
      exact hhom.2.2 x.1 y.1 (Subtype.coe_ne_coe.mpr hx) (Subtype.coe_ne_coe.mpr hy)⟩
    have hidemA : IsIdempotentType (baerType A a) := by rw [htype_eq]; exact hidem a.1 haG0
    exact ⟨isIFI_of_isHomogeneous_isFullyTransitive_isIdempotentType hhomA hftA ha0 hidemA, hftA⟩

end FullTransitivityHeredity

section ConversionAndSimplicity

/-- Proposition 2.31(i) (`main.tex:613-614`): A torsion ISI-group $G$ is an IFI-group if and only
if $G$ is a $p$-group for some prime $p$ satisfying $p^2 G = \{0\}$ and, whenever $pG \ne \{0\}$,
$\mathrm{rank}(G) = \mathrm{rank}(pG)$. -/
theorem isIFI_iff_of_isAddTorsion_isISI {G : Type*} [AddCommGroup G] (htor : IsAddTorsion G)
    (hISI : IsISI G) :
    IsIFI G ↔ ∃ p : ℕ, p.Prime ∧ IsAddPGroup p G ∧ Nontrivial G ∧
      (∀ x : G, p ^ 2 • x = 0) ∧
      (nsmulSubgroup G p ≠ ⊥ → pGroupRank p G = pGroupRank p (nsmulSubgroup G p)) := by
  constructor
  · intro hIFI
    obtain ⟨p, hp, hnt, hp_cases⟩ := (isISI_iff_of_isAddTorsion htor).mp hISI
    have hpG : IsAddPGroup p G := by
      rcases hp_cases with h | h
      · exact fun x ↦ ⟨1, by simpa using h x⟩
      · exact fun x ↦ ⟨2, h x⟩
    obtain ⟨_, hc⟩ := (isIFI_iff_of_isAddPGroup hp hpG).mp hIFI
    rcases hc with hp1 | ⟨hp2, hrank⟩
    · refine ⟨p, hp, hpG, hnt, fun x ↦ by rw [sq, mul_nsmul', hp1 x, smul_zero],
        fun hne ↦ absurd ?_ hne⟩
      exact eq_bot_iff.mpr fun _ ⟨x, hx⟩ ↦ hx ▸ hp1 x
    · exact ⟨p, hp, hpG, hnt, hp2, fun _ ↦ hrank⟩
  · rintro ⟨p, hp, hpG, hnt, hp2G, hrank⟩
    by_cases hbot : nsmulSubgroup G p = ⊥
    · exact (isIFI_iff_of_isAddPGroup hp hpG).mpr
        ⟨hnt, Or.inl fun x ↦ AddSubgroup.mem_bot.mp (hbot ▸ ⟨x, rfl⟩)⟩
    · exact (isIFI_iff_of_isAddPGroup hp hpG).mpr ⟨hnt, Or.inr ⟨hp2G, hrank hbot⟩⟩

private lemma isSISimple_int : IsSISimple ℤ := by
  refine ⟨inferInstance, fun S hSsi ↦ (em (S = ⊥)).imp id fun hSb ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨k, hkS, hk0⟩ := exists_mem_ne_zero_of_ne_bot hSb
  let I : Ideal ℤ :=
    { carrier := S, zero_mem' := S.zero_mem, add_mem' := fun ha hb ↦ S.add_mem ha hb,
      smul_mem' := fun c _ hx ↦ S.zsmul_mem hx c }
  let d := Submodule.IsPrincipal.generator I
  have hd_span : Ideal.span ({d} : Set ℤ) = I := Ideal.span_singleton_generator I
  have hd0 : d ≠ 0 := fun hd ↦ by
    have hkI : k ∈ I := hkS
    rw [← hd_span, hd, Ideal.span_singleton_zero, Ideal.mem_bot] at hkI; exact hk0 hkI
  have hS_eq : S = AddSubgroup.zmultiples d := by
    rw [← Ideal.span_singleton_toAddSubgroup_eq_zmultiples d, hd_span]; rfl
  let e : S ≃+ ℤ := (AddEquiv.addSubgroupCongr hS_eq).trans (AddSubgroup.zmultiplesEquivInt hd0)
  have hd_mem : d ∈ S := show d ∈ I from hd_span ▸ Ideal.subset_span rfl
  have he_d : e ⟨d, hd_mem⟩ = 1 := by
    have h1 : (AddEquiv.addSubgroupCongr hS_eq) ⟨d, hd_mem⟩ =
        ⟨(1 : ℤ) • d, AddSubgroup.zsmul_mem_zmultiples d 1⟩ := Subtype.ext (one_zsmul d).symm
    change AddSubgroup.zmultiplesEquivInt hd0 ((AddEquiv.addSubgroupCongr hS_eq) ⟨d, hd_mem⟩) = 1
    rw [h1, AddSubgroup.zmultiplesEquivInt_apply_zsmul]
  have h1S : (1 : ℤ) ∈ S :=
    he_d ▸ (isStronglyInvariant_iff S).mp hSsi e.toAddMonoidHom ⟨d, hd_mem⟩
  simpa using S.zsmul_mem h1S x

/-- Proposition 2.31(ii) (`main.tex:615`): There exists a mixed ISI-group which is not an IFI-group
(witnessed by $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$). -/
theorem exists_isMixed_isISI_and_not_isIFI :
    ∃ (G : Type) (_ : AddCommGroup G), IsMixed G ∧ IsISI G ∧ ¬ IsIFI G := by
  refine ⟨ZMod 2 × ℤ, inferInstance, ?_, ?_, ?_⟩
  · refine ⟨fun htor ↦ ?_, fun htf ↦ ?_⟩
    · obtain ⟨n, hn, hnx⟩ := (htor ((0 : ZMod 2), (1 : ℤ))).exists_nsmul_eq_zero
      have hn1 : (n : ℤ) * 1 = 0 := by simpa using congrArg Prod.snd hnx
      omega
    · have h10 : ((1 : ZMod 2), (0 : ℤ)) = 0 := htf.eq_of_nsmul_eq_nsmul_of_addCommute
        (n := 2) (by decide) (AddCommute.all _ _) (by decide)
      exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h10)
  · let A : AddSubgroup (ZMod 2 × ℤ) := (⊤ : AddSubgroup (ZMod 2)).map (AddMonoidHom.inl _ _)
    let B : AddSubgroup (ZMod 2 × ℤ) := (⊤ : AddSubgroup ℤ).map (AddMonoidHom.inr _ _)
    have hAB : IsCompl A B := by
      rw [isCompl_iff]
      refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
      · rintro ⟨a, b⟩ ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩
        exact Prod.ext (congrArg Prod.fst hb).symm (congrArg Prod.snd ha).symm
      · rintro ⟨a, b⟩ _
        exact AddSubgroup.mem_sup.mpr
          ⟨(a, 0), ⟨a, trivial, rfl⟩, (0, b), ⟨b, trivial, rfl⟩, by ext <;> simp⟩
    have hAb : A ≠ ⊥ := fun hb ↦ by
      have h10 : ((1 : ZMod 2), (0 : ℤ)) ∈ A := ⟨1, trivial, rfl⟩
      rw [hb, AddSubgroup.mem_bot] at h10
      exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h10)
    have hBb : B ≠ ⊥ := fun hb ↦ by
      have h01 : ((0 : ZMod 2), (1 : ℤ)) ∈ B := ⟨1, trivial, rfl⟩
      rw [hb, AddSubgroup.mem_bot] at h01
      exact one_ne_zero (congrArg Prod.snd h01)
    have hAfi : IsFullyInvariant A := by
      rw [isFullyInvariant_iff]; rintro φ ⟨a, b⟩ ⟨a', _, ha'⟩
      have hb0 : b = 0 := (congrArg Prod.snd ha').symm; subst hb0
      have h2 : (2 : ℕ) • φ (a, 0) = 0 := by
        rw [← map_nsmul, show (2 : ℕ) • (a, (0 : ℤ)) = 0 by fin_cases a <;> decide, map_zero]
      have hsnd : (φ (a, 0)).2 = 0 := by simpa using congrArg Prod.snd h2
      exact ⟨(φ (a, 0)).1, trivial, Prod.ext rfl hsnd.symm⟩
    let embA : ZMod 2 ≃+ A :=
      { toFun := fun a ↦ ⟨(a, 0), a, trivial, rfl⟩, invFun := fun x ↦ x.1.1,
        left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨⟨_, _⟩, _, _, h⟩ ↦
          Subtype.ext (Prod.ext rfl (by simpa using congrArg Prod.snd h)),
        map_add' := fun _ _ ↦ rfl }
    let embB : ℤ ≃+ B :=
      { toFun := fun n ↦ ⟨(0, n), n, trivial, rfl⟩, invFun := fun x ↦ x.1.2,
        left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨⟨_, _⟩, _, _, h⟩ ↦
          Subtype.ext (Prod.ext (by simpa using congrArg Prod.fst h) rfl),
        map_add' := fun _ _ ↦ rfl }
    have hAsis : IsSISimple A := (isSISimple_of_prime_nsmul_eq_zero Nat.prime_two
      (fun x : ZMod 2 ↦ by fin_cases x <;> decide)).congr embA
    have hBsis : IsSISimple B := isSISimple_int.congr embB
    let fBA : B →+ A :=
      { toFun := fun b ↦ ⟨((b.1.2 : ZMod 2), 0), ⟨(b.1.2 : ZMod 2), trivial, rfl⟩⟩,
        map_zero' := by ext <;> simp, map_add' := fun _ _ ↦ by ext <;> simp }
    have hfBA : fBA ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ZMod 2) = 0 := by
        simpa [fBA] using congrArg (fun x : A ↦ x.1.1)
          (DFunLike.congr_fun h0 (⟨((0 : ZMod 2), (1 : ℤ)), (1 : ℤ), trivial, rfl⟩ : B))
      exact (by decide : (1 : ZMod 2) ≠ 0) h1
    exact (isISI_prod_iff_of_isFullyInvariant hAB hAb hBb hAfi).mpr ⟨hAsis, hBsis, fBA, hfBA⟩
  · intro hIFI
    rcases (isIFI_iff (ZMod 2 × ℤ)).mp hIFI with ⟨p, hp, _, hpG | ⟨hp2G, _⟩⟩ | ⟨hhom, _, _⟩
    · exact hp.ne_zero (by exact_mod_cast (by simpa using congrArg Prod.snd (hpG (0, 1)) :
        (p : ℤ) = 0))
    · exact hp.ne_zero (eq_zero_of_pow_eq_zero (by exact_mod_cast
        (by simpa using congrArg Prod.snd (hp2G (0, 1)) : (p ^ 2 : ℤ) = 0)))
    · have h10 : ((1 : ZMod 2), (0 : ℤ)) = 0 := hhom.2.1.eq_of_nsmul_eq_nsmul_of_addCommute
        (n := 2) (by decide) (AddCommute.all _ _) (by decide)
      exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst h10)

/-- Proposition 2.31(iii) (`main.tex:617`): Every torsion-free IFI-group is a si-simple group of
idempotent type. -/
theorem isSISimple_and_idempotent_of_isIFI_of_isAddTorsionFree {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (hG : IsIFI G) :
    IsSISimple G ∧ ∀ a : G, a ≠ 0 → IsIdempotentType (baerType G a) :=
  ⟨isStronglyISI_iff_isSISimple.mp
      (isIFI_iff_isStronglyIFI_of_isAddTorsionFree.mp hG).isStronglyISI,
    fun _ ha ↦ isIdempotentType_of_isIFI_of_isAddTorsionFree hG ha⟩

/-- Subsection 2.2 (after Lemma 2.32, `main.tex:647`): Every fi-simple group is either a non-zero
elementary $p$-group for some prime $p$ or a non-zero torsion-free divisible group. -/
theorem IsFISimple.isAddPGroup_or_isDivisible_isAddTorsionFree {G : Type*} [AddCommGroup G]
    (h : IsFISimple G) :
    (∃ p : ℕ, p.Prime ∧ Nontrivial G ∧ ∀ x : G, p • x = 0) ∨
      (Nontrivial G ∧ AddCommGroup.IsDivisible G ∧ IsAddTorsionFree G) := by
  have : Nontrivial G := h.1
  rcases h.2 (AddCommGroup.torsion G) (isFullyInvariant_torsion G) with hbot | htop
  · right
    have htf : IsAddTorsionFree G := ⟨fun {n} hn a b _ hab ↦ by
      have hmem : a - b ∈ AddCommGroup.torsion G := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨n, Nat.pos_of_ne_zero hn, by rw [nsmul_sub, hab, sub_self]⟩
      rw [hbot, AddSubgroup.mem_bot] at hmem; exact sub_eq_zero.mp hmem⟩
    refine ⟨‹_›, (AddCommGroup.isDivisible_iff G).mpr fun x n hn ↦ ?_, htf⟩
    have hne : nsmulSubgroup G n ≠ ⊥ := fun hb ↦ by
      obtain ⟨y, hy0⟩ := exists_ne (0 : G)
      have hny : n • y = 0 := AddSubgroup.mem_bot.mp (hb ▸ ⟨y, rfl⟩)
      exact hy0 (htf.eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _)
        (hny.trans (smul_zero n).symm))
    exact ((h.2 _ (isFullyInvariant_nsmulSubgroup G n)).resolve_left hne ▸ trivial :
      x ∈ nsmulSubgroup G n)
  · left
    exact (isIFI_iff_of_isAddTorsion_strongly
      (fun x ↦ by rw [← AddCommGroup.mem_torsion, htop]; trivial)).mp h.isStronglyIFI

/-- Subsection 2.2 (1): Every fully transitive homogeneous torsion-free group of idempotent type
is si-simple. -/
theorem isSISimple_of_isHomogeneous_isFullyTransitive_isIdempotentType {G : Type*}
    [AddCommGroup G] (hhom : IsHomogeneous G) (hft : IsFullyTransitive G)
    {a : G} (ha : a ≠ 0) (hidem : IsIdempotentType (baerType G a)) :
    IsSISimple G :=
  isStronglyISI_iff_isSISimple.mp
    (isStronglyIFI_of_isHomogeneous_isFullyTransitive_isIdempotentType
      hhom hft ha hidem).isStronglyISI

/-- Subsection 2.2 (3): A non-zero torsion group is si-simple if and only if it is a non-zero
elementary $p$-group for some prime $p$. -/
theorem isSISimple_iff_of_isAddTorsion {G : Type*} [AddCommGroup G] (htor : IsAddTorsion G) :
    IsSISimple G ↔ ∃ p : ℕ, p.Prime ∧ Nontrivial G ∧ ∀ x : G, p • x = 0 :=
  isStronglyISI_iff_isSISimple.symm.trans (isStronglyISI_iff_of_isAddTorsion htor)

/-- Subsection 2.2 (first bullet): Every torsion-free IFI-group is a strongly ISI-group. -/
theorem IsIFI.isStronglyISI_of_isAddTorsionFree {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (hG : IsIFI G) :
    IsStronglyISI G :=
  (isIFI_iff_isStronglyIFI_of_isAddTorsionFree.mp hG).isStronglyISI

end ConversionAndSimplicity

end Papers.arxiv_2307_16224
