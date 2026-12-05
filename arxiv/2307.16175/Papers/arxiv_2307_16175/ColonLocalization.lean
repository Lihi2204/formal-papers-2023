module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
"phi-delta-S-primary submodule", arXiv:2307.16175v1 (2023-07-30),
https://arxiv.org/abs/2307.16175v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.RingTheory.Submodule.ColonLocalization
public import Mathlib.Algebra.Group.Submonoid.Saturation
public import Papers.arxiv_2307_16175.ClosureCharacterization

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Colon, Radical, Quotient, and Localization Properties of $\phi$-$\delta$-$S$-Primary Submodules

This module formalizes Section 2 Part 2 of `arXiv:2307.16175v1` (`main.tex:317-457`) strictly inside
`namespace Papers.arxiv_2307_16175` under standard Lean axioms, building on `Defs.lean`,
`MultiplicationModule.lean`, and `PaperLib.RingTheory.Submodule.ColonLocalization`:

- Passage between $N$ and its full-module colon ideal $(N :_R M)$ (`IsPhiDeltaSPrimary.colon_univ`
  and `isPhiDeltaSPrimary_of_colon_univ` for multiplication modules).
- Reduction collapse to $\delta$-$S$-primarity when $(N :_R M) N \not\subseteq \phi(N)$, together
  with $N^2 \subseteq \phi(N)$ and $\mathrm{rad}_M(\phi(N)) = \mathrm{rad}_M(N)$ in multiplication
  modules when $N$ is $\phi$-$\delta$-$S$-primary but not $\delta$-$S$-primary.
- Characterization of when every $\phi$-$\delta$-$S$-primary submodule is $\delta$-primary for
  idempotent reductions $\phi$.
- Quotient reduction $N / \phi(N)$ (`isPhiDeltaSPrimary_map_mkQ_zero_iff`).
- Submonoid transfer and saturation $S^* = S.\mathrm{saturation}.\mathrm{toSubmonoid}$
  (`IsPhiDeltaSPrimary.mono_submonoid`, `IsPhiDeltaSPrimary.of_submonoid_subset`,
  `exists_isPhiDeltaSPrimary_iff_saturate`).
- Preservation under localization (`IsPhiDeltaSPrimary.localized'`), Remark 1 (,
  `localized'_eq_top_iff_colon_univ`), and the four-way localization characterization for finitely
  generated modules (`isPhiDeltaSPrimary_tfae_localized'`).

## Main declarations

- `IsPhiDeltaSPrimary.colon_univ`, `isPhiDeltaSPrimary_of_colon_univ`: ideal-quotient bridge.
- `IsPhiDeltaSPrimary.isDeltaSPrimary_of_not_colon_univ_smul_subset`,
  `IsPhiDeltaSPrimary.mulMod_self_subset_evalSet`,
  `IsPhiDeltaSPrimary.primeRadical_eq_of_not_isDeltaSPrimary`: collapse to $\delta$-$S$-primary
  and radical identity.
- `forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff`, `isPhiDeltaSPrimary_map_mkQ_zero_iff`.
- `IsPhiDeltaSPrimary.mono_submonoid`, `IsPhiDeltaSPrimary.of_submonoid_subset`,
  `exists_isPhiDeltaSPrimary_iff_saturate`.
- `IsPhiDeltaSPrimary.localized'`, `localized'_eq_top_iff_colon_univ`,
  `isPhiDeltaSPrimary_tfae_localized'`.

## Source correspondence

- `main.tex` (`arXiv:2307.16175v1`):
  - Proposition 2.21 (, `main.tex:317-322`): `IsPhiDeltaSPrimary.colon_univ`.
  - Proposition 2.23 (, `main.tex:328-331`): `isPhiDeltaSPrimary_of_colon_univ`.
  - Proposition 2.25 (, `main.tex:339-345`):
    `IsPhiDeltaSPrimary.isDeltaSPrimary_of_not_colon_univ_smul_subset`.
  - Proposition 2.26 (, `main.tex:347-352`):
    `IsPhiDeltaSPrimary.mulMod_self_subset_evalSet`.
  - Corollary 2.27 (`main.tex:353-359`):
    `IsPhiDeltaSPrimary.primeRadical_eq_of_not_isDeltaSPrimary` (repaired to fix the same
    $s \in S$ across both hypotheses).
  - Proposition 2.28 (`main.tex:363-374`): `forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff`
    (repaired with properness and $S$-disjointness on $\phi(N)$).
  - Theorem 2.29 (`main.tex:376-384`): `isPhiDeltaSPrimary_map_mkQ_zero_iff`.
  - Submonoid inclusion remark (`main.tex:385`, repaired with
    $\delta(N :_R M) \cap S_2 = \emptyset$) and Proposition 2.31 (,
    `main.tex:392-398`): `IsPhiDeltaSPrimary.mono_submonoid`,
    `IsPhiDeltaSPrimary.of_submonoid_subset`.
  - Proposition 2.32 (`main.tex:403-411`): `exists_isPhiDeltaSPrimary_iff_saturate` on Mathlib's
    canonical `S.saturation.toSubmonoid`.
  - Proposition 2.33 (`\label{S^{-1}M}`, `main.tex:416-421`): `IsPhiDeltaSPrimary.localized'`.
  - Remark 1 (, `main.tex:427-431`): `eq_top_iff_colon_univ`,
    `localized'_eq_top_iff_colon_univ`.
  - Theorem 2.34 (`main.tex:434-457`): `isPhiDeltaSPrimary_tfae_localized'`.

## Formalization Notes

See `README.md#formalization-notes` for Corollary 2.27 (same $s \in S$ requirement),
Proposition 2.28 (properness and disjointness on $\phi(N)$), the submonoid inclusion remark
(`main.tex:385`, requiring $\delta(N :_R M) \cap S_2 = \emptyset$), and Theorem 2.34 standing
compatibility `S⁻¹ δ(N : M) ∩ R = δ(S⁻¹(N : M) ∩ R)` and `(3)` ambient module `S⁻¹ M`.
-/

public section

namespace Papers.arxiv_2307_16175

open Submodule

section ColonBridge

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Proposition 2.21**: If $N$ is a $\phi$-$\delta$-$S$-primary submodule of $M$
associated to $s \in S$ and $\phi_R(N :_R M) = (\phi(N) :_R M)$, then $(N :_R M)$ is a
$\phi_R$-$\delta$-$S$-primary ideal of $R$ associated to $s \in S$. -/
theorem IsPhiDeltaSPrimary.colon_univ {φ : SubmoduleReduction R M} {φ_R : SubmoduleReduction R R}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hφ : φ_R.evalSet (N.colon Set.univ) = {r : R | ∀ m : M, r • m ∈ φ.evalSet N})
    (hN : IsPhiDeltaSPrimary φ δ S N s) :
    IsPhiDeltaSPrimaryIdeal φ_R δ S (N.colon Set.univ) s := by
  refine ⟨colon_univ_ne_top_iff.mpr hN.1, hN.2.1.mono_left (δ.le_apply _), fun {a b} hab hnot ↦ ?_⟩
  simp only [hφ, Set.mem_ofPred_eq, not_forall] at hnot
  obtain ⟨m₀, hm₀⟩ := hnot
  have hIK_le : Ideal.span {b} • (Ideal.span {a} • (⊤ : Submodule R M)) ≤ N := by
    rw [← mul_smul, Ideal.span_singleton_mul_span_singleton, mul_comm b a]
    refine smul_le.mpr fun r hr x _ ↦ ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [mul_comm, mul_smul]
    exact N.smul_mem c (mem_colon_univ_iff.mp hab x)
  have hIK_not : ¬ ((Ideal.span {b} • (Ideal.span {a} • (⊤ : Submodule R M)) : Submodule R M) :
      Set M) ⊆ φ.evalSet N := by
    intro hsub
    refine hm₀ (hsub (SetLike.mem_coe.mpr ?_))
    rw [← mul_smul, Ideal.span_singleton_mul_span_singleton, mul_comm b a]
    simpa only [← mul_smul] using smul_mem_smul (Ideal.mem_span_singleton_self (a * b))
      (mem_top : m₀ ∈ ⊤)
  rcases (isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule hN.1 hN.2.1).mp hN
      (Ideal.span {b}) (Ideal.span {a} • (⊤ : Submodule R M)) hIK_le hIK_not with hI | hK
  · exact Or.inr (hI b (Ideal.mem_span_singleton_self b))
  · refine Or.inl (mem_colon_univ_iff.mpr fun x ↦ ?_)
    have hx := hK (a • x) (smul_mem_smul (Ideal.mem_span_singleton_self a) mem_top)
    rwa [← mul_smul] at hx

/-- **Proposition 2.23**: Over a multiplication module $M$ with
$\delta(N :_R M) \cap S = \emptyset$, if $\phi_R(N :_R M) = (\phi(N) :_R M)$ and $(N :_R M)$ is a
$\phi_R$-$\delta$-$S$-primary ideal associated to $s \in S$, then $N$ is a
$\phi$-$\delta$-$S$-primary submodule of $M$ associated to $s \in S$. -/
theorem isPhiDeltaSPrimary_of_colon_univ [IsMultiplicationModule R M]
    {φ : SubmoduleReduction R M} {φ_R : SubmoduleReduction R R}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R))
    (hφ : φ_R.evalSet (N.colon Set.univ) = {r : R | ∀ m : M, r • m ∈ φ.evalSet N})
    (hI : IsPhiDeltaSPrimaryIdeal φ_R δ S (N.colon Set.univ) s) :
    IsPhiDeltaSPrimary φ δ S N s := by
  have hN_ne : N ≠ ⊤ := colon_univ_ne_top_iff.mp hI.1
  refine (isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule hN_ne hdisj).mpr
    fun I K hIK hnot ↦ ?_
  have hK_eq : K.colon Set.univ • (⊤ : Submodule R M) = K := colon_univ_smul_top_eq K
  have hIJ_le : I * K.colon Set.univ ≤ N.colon Set.univ := by
    rw [le_colon_univ_iff_smul_top_le, mul_smul, hK_eq]
    exact hIK
  have hIJ_not : ¬ ((I * K.colon Set.univ : Ideal R) : Set R) ⊆
      φ_R.evalSet (N.colon Set.univ) := by
    intro hsub
    have h0_mem : (0 : R) ∈ φ_R.evalSet (N.colon Set.univ) :=
      hsub (I * K.colon Set.univ).zero_mem
    rw [hφ] at h0_mem
    have h0M : (0 : M) ∈ φ.evalSet N := by simpa using h0_mem (0 : M)
    obtain ⟨L, hL, _⟩ := SubmoduleReduction.exists_eq_some_of_mem_evalSet h0M
    refine hnot fun x hx ↦ ?_
    rw [SubmoduleReduction.evalSet_eq_coe_of_eq_some hL]
    have hx' : x ∈ (I * K.colon Set.univ) • (⊤ : Submodule R M) := by
      rwa [mul_smul, hK_eq]
    refine smul_induction_on hx' (fun r hr m _ ↦ ?_) fun u v hu hv ↦ L.add_mem hu hv
    have hr_eval := hsub hr
    rw [hφ] at hr_eval
    simpa only [SubmoduleReduction.evalSet_eq_coe_of_eq_some hL] using hr_eval m
  have hI_sub : IsPhiDeltaSPrimary φ_R δ S (N.colon Set.univ : Submodule R R) s :=
    (isPhiDeltaSPrimaryIdeal_iff_submodule_of_disjoint hdisj).mp hI
  have hI_colon : ((N.colon Set.univ : Submodule R R).colon Set.univ) = N.colon Set.univ :=
    colon_univ
  have hIJ_sub : I • (K.colon Set.univ : Submodule R R) ≤ N.colon Set.univ := by
    rwa [Ideal.smul_eq_mul]
  have hIJ_not' : ¬ ((I • (K.colon Set.univ : Submodule R R) : Submodule R R) : Set R) ⊆
      φ_R.evalSet (N.colon Set.univ) := by
    rwa [Ideal.smul_eq_mul]
  rcases (isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule hI.1
      (hI_colon.symm ▸ hdisj)).mp hI_sub I (K.colon Set.univ) hIJ_sub hIJ_not' with
      hleft | hright
  · rw [hI_colon] at hleft
    exact Or.inl hleft
  · refine Or.inr fun k hk ↦ ?_
    rw [← hK_eq] at hk
    refine smul_induction_on hk (fun b hb m _ ↦ ?_) fun u v hu hv ↦ by
      rw [smul_add]
      exact N.add_mem hu hv
    have hsb : (s : R) * b ∈ N.colon Set.univ := by simpa only [smul_eq_mul] using hright b hb
    rw [smul_comm, ← mul_smul, mul_comm b (s : R)]
    exact mem_colon_univ_iff.mp hsb m

/-- **Proposition 2.25**: If $N$ is $\phi$-$\delta$-$S$-primary associated to
$s \in S$ and $(N :_R M) N \not\subseteq \phi(N)$, then $N$ is $\delta$-$S$-primary associated to
$s \in S$. -/
theorem IsPhiDeltaSPrimary.isDeltaSPrimary_of_not_colon_univ_smul_subset
    {φ : SubmoduleReduction R M} {δ : IdealExpansion R} {S : Submonoid R}
    {N : Submodule R M} {s : S} (hN : IsPhiDeltaSPrimary φ δ S N s)
    (hnot : ¬ ((N.colon Set.univ • N : Submodule R M) : Set M) ⊆ φ.evalSet N) :
    IsDeltaSPrimary δ S N s := by
  refine ⟨hN.1, hN.2.1, fun {a m} ham ↦ ?_⟩
  by_cases ha_not : a • m ∉ φ.evalSet N
  · exact hN.2.2 ham ha_not
  · rw [not_not] at ha_not
    obtain ⟨L, hL, haL⟩ := SubmoduleReduction.exists_eq_some_of_mem_evalSet ha_not
    have heval : φ.evalSet N = (L : Set M) := SubmoduleReduction.evalSet_eq_coe_of_eq_some hL
    by_cases haN : ∃ n ∈ N, a • n ∉ φ.evalSet N
    · obtain ⟨n, hnN, han⟩ := haN
      have hsum_mem : a • (m + n) ∈ N := by
        rw [smul_add]
        exact N.add_mem ham (N.smul_mem a hnN)
      have hsum_not : a • (m + n) ∉ φ.evalSet N := by
        rw [smul_add, heval]
        intro hsum
        apply han
        rw [heval]
        exact SetLike.mem_coe.mpr (by simpa only [add_sub_cancel_left] using L.sub_mem hsum haL)
      rcases hN.2.2 hsum_mem hsum_not with hsa | hsmn
      · exact Or.inl hsa
      · rw [smul_add] at hsmn
        exact Or.inr (by
          have hsub := N.sub_mem hsmn (N.smul_mem (s : R) hnN)
          simpa only [add_sub_cancel_right] using hsub)
    · push Not at haN
      by_cases hbm : ∃ b ∈ N.colon Set.univ, b • m ∉ φ.evalSet N
      · obtain ⟨b, hbcol, hbm'⟩ := hbm
        have hbmN : b • m ∈ N := mem_colon_univ_iff.mp hbcol m
        have hsum_mem : (a + b) • m ∈ N := by
          rw [add_smul]
          exact N.add_mem ham hbmN
        have hsum_not : (a + b) • m ∉ φ.evalSet N := by
          rw [add_smul, heval]
          intro hsum
          apply hbm'
          rw [heval]
          exact SetLike.mem_coe.mpr (by simpa only [add_sub_cancel_left] using L.sub_mem hsum haL)
        rcases hN.2.2 hsum_mem hsum_not with hsab | hsm
        · have hsb : (s : R) * b ∈ δ (N.colon Set.univ) :=
            δ.le_apply _ ((N.colon Set.univ).mul_mem_left (s : R) hbcol)
          rw [mul_add] at hsab
          exact Or.inl (by
            have hsub := (δ (N.colon Set.univ)).sub_mem hsab hsb
            simpa only [add_sub_cancel_right] using hsub)
        · exact Or.inr hsm
      · push Not at hbm
        have hex : ∃ b ∈ N.colon Set.univ, ∃ m' ∈ N, b • m' ∉ φ.evalSet N := by
          by_contra hnone
          refine hnot fun x hx ↦ ?_
          rw [heval]
          refine smul_induction_on hx (fun r hr y hy ↦ ?_) fun u v hu hv ↦ L.add_mem hu hv
          by_contra hxy
          exact hnone ⟨r, hr, y, hy, by rwa [heval]⟩
        obtain ⟨b, hbcol, m', hm'N, hbm'⟩ := hex
        have hsum_mem : (a + b) • (m + m') ∈ N := by
          rw [add_smul, smul_add, smul_add]
          exact N.add_mem (N.add_mem ham (N.smul_mem a hm'N))
            (N.add_mem (mem_colon_univ_iff.mp hbcol m) (mem_colon_univ_iff.mp hbcol m'))
        have hsum_not : (a + b) • (m + m') ∉ φ.evalSet N := by
          rw [add_smul, smul_add, smul_add, heval]
          intro hsum
          apply hbm'
          rw [heval] at haN hbm ⊢
          have h12 : a • m + a • m' ∈ L := L.add_mem haL (haN m' hm'N)
          have h34 : b • m + b • m' ∈ L := by
            have hsub := L.sub_mem hsum h12
            simpa only [add_sub_cancel_left] using hsub
          have hsub' := L.sub_mem h34 (hbm b hbcol)
          exact SetLike.mem_coe.mpr (by simpa only [add_sub_cancel_left] using hsub')
        rcases hN.2.2 hsum_mem hsum_not with hsab | hsmm'
        · have hsb : (s : R) * b ∈ δ (N.colon Set.univ) :=
            δ.le_apply _ ((N.colon Set.univ).mul_mem_left (s : R) hbcol)
          rw [mul_add] at hsab
          exact Or.inl (by
            have hsub := (δ (N.colon Set.univ)).sub_mem hsab hsb
            simpa only [add_sub_cancel_right] using hsub)
        · rw [smul_add] at hsmm'
          exact Or.inr (by
            have hsub := N.sub_mem hsmm' (N.smul_mem (s : R) hm'N)
            simpa only [add_sub_cancel_right] using hsub)

/-- **Proposition 2.26**: If $N$ is $\phi$-$\delta$-$S$-primary associated to
$s \in S$ but is not $\delta$-$S$-primary associated to $s \in S$, then
$N \cdot_M N \subseteq \phi(N)$. -/
theorem IsPhiDeltaSPrimary.mulMod_self_subset_evalSet {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : IsPhiDeltaSPrimary φ δ S N s) (hnot : ¬ IsDeltaSPrimary δ S N s) :
    ((mulMod N N : Submodule R M) : Set M) ⊆ φ.evalSet N := by
  by_contra hsub
  exact hnot (hN.isDeltaSPrimary_of_not_colon_univ_smul_subset (by simpa [mulMod_def] using hsub))

/-- **Corollary 2.27 (`main.tex:353-359`, repaired)**: In a multiplication $R$-module $M$, if $N$ is
$\phi$-$\delta$-$S$-primary associated to $s \in S$ but is not $\delta$-$S$-primary associated to
the same $s \in S$, then $\phi(N)$ is a submodule $L$ satisfying
`primeRadical L = primeRadical N`. -/
theorem IsPhiDeltaSPrimary.primeRadical_eq_of_not_isDeltaSPrimary [IsMultiplicationModule R M]
    {φ : SubmoduleReduction R M} {δ : IdealExpansion R} {S : Submonoid R}
    {N : Submodule R M} {s : S} (hN : IsPhiDeltaSPrimary φ δ S N s)
    (hnot : ¬ IsDeltaSPrimary δ S N s) :
    ∃ L : Submodule R M, φ N = some L ∧ primeRadical L = primeRadical N := by
  have hsub := hN.mulMod_self_subset_evalSet hnot
  have h0 : (0 : M) ∈ φ.evalSet N := hsub (mulMod N N).zero_mem
  obtain ⟨L, hL, _⟩ := SubmoduleReduction.exists_eq_some_of_mem_evalSet h0
  refine ⟨L, hL, le_antisymm (primeRadical_mono (SubmoduleReduction.le_of_eq_some hL)) ?_⟩
  rw [← primeRadical_mulMod_self N]
  refine primeRadical_mono fun x hx ↦ ?_
  have hx' := hsub hx
  rwa [SubmoduleReduction.evalSet_eq_coe_of_eq_some hL] at hx'

end ColonBridge

section IdempotentAndQuotient

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **Proposition 2.28 (`main.tex:363-374`, idempotent $\phi$, repaired)**: Let $\phi$ be an
idempotent submodule reduction of $M$ ($\phi(N) = \phi(\phi(N))$ whenever $\phi(N)$ is a
submodule). Then every $\phi$-$\delta$-$S$-primary submodule of $M$ is $\delta$-primary iff
(i) for every submodule $N$ with $\phi(N) = L$ proper and $\delta(L :_R M) \cap S = \emptyset$, $L$
is $\delta$-primary, and (ii) every $\delta$-$S$-primary submodule of $M$ is $\delta$-primary. -/
theorem forall_isPhiDeltaSPrimary_imp_isDeltaPrimary_iff {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R}
    (hφ_idem : ∀ N L : Submodule R M, φ N = some L → φ L = some L) :
    (∀ (N : Submodule R M) (s : S), IsPhiDeltaSPrimary φ δ S N s → IsDeltaPrimary δ N) ↔
      ((∀ (N L : Submodule R M), φ N = some L → L ≠ ⊤ →
          Disjoint (δ (L.colon Set.univ) : Set R) (S : Set R) → IsDeltaPrimary δ L) ∧
        ∀ (N : Submodule R M) (s : S), IsDeltaSPrimary δ S N s → IsDeltaPrimary δ N) := by
  refine ⟨fun h ↦ ⟨fun N L hNL hL_ne hL_disj ↦ ?_, fun N s hN ↦ ?_⟩,
    fun ⟨hφ_prim, hδ_prim⟩ N s hN ↦ ?_⟩
  · refine h L 1 ⟨hL_ne, hL_disj, fun {a m} ham hnot ↦ False.elim (hnot ?_)⟩
    rw [SubmoduleReduction.evalSet_def, hφ_idem N L hNL, SubmoduleReduction.optToSet_some]
    exact ham
  · exact h N s (hN.isPhiDeltaSPrimary φ)
  · refine hδ_prim N s ⟨hN.1, hN.2.1, fun {a m} ham ↦ ?_⟩
    by_cases hmφ : a • m ∈ φ.evalSet N
    · cases hφN : φ N with
      | none =>
        rw [SubmoduleReduction.evalSet_def, hφN, SubmoduleReduction.optToSet_none] at hmφ
        exact False.elim hmφ
      | some L =>
        rw [SubmoduleReduction.evalSet_def, hφN, SubmoduleReduction.optToSet_some] at hmφ
        have hLN : L ≤ N := SubmoduleReduction.le_of_eq_some hφN
        have hL_ne : L ≠ ⊤ := fun htop ↦ hN.1 (top_unique (htop.symm.le.trans hLN))
        have hL_disj : Disjoint (δ (L.colon Set.univ) : Set R) (S : Set R) :=
          hN.2.1.mono_left (δ.mono (colon_mono hLN Set.Subset.rfl))
        rcases (hφ_prim N L hφN hL_ne hL_disj).2 hmφ with hmL | haL
        · exact Or.inr (N.smul_mem (s : R) (hLN hmL))
        · exact Or.inl ((δ (N.colon Set.univ)).mul_mem_left (s : R)
            (δ.mono (colon_mono hLN Set.Subset.rfl) haL))
    · exact hN.2.2 ham hmφ

end IdempotentAndQuotient

section QuotientAndSaturation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Theorem 2.29 (`main.tex:376-384`, $N / \phi(N)$)**: Let $N \le M$ be a submodule with
$\phi(N) = L$. Then $N$ is $\phi$-$\delta$-$S$-primary in $M$ associated to $s \in S$ iff
$N / L$ is $\phi_0$-$\delta$-$S$-primary in $M / L$ associated to $s \in S$. -/
theorem isPhiDeltaSPrimary_map_mkQ_zero_iff {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} {N L : Submodule R M} {s : S} (hφ : φ N = some L) :
    IsPhiDeltaSPrimary φ δ S N s ↔
      IsPhiDeltaSPrimary (SubmoduleReduction.zero R (M ⧸ L)) δ S (N.map L.mkQ) s := by
  have hLN : L ≤ N := SubmoduleReduction.le_of_eq_some hφ
  have hcomap : (N.map L.mkQ).comap L.mkQ = N := by
    rw [comap_map_mkQ, sup_eq_right.mpr hLN]
  have hcolon : (N.map L.mkQ).colon Set.univ = N.colon Set.univ := colon_univ_map_mkQ hLN
  have hne : N ≠ ⊤ ↔ N.map L.mkQ ≠ ⊤ := by
    refine ⟨fun h htop ↦ h ?_, fun h htop ↦ h ?_⟩
    · rw [← hcomap, htop, comap_top]
    · rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr (mkQ_surjective L)]
  have heval : φ.evalSet N = (L : Set M) := SubmoduleReduction.evalSet_eq_coe_of_eq_some hφ
  rw [isPhiDeltaSPrimary_def, isPhiDeltaSPrimary_def, hcolon]
  refine and_congr hne (and_congr Iff.rfl ⟨fun h {a m'} ham' hm' ↦ ?_, fun h {a m} ham hm ↦ ?_⟩)
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective L m'
    change L.mkQ (a • m) ∈ N.map L.mkQ at ham'
    have ham : a • m ∈ N := by
      rw [← hcomap, mem_comap]
      exact ham'
    have hnot : a • m ∉ φ.evalSet N := by
      rw [heval]
      intro haL
      apply hm'
      rw [SubmoduleReduction.evalSet_zero, Set.mem_singleton_iff]
      change L.mkQ (a • m) = 0
      exact (Submodule.Quotient.mk_eq_zero L).mpr haL
    rcases h ham hnot with hsa | hsm
    · exact Or.inl hsa
    · exact Or.inr (mem_map_of_mem hsm)
  · have ham' : a • L.mkQ m ∈ N.map L.mkQ := by
      rw [← map_smul]
      exact mem_map_of_mem ham
    have hnot' : a • L.mkQ m ∉ (SubmoduleReduction.zero R (M ⧸ L)).evalSet (N.map L.mkQ) := by
      rw [SubmoduleReduction.evalSet_zero, Set.mem_singleton_iff, ← map_smul]
      intro h0
      exact hm (heval ▸ (Submodule.Quotient.mk_eq_zero L).mp h0)
    rcases h ham' hnot' with hsa | hsm
    · exact Or.inl hsa
    · refine Or.inr ?_
      rw [← hcomap, mem_comap, map_smul]
      exact hsm

/-- Remark (`main.tex:385`, repaired): If $S_1 \subseteq S_2$ are submonoids, $N$ is
$\phi$-$\delta$-$S_1$-primary associated to $s \in S_1$, and
$\delta(N :_R M) \cap S_2 = \emptyset$, then $N$ is $\phi$-$\delta$-$S_2$-primary associated to
$s \in S_2$. -/
theorem IsPhiDeltaSPrimary.mono_submonoid {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂) {N : Submodule R M} {s : S₁}
    (hN : IsPhiDeltaSPrimary φ δ S₁ N s)
    (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S₂ : Set R)) :
    IsPhiDeltaSPrimary φ δ S₂ N ⟨s, hS s.2⟩ :=
  ⟨hN.1, hdisj, fun _ _ ham hn ↦ hN.2.2 ham hn⟩

/-- **Proposition 2.31**: Let $S_1 \subseteq S_2$ be multiplicatively closed
subsets of $R$ such that for any $s \in S_2$ there exists $t \in S_2$ with $s t \in S_1$. If $N$
is $\phi$-$\delta$-$S_2$-primary associated to $s \in S_2$, then $N$ is
$\phi$-$\delta$-$S_1$-primary associated to $s t \in S_1$. -/
theorem IsPhiDeltaSPrimary.of_submonoid_subset {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S₁ S₂ : Submonoid R} (hS : S₁ ≤ S₂)
    (hreach : ∀ s ∈ S₂, ∃ t ∈ S₂, s * t ∈ S₁) {N : Submodule R M} {s : S₂}
    (hN : IsPhiDeltaSPrimary φ δ S₂ N s) :
    ∃ (t : S₂) (ht : (s : R) * t ∈ S₁), IsPhiDeltaSPrimary φ δ S₁ N ⟨(s : R) * t, ht⟩ := by
  obtain ⟨t, htS₂, hst⟩ := hreach s s.2
  refine ⟨⟨t, htS₂⟩, hst, hN.1, hN.2.1.mono_right (fun x hx ↦ hS hx), fun {a m} ham hnot ↦ ?_⟩
  rcases hN.2.2 ham hnot with hsa | hsm
  · refine Or.inl ?_
    have heq : (⟨(s : R) * t, hst⟩ : S₁).1 * a = t * ((s : R) * a) := by
      dsimp only
      ring
    rw [heq]
    exact (δ (N.colon Set.univ)).mul_mem_left t hsa
  · refine Or.inr ?_
    have heq : (⟨(s : R) * t, hst⟩ : S₁).1 • m = t • ((s : R) • m) := by
      dsimp only
      rw [mul_comm (s : R) t, mul_smul]
    rw [heq]
    exact N.smul_mem t hsm

/-- **Proposition 2.32 (`main.tex:403-411`)**: $N$ is $\phi$-$\delta$-$S$-primary in $M$ iff $N$
is $\phi$-$\delta$-$S^*$-primary in $M$, where $S^* = S.\mathrm{saturation}.\mathrm{toSubmonoid}$
(characterized in `Mathlib.RingTheory.Localization.Saturation` as
$\{x \in R \mid \frac{x}{1} \in U(S^{-1} R)\}$). -/
theorem exists_isPhiDeltaSPrimary_iff_saturate {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} :
    (∃ s : S, IsPhiDeltaSPrimary φ δ S N s) ↔
      (∃ s : S.saturation.toSubmonoid,
        IsPhiDeltaSPrimary φ δ S.saturation.toSubmonoid N s) := by
  constructor
  · rintro ⟨s, hN⟩
    have hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S.saturation.toSubmonoid : Set R) := by
      rw [Set.disjoint_left]
      intro r hr hrS
      obtain ⟨y, hry⟩ :=
        Submonoid.mem_saturation_iff.mp (SaturatedSubmonoid.mem_toSubmonoid.mp hrS)
      exact Set.disjoint_left.mp hN.2.1 ((δ (N.colon Set.univ)).mul_mem_right y hr) hry
    exact ⟨⟨s.1, Submonoid.le_toSubmonoid_saturation s.2⟩,
      hN.mono_submonoid Submonoid.le_toSubmonoid_saturation hdisj⟩
  · rintro ⟨s, hN⟩
    have hreach :
        ∀ x ∈ S.saturation.toSubmonoid, ∃ t ∈ S.saturation.toSubmonoid, x * t ∈ S := by
      intro x hx
      obtain ⟨y, hxy⟩ :=
        Submonoid.mem_saturation_iff.mp (SaturatedSubmonoid.mem_toSubmonoid.mp hx)
      have hy : y ∈ S.saturation.toSubmonoid :=
        SaturatedSubmonoid.mem_toSubmonoid.mpr
          (Submonoid.mem_saturation_iff.mpr ⟨x, by rwa [mul_comm]⟩)
      exact ⟨y, hy, hxy⟩
    obtain ⟨t, ht, hres⟩ :=
      hN.of_submonoid_subset Submonoid.le_toSubmonoid_saturation hreach
    exact ⟨⟨(s : R) * t, ht⟩, hres⟩

end QuotientAndSaturation

section LocalizationTheorems

variable {R : Type*} (R_S : Type*) [CommRing R] [CommRing R_S] [Algebra R R_S]
variable (S : Submonoid R) [IsLocalization S R_S]
variable {M M_S : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M_S] [Module R M_S]
variable [Module R_S M_S] [IsScalarTower R R_S M_S] (f : M →ₗ[R] M_S) [IsLocalizedModule S f]

/-- **Remark 1**: $N = \top$ iff $(N :_R M) = \top$, and $S^{-1} N = S^{-1} M$ iff
$(S^{-1} N :_{S^{-1} R} S^{-1} M) = S^{-1} R$. -/
theorem eq_top_iff_colon_univ (N : Submodule R M) :
    N = ⊤ ↔ N.colon Set.univ = ⊤ :=
  colon_univ_eq_top_iff.symm

/-- Second part of Remark 1 for localized modules. -/
theorem localized'_eq_top_iff_colon_univ (N : Submodule R M) :
    N.localized' R_S S f = ⊤ ↔ (N.localized' R_S S f).colon Set.univ = ⊤ :=
  colon_univ_eq_top_iff.symm

/-- Localization compatibility for a submodule reduction $\phi$ and $\phi_S$. -/
def ReductionLocalizedCompat (φ : SubmoduleReduction R M)
    (φ_S : SubmoduleReduction R_S M_S) : Prop :=
  ∀ K : Submodule R M,
    φ_S.evalSet (K.localized' R_S S f) =
      (φ K).elim ∅ (fun L ↦ (L.localized' R_S S f : Set M_S))

/-- Definitional unfolding of `ReductionLocalizedCompat`. -/
theorem reductionLocalizedCompat_def {φ : SubmoduleReduction R M}
    {φ_S : SubmoduleReduction R_S M_S} :
    ReductionLocalizedCompat R_S S f φ φ_S ↔
      ∀ K : Submodule R M,
        φ_S.evalSet (K.localized' R_S S f) =
          (φ K).elim ∅ (fun L ↦ (L.localized' R_S S f : Set M_S)) :=
  Iff.rfl

/-- Localization compatibility for an ideal expansion $\delta$ and $\delta_S$. -/
def ExpansionLocalizedCompat (δ : IdealExpansion R) (δ_S : IdealExpansion R_S) : Prop :=
  ∀ I : Ideal R,
    δ_S (I.localized' R_S S (Algebra.linearMap R R_S)) =
      (δ I).localized' R_S S (Algebra.linearMap R R_S)

/-- Definitional unfolding of `ExpansionLocalizedCompat`. -/
theorem expansionLocalizedCompat_def {δ : IdealExpansion R} {δ_S : IdealExpansion R_S} :
    ExpansionLocalizedCompat R_S S δ δ_S ↔
      ∀ I : Ideal R,
        δ_S (I.localized' R_S S (Algebra.linearMap R R_S)) =
          (δ I).localized' R_S S (Algebra.linearMap R R_S) :=
  Iff.rfl

private lemma disjoint_localized'_image_of_disjoint {I : Ideal R}
    (hdisj : Disjoint (I : Set R) (S : Set R)) :
    Disjoint (I.localized' R_S S (Algebra.linearMap R R_S) : Set R_S)
      (S.map (algebraMap R R_S) : Set R_S) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨s, hsS, rfl⟩
  have hmem : (Algebra.linearMap R R_S) s ∈ I.localized' R_S S (Algebra.linearMap R R_S) := hx
  rw [apply_mem_localized'_iff] at hmem
  obtain ⟨v, hv⟩ := hmem
  have hsv : (v : R) * s ∈ I := by simpa [smul_eq_mul] using hv
  exact Set.disjoint_left.mp hdisj hsv (S.mul_mem v.2 hsS)

private lemma colon_univ_localized'_ne_top_of_disjoint [Module.Finite R M]
    {δ : IdealExpansion R} {δ_S : IdealExpansion R_S}
    (hδ : ExpansionLocalizedCompat R_S S δ δ_S) {N : Submodule R M}
    (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R)) :
    Disjoint (δ_S ((N.localized' R_S S f).colon Set.univ) : Set R_S)
      (S.map (algebraMap R R_S) : Set R_S) := by
  rw [colon_univ_localized' R_S f N, hδ (N.colon Set.univ)]
  exact disjoint_localized'_image_of_disjoint R_S S hdisj

/-- **Proposition 2.33 (`\label{S^{-1}M}`)**: Under localization compatibility of $\phi$ and
$\delta$ on a finitely generated $R$-module $M$, if $N$ is $\phi$-$\delta$-$S$-primary associated
to $s \in S$, then $S^{-1} N$ is $\phi_S$-$\delta_S$-$S$-primary in $S^{-1} M$ associated to
$\frac{s}{1}$. -/
theorem IsPhiDeltaSPrimary.localized' [Module.Finite R M]
    {φ : SubmoduleReduction R M} {φ_S : SubmoduleReduction R_S M_S}
    {δ : IdealExpansion R} {δ_S : IdealExpansion R_S}
    (hφ : ReductionLocalizedCompat R_S S f φ φ_S)
    (hδ : ExpansionLocalizedCompat R_S S δ δ_S)
    {N : Submodule R M} {s : S} (hN : IsPhiDeltaSPrimary φ δ S N s) :
    IsPhiDeltaSPrimary φ_S δ_S (S.map (algebraMap R R_S)) (N.localized' R_S S f)
      ⟨algebraMap R R_S s, ⟨s, s.2, rfl⟩⟩ := by
  have hdisj : Disjoint (δ_S ((N.localized' R_S S f).colon Set.univ) : Set R_S)
      (S.map (algebraMap R R_S) : Set R_S) :=
    colon_univ_localized'_ne_top_of_disjoint R_S S f hδ hN.2.1
  have hne : N.localized' R_S S f ≠ ⊤ :=
    (localized'_ne_top_iff_disjoint_colon_univ_of_finite R_S f).mpr
      (hN.2.1.mono_left (δ.le_apply _))
  refine ⟨hne, hdisj, fun {a' m'} ham' hnot' ↦ ?_⟩
  obtain ⟨⟨a, t₁⟩, rfl⟩ := IsLocalization.mk'_surjective S a'
  obtain ⟨⟨m, t₂⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f m'
  dsimp only [Function.uncurry_apply_pair] at ham' hnot' ⊢
  rw [IsLocalizedModule.mk'_smul_mk', mk'_mem_localized'_iff] at ham'
  obtain ⟨u, hu⟩ := ham'
  have hu_mem : (a * (u : R)) • m ∈ N := by
    rwa [mul_comm a (u : R), mul_smul]
  have hu_not : (a * (u : R)) • m ∉ φ.evalSet N := by
    intro hmem
    obtain ⟨L, hL, haumL⟩ := SubmoduleReduction.exists_eq_some_of_mem_evalSet hmem
    refine hnot' ?_
    rw [hφ N, hL]
    dsimp only [Option.elim]
    rw [IsLocalizedModule.mk'_smul_mk']
    exact SetLike.mem_coe.mpr (mk'_mem_localized'_iff.mpr ⟨u, by
      simpa only [mul_comm a (u : R), mul_smul] using haumL⟩)
  rcases hN.2.2 hu_mem hu_not with hsa | hsm
  · refine Or.inl ?_
    rw [colon_univ_localized' R_S f N, hδ (N.colon Set.univ)]
    have hsmem : IsLocalization.mk' R_S ((s : R) * (a * (u : R))) (t₁ * u) ∈
        (δ (N.colon Set.univ)).localized' R_S S (Algebra.linearMap R R_S) := by
      rw [IsLocalization.mk'_eq_mk', mk'_mem_localized'_iff]
      exact ⟨1, by simpa only [OneMemClass.coe_one, one_smul] using hsa⟩
    have heq : (algebraMap R R_S s : R_S) * IsLocalization.mk' R_S a t₁ =
        IsLocalization.mk' R_S ((s : R) * (a * (u : R))) (t₁ * u) := by
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      calc
        ((algebraMap R R_S ↑s) * IsLocalization.mk' R_S a t₁) * algebraMap R R_S ↑(t₁ * u)
          = algebraMap R R_S ↑s *
              ((IsLocalization.mk' R_S a t₁ * algebraMap R R_S ↑t₁) * algebraMap R R_S ↑u) := by
            rw [Submonoid.coe_mul, map_mul]
            ring
        _ = algebraMap R R_S ↑s * (algebraMap R R_S a * algebraMap R R_S ↑u) := by
            rw [mul_comm (IsLocalization.mk' R_S a t₁), IsLocalization.mk'_spec' R_S a t₁]
        _ = algebraMap R R_S ((s : R) * (a * (u : R))) := by
            rw [map_mul, map_mul]
    simpa only [heq] using hsmem
  · refine Or.inr ?_
    have heq : (algebraMap R R_S s : R_S) • IsLocalizedModule.mk' f m t₂ =
        IsLocalizedModule.mk' f ((s : R) • m) t₂ := by
      rw [algebraMap_smul, IsLocalizedModule.mk'_smul]
    rw [heq]
    exact mk'_mem_localized'_of_mem hsm t₂

private lemma localized'_colon_univ_comap_eq {N : Submodule R M} {s : S}
    (hcol_le : ∀ t ∈ S, (N.colon Set.univ).colon {t} ≤ (N.colon Set.univ).colon {(s : R)}) :
    Ideal.comap (algebraMap R R_S)
        ((N.colon Set.univ).localized' R_S S (Algebra.linearMap R R_S)) =
      (N.colon Set.univ).colon {(s : R)} := by
  ext r
  rw [Ideal.mem_comap, ← Algebra.linearMap_apply, apply_mem_localized'_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ hcol_le t.1 t.2 ?_, fun hr ↦ ⟨s, ?_⟩⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    simpa only [smul_eq_mul] using ht
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hr
    simpa only [smul_eq_mul] using hr

private lemma localized'_comap_eq {N : Submodule R M} {s : S}
    (hN_le : ∀ t ∈ S, colonElem N t ≤ colonElem N (s : R)) :
    ((N.localized' R_S S f).restrictScalars R).comap f = colonElem N (s : R) := by
  ext m
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, apply_mem_localized'_iff,
    mem_colonElem_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ hN_le t.1 t.2 ht, fun hm ↦ ⟨s, hm⟩⟩

/-- **Theorem 2.34 (`main.tex:434-457`, localization four-way equivalence)**: For a finitely
generated $R$-module $M$ and proper submodule $N \le M$ with $\delta(N :_R M) \cap S = \emptyset$,
assuming localization compatibility of $\phi$ and $\delta$, scalar-residual compatibility on
$(N :_R M)$ and $N$, $S^{-1}\delta(N :_R M) \cap R = \delta(S^{-1}(N :_R M) \cap R)$, and
$\phi(N) = (\phi(N) :_M s)$ with $(\phi(N) :_M t) \subseteq (\phi(N) :_M s)$ for all $t \in S$,
the following are equivalent:
(1) $N$ is $\phi$-$\delta$-$S$-primary associated to $s$;
(2) $(N :_M s)$ is $\phi$-$\delta$-primary;
(3) $S^{-1} N$ is $\phi_S$-$\delta_S$-primary in $S^{-1} M$ and $(N :_M t) \le (N :_M s)$ and
    $((N :_R M) :_R t) \le ((N :_R M) :_R s)$ for all $t \in S$;
(4) $S^{-1} N$ is $\phi_S$-$\delta_S$-primary in $S^{-1} M$, $S^{-1} N \cap M = (N :_M s)$, and
    $S^{-1}(N :_R M) \cap R = ((N :_R M) :_R s)$. -/
theorem isPhiDeltaSPrimary_tfae_localized' [Module.Finite R M]
    {φ : SubmoduleReduction R M} {φ_S : SubmoduleReduction R_S M_S}
    {δ : IdealExpansion R} {δ_S : IdealExpansion R_S}
    (hφ : ReductionLocalizedCompat R_S S f φ φ_S)
    (hδ : ExpansionLocalizedCompat R_S S δ δ_S)
    {N : Submodule R M} (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R))
    (hδ_compat : ∀ a : R,
      δ ((N.colon Set.univ).colon {a}) = (δ (N.colon Set.univ)).colon {a})
    (hφ_compat : ∀ a : R,
      φ.evalSet (colonElem N a) = {m : M | a • m ∈ φ.evalSet N})
    (hδ_contr :
      Ideal.comap (algebraMap R R_S)
          ((δ (N.colon Set.univ)).localized' R_S S (Algebra.linearMap R R_S)) =
        δ (Ideal.comap (algebraMap R R_S)
          ((N.colon Set.univ).localized' R_S S (Algebra.linearMap R R_S))))
    {s : S}
    (hφ_s : φ.evalSet N = {m : M | (s : R) • m ∈ φ.evalSet N})
    (hφ_S : ∀ t ∈ S, {m : M | t • m ∈ φ.evalSet N} ⊆ {m : M | (s : R) • m ∈ φ.evalSet N}) :
    List.TFAE
      [IsPhiDeltaSPrimary φ δ S N s,
       IsPhiDeltaPrimary φ δ (colonElem N (s : R)),
       IsPhiDeltaPrimary φ_S δ_S (N.localized' R_S S f) ∧
         (∀ t ∈ S, colonElem N t ≤ colonElem N (s : R)) ∧
         (∀ t ∈ S, (N.colon Set.univ).colon {t} ≤ (N.colon Set.univ).colon {(s : R)}),
       IsPhiDeltaPrimary φ_S δ_S (N.localized' R_S S f) ∧
         ((N.localized' R_S S f).restrictScalars R).comap f = colonElem N (s : R) ∧
         Ideal.comap (algebraMap R R_S)
           ((N.colon Set.univ).localized' R_S S (Algebra.linearMap R R_S)) =
           (N.colon Set.univ).colon {(s : R)}] := by
  have hne : N ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ δ (N.colon Set.univ) := by
      rw [htop, top_colon, IdealExpansion.apply_top]
      exact Submodule.mem_top
    exact Set.disjoint_left.mp hdisj h1 S.one_mem
  have hcolon_ne : colonElem N (s : R) ≠ ⊤ := by
    intro htop
    have hs_mem : (s : R) ∈ δ (N.colon Set.univ) :=
      δ.le_apply _ (mem_colon_univ_iff.mpr fun m ↦ mem_colonElem_iff.mp (htop ▸ mem_top))
    exact Set.disjoint_left.mp hdisj hs_mem s.2
  have hloc_ne : N.localized' R_S S f ≠ ⊤ :=
    (localized'_ne_top_iff_disjoint_colon_univ_of_finite R_S f).mpr
      (hdisj.mono_left (δ.le_apply _))
  tfae_have 1 → 2 := by
    intro hN
    refine ⟨hcolon_ne, fun {a m} ham hnot ↦ ?_⟩
    rw [hφ_compat, Set.mem_ofPred_eq] at hnot
    have hnot_s : (s : R) • (a • m) ∉ φ.evalSet N := by
      intro hmem
      exact hnot hmem
    have hsam : (s : R) • (a • m) ∈ N := mem_colonElem_iff.mp ham
    have hsa : a • ((s : R) • m) ∈ N := by rwa [smul_comm] at hsam
    have hsa_not : a • ((s : R) • m) ∉ φ.evalSet N := by
      rwa [smul_comm]
    rcases hN.2.2 hsa hsa_not with ha | hsm
    · refine Or.inr ?_
      rw [colonElem_colon_univ, hδ_compat]
      exact mem_colon_singleton.mpr (by simpa [smul_eq_mul, mul_comm] using ha)
    · have hsm2 : ((s : R) * (s : R)) • m ∈ N := by
        rw [mul_smul]
        exact hsm
      by_cases hsm_not : (s : R) • ((s : R) • m) ∈ φ.evalSet N
      · have hsm1 : (s : R) • m ∈ φ.evalSet N := by
          have hset : (s : R) • m ∈ {x : M | (s : R) • x ∈ φ.evalSet N} := hsm_not
          exact hφ_s ▸ hset
        have hmem_s : m ∈ φ.evalSet N := by
          have hset : m ∈ {x : M | (s : R) • x ∈ φ.evalSet N} := hsm1
          exact hφ_s ▸ hset
        have ha_mem : (s : R) • (a • m) ∈ φ.evalSet N := by
          obtain ⟨L, hL, hmL⟩ := SubmoduleReduction.exists_eq_some_of_mem_evalSet hmem_s
          rw [SubmoduleReduction.evalSet_eq_coe_of_eq_some hL]
          exact L.smul_mem (s : R) (L.smul_mem a hmL)
        exact False.elim (hnot ha_mem)
      · have hsm_not' : ((s : R) * (s : R)) • m ∉ φ.evalSet N := by
          rwa [mul_smul]
        have hss := hN.2.2
        rcases hss (a := (s : R) * (s : R)) (m := m) hsm2 hsm_not' with hs3_mem | hsm_mem
        · exact False.elim (Set.disjoint_left.mp hdisj hs3_mem (S.mul_mem s.2 (S.mul_mem s.2 s.2)))
        · exact Or.inl hsm_mem
  tfae_have 2 → 3 := by
    intro hNs
    have h1 : IsPhiDeltaPrimary φ_S δ_S (N.localized' R_S S f) := by
      refine ⟨hloc_ne, fun {a' m'} ham' hnot' ↦ ?_⟩
      obtain ⟨⟨a, t₁⟩, rfl⟩ := IsLocalization.mk'_surjective S a'
      obtain ⟨⟨m, t₂⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f m'
      dsimp only [Function.uncurry_apply_pair] at ham' hnot' ⊢
      rw [IsLocalizedModule.mk'_smul_mk', mk'_mem_localized'_iff] at ham'
      obtain ⟨u, hu⟩ := ham'
      have hu_mem : ((u : R) * a) • m ∈ colonElem N (s : R) :=
        le_colonElem N (s : R) (by rwa [mul_smul])
      have hu_not : ((u : R) * a) • m ∉ φ.evalSet (colonElem N (s : R)) := by
        intro hmem
        rw [hφ_compat, Set.mem_ofPred_eq] at hmem
        have hmem_u : ((u : R) * a) • m ∈ φ.evalSet N := by
          have hset : ((u : R) * a) • m ∈ {x : M | (s : R) • x ∈ φ.evalSet N} := hmem
          exact hφ_s ▸ hset
        obtain ⟨L, hL, huL⟩ := SubmoduleReduction.exists_eq_some_of_mem_evalSet hmem_u
        refine hnot' ?_
        rw [hφ N, hL]
        dsimp only [Option.elim]
        rw [IsLocalizedModule.mk'_smul_mk']
        exact SetLike.mem_coe.mpr (mk'_mem_localized'_iff.mpr ⟨u, by rwa [← mul_smul]⟩)
      rcases hNs.2 hu_mem hu_not with hm_col | ha_col
      · refine Or.inl ?_
        rw [mk'_mem_localized'_iff]
        exact ⟨s, mem_colonElem_iff.mp hm_col⟩
      · refine Or.inr ?_
        rw [colonElem_colon_univ, hδ_compat] at ha_col
        have huas : (s : R) * ((u : R) * a) ∈ δ (N.colon Set.univ) := by
          simpa [smul_eq_mul, mul_comm] using mem_colon_singleton.mp ha_col
        rw [colon_univ_localized' R_S f N, hδ (N.colon Set.univ)]
        have hsmem : IsLocalization.mk' R_S ((s : R) * ((u : R) * a)) (t₁ * (s * u)) ∈
            (δ (N.colon Set.univ)).localized' R_S S (Algebra.linearMap R R_S) := by
          rw [IsLocalization.mk'_eq_mk', mk'_mem_localized'_iff]
          exact ⟨1, by simpa only [OneMemClass.coe_one, one_smul] using huas⟩
        have heq : IsLocalization.mk' R_S a t₁ =
            IsLocalization.mk' R_S ((s : R) * ((u : R) * a)) (t₁ * (s * u)) := by
          apply IsLocalization.eq_mk'_iff_mul_eq.mpr
          calc
            IsLocalization.mk' R_S a t₁ * algebraMap R R_S ↑(t₁ * (s * u))
              = (IsLocalization.mk' R_S a t₁ * algebraMap R R_S ↑t₁) *
                  (algebraMap R R_S ↑s * algebraMap R R_S ↑u) := by
                rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul]
                ring
            _ = algebraMap R R_S a * (algebraMap R R_S ↑s * algebraMap R R_S ↑u) := by
                rw [mul_comm (IsLocalization.mk' R_S a t₁), IsLocalization.mk'_spec' R_S a t₁]
            _ = algebraMap R R_S ((s : R) * ((u : R) * a)) := by
                rw [map_mul, map_mul]
                ring
        simpa only [heq] using hsmem
    have h2 : ∀ t ∈ S, colonElem N t ≤ colonElem N (s : R) := by
      intro t ht m hm
      by_cases hmφ : t • m ∈ φ.evalSet N
      · have hm_s : m ∈ φ.evalSet N := by
          have hset : m ∈ {x : M | (s : R) • x ∈ φ.evalSet N} := hφ_S t ht hmφ
          exact hφ_s ▸ hset
        exact le_colonElem N (s : R) (φ.evalSet_subset N hm_s)
      · have htm_col : t • m ∈ colonElem N (s : R) :=
          le_colonElem N (s : R) (mem_colonElem_iff.mp hm)
        have htm_not : t • m ∉ φ.evalSet (colonElem N (s : R)) := by
          rw [hφ_compat, Set.mem_ofPred_eq]
          intro hmem
          have hset : t • m ∈ {x : M | (s : R) • x ∈ φ.evalSet N} := hmem
          exact hmφ (hφ_s ▸ hset)
        rcases hNs.2 htm_col htm_not with hm_s | ht_col
        · exact hm_s
        · rw [colonElem_colon_univ, hδ_compat] at ht_col
          have hst : (s : R) * t ∈ δ (N.colon Set.univ) := by
            simpa [smul_eq_mul, mul_comm] using mem_colon_singleton.mp ht_col
          exact False.elim (Set.disjoint_left.mp hdisj hst (S.mul_mem s.2 ht))
    have h3 : ∀ t ∈ S, (N.colon Set.univ).colon {t} ≤ (N.colon Set.univ).colon {(s : R)} := by
      intro t ht r hr
      rw [mem_colon_singleton, smul_eq_mul] at hr ⊢
      rw [mul_comm r (s : R), mem_colon_univ_iff]
      intro m
      rw [mul_smul, ← mem_colonElem_iff]
      refine h2 t ht ?_
      rw [mem_colonElem_iff, ← mul_smul, mul_comm t r]
      exact mem_colon_univ_iff.mp hr m
    exact ⟨h1, h2, h3⟩
  tfae_have 3 → 4 := by
    rintro ⟨hloc, hN_le, hcol_le⟩
    exact ⟨hloc, localized'_comap_eq R_S S f hN_le, localized'_colon_univ_comap_eq R_S S hcol_le⟩
  tfae_have 4 → 1 := by
    rintro ⟨hloc, hN_eq, hcol_eq⟩
    refine ⟨hne, hdisj, fun {a m} ham hnot ↦ ?_⟩
    have hfm_not : (algebraMap R R_S a : R_S) • f m ∉ φ_S.evalSet (N.localized' R_S S f) := by
      intro hmem
      rw [hφ N] at hmem
      cases hφN : φ N with
      | none =>
        rw [hφN] at hmem
        exact False.elim hmem
      | some L =>
        rw [hφN] at hmem
        dsimp only [Option.elim] at hmem
        have hmem' : f (a • m) ∈ L.localized' R_S S f := by
          rw [map_smul, ← algebraMap_smul R_S a (f m)]
          exact hmem
        rw [apply_mem_localized'_iff] at hmem'
        obtain ⟨t, ht⟩ := hmem'
        have htm : (t : R) • (a • m) ∈ φ.evalSet N := by
          rw [SubmoduleReduction.evalSet_def, hφN, SubmoduleReduction.optToSet_some]
          exact ht
        have hsm_mem : (s : R) • (a • m) ∈ φ.evalSet N := hφ_S t.1 t.2 htm
        have hset : a • m ∈ {x : M | (s : R) • x ∈ φ.evalSet N} := hsm_mem
        exact hnot (hφ_s ▸ hset)
    have hfm_mem : (algebraMap R R_S a : R_S) • f m ∈ N.localized' R_S S f := by
      rw [algebraMap_smul R_S a (f m), ← map_smul]
      exact apply_mem_localized'_of_mem ham
    rcases hloc.2 hfm_mem hfm_not with hm_loc | ha_loc
    · refine Or.inr ?_
      have hm_comap : m ∈ ((N.localized' R_S S f).restrictScalars R).comap f := hm_loc
      rw [hN_eq, mem_colonElem_iff] at hm_comap
      exact hm_comap
    · refine Or.inl ?_
      rw [colon_univ_localized' R_S f N, hδ (N.colon Set.univ)] at ha_loc
      have ha_comap : a ∈ Ideal.comap (algebraMap R R_S)
          ((δ (N.colon Set.univ)).localized' R_S S (Algebra.linearMap R R_S)) := ha_loc
      rw [hδ_contr, hcol_eq, hδ_compat, mem_colon_singleton, smul_eq_mul, mul_comm] at ha_comap
      exact ha_comap
  tfae_finish

end LocalizationTheorems

end Papers.arxiv_2307_16175
