module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
"phi-delta-S-primary submodule", arXiv:2307.16175v1 (2023-07-30),
https://arxiv.org/abs/2307.16175v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2307_16175.Defs

import PaperLib.RingTheory.Submodule.Prime

/-!
# Homomorphisms, Quotient Correspondence, and Twin-Zero Characterization

This module formalizes Section 3 of `arXiv:2307.16175v1` strictly inside
`namespace Papers.arxiv_2307_16175` under standard Lean axioms, developing $(\phi, \phi')$-linear
maps, invariance of $\phi$-$\delta$-$S$-primary submodules under epimorphisms and quotients, and the
$\phi$-$\delta$-$S$-twin zero and free twin zero theory.

## Main declarations

- `IsPhiHom`, `isPhiHom_def`, `IsPhiHom.evalSet_comap`, `IsPhiHom.id`, `IsPhiHom.comp`:
  $(\phi, \phi')$-homomorphisms of $R$-modules satisfying
  $\phi(f^{-1}(N')) = f^{-1}(\phi'(N'))$.
- `colon_univ_map_of_surjective`, `evalSet_map_of_isPhiHom`: preservation of full-module colon
  ideals and submodule reductions under surjective $(\phi, \phi')$-homomorphisms when
  $\ker f \le N$.
- `isPhiDeltaSPrimary_map_iff`, `IsPhiDeltaSPrimary.comap`,
  `isPhiDeltaSPrimary_comap_iff_of_surjective`: direct and inverse image invariance of
  $\phi$-$\delta$-$S$-primary submodules under $(\phi, \phi')$-epimorphisms.
- `phiDeltaSPrimaryQuotientOrderIso`, `phiDeltaSPrimaryQuotientOrderIsoExists`: order
  isomorphisms between $\phi$-$\delta$-$S$-primary submodules of $M$ containing $K$ and
  $\phi'$-$\delta$-$S$-primary submodules of $M / K$, for both fixed $s \in S$ and existential
  $\exists s \in S$.
- `IsTwinZero`, `isTwinZero_def`, `IsTwinZero.smul_mem`,
  `exists_isTwinZero_of_isPhiDeltaSPrimary_of_not_isDeltaSPrimary`, `IsFreeTwinZeroWrt`,
  `isFreeTwinZeroWrt_def`, `IsFreeTwinZero`, `isFreeTwinZero_def`, `isFreeTwinZero_iff`,
  `isFreeTwinZero_iff_forall`, `IsDeltaSPrimary.isFreeTwinZero`: $\phi$-$\delta$-$S$-twin zeros,
  free twin zero submodules, and their characterization.

## Source correspondence

- `main.tex` (`arXiv:2307.16175v1`, Section 3, lines 459--511):
  - $(\phi, \phi')$-homomorphism (`main.tex:461`): `IsPhiHom`.
  - Remark 2 (, `main.tex:463-471`): `colon_univ_map_of_surjective`,
    `evalSet_map_of_isPhiHom`.
  - Theorem 3.1 (, `main.tex:472-479`): `isPhiDeltaSPrimary_map_iff`.
  - Corollary 3.2 (`main.tex:481-488`): `IsPhiDeltaSPrimary.comap`,
    `isPhiDeltaSPrimary_comap_iff_of_surjective`.
  - Theorem 3.3 (, `main.tex:490-492`): `phiDeltaSPrimaryQuotientOrderIso`,
    `phiDeltaSPrimaryQuotientOrderIsoExists`.
  - Definition 3.4 (`main.tex:494-496`): `IsTwinZero`,
    `exists_isTwinZero_of_isPhiDeltaSPrimary_of_not_isDeltaSPrimary`.
  - Definition 3.5 (`main.tex:498-501`): `IsFreeTwinZeroWrt`, `IsFreeTwinZero`.
  - Theorem 3.6 (`main.tex:503-511`): `isFreeTwinZero_iff`, `isFreeTwinZero_iff_forall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16175

open Submodule

/-! ### $(\phi, \phi')$-homomorphisms and Remark 2 -/

section PhiHom

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M']

/-- An $R$-linear map $f : M \to M'$ is a $(\phi, \phi')$-homomorphism if
$\phi(f^{-1}(N')) = f^{-1}(\phi'(N'))$ for every submodule $N' \le M'$. -/
def IsPhiHom (φ : SubmoduleReduction R M) (φ' : SubmoduleReduction R M')
    (f : M →ₗ[R] M') : Prop :=
  ∀ N' : Submodule R M', φ.evalSet (N'.comap f) = f ⁻¹' φ'.evalSet N'

/-- Definitional unfolding of `IsPhiHom`. -/
theorem isPhiHom_def {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R M'}
    {f : M →ₗ[R] M'} :
    IsPhiHom φ φ' f ↔ ∀ N' : Submodule R M', φ.evalSet (N'.comap f) = f ⁻¹' φ'.evalSet N' :=
  Iff.rfl

/-- Evaluation of a $(\phi, \phi')$-homomorphism on a pulled-back submodule. -/
theorem IsPhiHom.evalSet_comap {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R M'}
    {f : M →ₗ[R] M'} (hf : IsPhiHom φ φ' f) (N' : Submodule R M') :
    φ.evalSet (N'.comap f) = f ⁻¹' φ'.evalSet N' :=
  hf N'

/-- The identity linear map is a $(\phi, \phi)$-homomorphism. -/
theorem IsPhiHom.id (φ : SubmoduleReduction R M) : IsPhiHom φ φ (LinearMap.id : M →ₗ[R] M) :=
  fun _ ↦ rfl

/-- Composition of $(\phi, \phi')$- and $(\phi', \phi'')$-homomorphisms is a
$(\phi, \phi'')$-homomorphism. -/
theorem IsPhiHom.comp {M'' : Type*} [AddCommMonoid M''] [Module R M'']
    {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R M'}
    {φ'' : SubmoduleReduction R M''} {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''}
    (hg : IsPhiHom φ' φ'' g) (hf : IsPhiHom φ φ' f) :
    IsPhiHom φ φ'' (g.comp f) := by
  intro N''
  rw [Submodule.comap_comp, hf (N''.comap g), hg N'']
  rfl

end PhiHom

section EpimorphismInvariance

variable {R M M' : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- Remark 2(1): if $f : M \to M'$ is surjective and $\ker f \le N$, then
$(N :_R M) = (f(N) :_R M')$. -/
theorem colon_univ_map_of_surjective {f : M →ₗ[R] M'} (hf : Function.Surjective f)
    {N : Submodule R M} (hker : LinearMap.ker f ≤ N) :
    N.colon Set.univ = (N.map f).colon Set.univ := by
  rw [← Submodule.colon_univ_comap_of_surjective hf (N.map f),
    Submodule.comap_map_eq_self hker]

/-- Remark 2(2): if $f : M \to M'$ is a surjective $(\phi, \phi')$-homomorphism
and $\ker f \le N$, then $f(\phi(N)) = \phi'(f(N))$. -/
theorem evalSet_map_of_isPhiHom {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R M'}
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) (hfφ : IsPhiHom φ φ' f)
    {N : Submodule R M} (hker : LinearMap.ker f ≤ N) :
    f '' φ.evalSet N = φ'.evalSet (N.map f) := by
  rw [← Set.image_preimage_eq (φ'.evalSet (N.map f)) hf, ← hfφ.evalSet_comap (N.map f),
    Submodule.comap_map_eq_self hker]

private theorem ne_top_iff_map_ne_top_of_surjective {f : M →ₗ[R] M'}
    (hf : Function.Surjective f) {N : Submodule R M} (hker : LinearMap.ker f ≤ N) :
    N ≠ ⊤ ↔ N.map f ≠ ⊤ := by
  refine not_congr ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  · rw [← Submodule.comap_map_eq_self hker, htop, Submodule.comap_top]

/-- Theorem 3.1: if $f : M \to M'$ is a surjective
$(\phi, \phi')$-homomorphism and $\ker f \le N$, then $N$ is $\phi$-$\delta$-$S$-primary
associated to $s \in S$ if and only if $f(N)$ is $\phi'$-$\delta$-$S$-primary associated to $s$. -/
theorem isPhiDeltaSPrimary_map_iff {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R M'}
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) (hfφ : IsPhiHom φ φ' f)
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} (hker : LinearMap.ker f ≤ N)
    {s : S} :
    IsPhiDeltaSPrimary φ δ S N s ↔ IsPhiDeltaSPrimary φ' δ S (N.map f) s := by
  rw [isPhiDeltaSPrimary_def, isPhiDeltaSPrimary_def,
    ← ne_top_iff_map_ne_top_of_surjective hf hker, ← colon_univ_map_of_surjective hf hker]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h {a m'} ham' hn' ↦ ?_,
    fun h {a m} ham hn ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := hf m'
    have ham : a • m ∈ N := by
      rw [← Submodule.comap_map_eq_self hker, Submodule.mem_comap, map_smul]
      exact ham'
    have hn : a • m ∉ φ.evalSet N := fun hmem ↦ by
      apply hn'
      rw [← evalSet_map_of_isPhiHom hf hfφ hker]
      exact ⟨a • m, hmem, map_smul f a m⟩
    rcases h ham hn with ha | hm
    · exact Or.inl ha
    · exact Or.inr (by simpa only [map_smul] using Submodule.mem_map_of_mem (f := f) hm)
  · have ham' : a • f m ∈ N.map f := by
      rw [← map_smul]
      exact Submodule.mem_map_of_mem ham
    have hn' : a • f m ∉ φ'.evalSet (N.map f) := fun hmem ↦ by
      apply hn
      rw [← Submodule.comap_map_eq_self hker, hfφ.evalSet_comap (N.map f), Set.mem_preimage,
        map_smul]
      exact hmem
    rcases h ham' hn' with ha | hm'
    · exact Or.inl ha
    · refine Or.inr ?_
      rw [← Submodule.comap_map_eq_self hker, Submodule.mem_comap, map_smul]
      exact hm'

/-- Converse half of Corollary 3.2 in the additive-group setting: for a surjective
$(\phi, \phi')$-homomorphism $f$, $N'$ is $\phi'$-$\delta$-$S$-primary associated to $s$ iff
$f^{-1}(N')$ is $\phi$-$\delta$-$S$-primary associated to $s$. -/
theorem isPhiDeltaSPrimary_comap_iff_of_surjective {φ : SubmoduleReduction R M}
    {φ' : SubmoduleReduction R M'} {f : M →ₗ[R] M'} (hf : Function.Surjective f)
    (hfφ : IsPhiHom φ φ' f) {δ : IdealExpansion R} {S : Submonoid R}
    {N' : Submodule R M'} {s : S} :
    IsPhiDeltaSPrimary φ δ S (N'.comap f) s ↔ IsPhiDeltaSPrimary φ' δ S N' s := by
  have hker : LinearMap.ker f ≤ N'.comap f := fun _ hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact N'.zero_mem
  rw [isPhiDeltaSPrimary_map_iff hf hfφ hker, Submodule.map_comap_eq_of_surjective hf]

end EpimorphismInvariance

section ComapSemiring

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M']

/-- Corollary 3.2: if $f : M \to M'$ is a surjective $(\phi, \phi')$-homomorphism and
$N' \le M'$ is $\phi'$-$\delta$-$S$-primary associated to $s \in S$, then $f^{-1}(N')$ is
$\phi$-$\delta$-$S$-primary associated to $s$. -/
theorem IsPhiDeltaSPrimary.comap {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R M'}
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) (hfφ : IsPhiHom φ φ' f)
    {δ : IdealExpansion R} {S : Submonoid R} {N' : Submodule R M'} {s : S}
    (hN' : IsPhiDeltaSPrimary φ' δ S N' s) :
    IsPhiDeltaSPrimary φ δ S (N'.comap f) s := by
  rw [isPhiDeltaSPrimary_def]
  refine ⟨fun htop ↦ hN'.1 ?_, ?_, fun {a m} ham hn ↦ ?_⟩
  · rw [← Submodule.map_comap_eq_of_surjective hf N', htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  · rw [Submodule.colon_univ_comap_of_surjective hf N']
    exact hN'.2.1
  · have ham' : a • f m ∈ N' := by
      rw [← map_smul]
      exact ham
    have hn' : a • f m ∉ φ'.evalSet N' := fun hmem ↦
      hn (by rw [hfφ.evalSet_comap N', Set.mem_preimage, map_smul]; exact hmem)
    rcases hN'.2.2 ham' hn' with ha | hm'
    · rw [Submodule.colon_univ_comap_of_surjective hf N']
      exact Or.inl ha
    · exact Or.inr (by simpa only [Submodule.mem_comap, map_smul] using hm')

end ComapSemiring

/-! ### Quotient correspondence (Theorem 3.3 / ) -/

section QuotientCorrespondence

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Theorem 3.3 (, fixed $s \in S$): when $K.\mathrm{mkQ} : M \to M / K$ is a
$(\phi, \phi')$-homomorphism, mapping along $K.\mathrm{mkQ}$ and pulling back along
$K.\mathrm{mkQ}$ give an order isomorphism between $\phi$-$\delta$-$S$-primary submodules of $M$
containing $K$ (associated to $s$) and $\phi'$-$\delta$-$S$-primary submodules of $M / K$
(associated to $s$). -/
@[expose] def phiDeltaSPrimaryQuotientOrderIso (K : Submodule R M)
    {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R (M ⧸ K)}
    (hφ : IsPhiHom φ φ' K.mkQ) (δ : IdealExpansion R) (S : Submonoid R) (s : S) :
    {N : Submodule R M // K ≤ N ∧ IsPhiDeltaSPrimary φ δ S N s} ≃o
      {N' : Submodule R (M ⧸ K) // IsPhiDeltaSPrimary φ' δ S N' s} where
  toFun N := ⟨N.1.map K.mkQ,
    (isPhiDeltaSPrimary_map_iff (Submodule.mkQ_surjective K) hφ
      (K.ker_mkQ.le.trans N.2.1)).mp N.2.2⟩
  invFun N' := ⟨N'.1.comap K.mkQ, K.le_comap_mkQ N'.1,
    N'.2.comap (Submodule.mkQ_surjective K) hφ⟩
  left_inv N := Subtype.ext (by
    change (N.1.map K.mkQ).comap K.mkQ = N.1
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr N.2.1])
  right_inv N' := Subtype.ext (Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K) _)
  map_rel_iff' {N₁ N₂} := by
    change N₁.1.map K.mkQ ≤ N₂.1.map K.mkQ ↔ N₁.1 ≤ N₂.1
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.map_mono h⟩
    have hc := Submodule.comap_mono (f := K.mkQ) h
    rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
      sup_eq_right.mpr N₁.2.1, sup_eq_right.mpr N₂.2.1] at hc

@[simp]
theorem phiDeltaSPrimaryQuotientOrderIso_apply (K : Submodule R M)
    {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R (M ⧸ K)}
    (hφ : IsPhiHom φ φ' K.mkQ) (δ : IdealExpansion R) (S : Submonoid R) (s : S)
    (N : {N : Submodule R M // K ≤ N ∧ IsPhiDeltaSPrimary φ δ S N s}) :
    (phiDeltaSPrimaryQuotientOrderIso K hφ δ S s N).1 = N.1.map K.mkQ :=
  rfl

@[simp]
theorem phiDeltaSPrimaryQuotientOrderIso_symm_apply (K : Submodule R M)
    {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R (M ⧸ K)}
    (hφ : IsPhiHom φ φ' K.mkQ) (δ : IdealExpansion R) (S : Submonoid R) (s : S)
    (N' : {N' : Submodule R (M ⧸ K) // IsPhiDeltaSPrimary φ' δ S N' s}) :
    ((phiDeltaSPrimaryQuotientOrderIso K hφ δ S s).symm N').1 = N'.1.comap K.mkQ :=
  rfl

/-- Theorem 3.3 (, existential $\exists s \in S$): order isomorphism between
$\phi$-$\delta$-$S$-primary submodules of $M$ containing $K$ and $\phi'$-$\delta$-$S$-primary
submodules of $M / K$. -/
@[expose] def phiDeltaSPrimaryQuotientOrderIsoExists (K : Submodule R M)
    {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R (M ⧸ K)}
    (hφ : IsPhiHom φ φ' K.mkQ) (δ : IdealExpansion R) (S : Submonoid R) :
    {N : Submodule R M // K ≤ N ∧ ∃ s : S, IsPhiDeltaSPrimary φ δ S N s} ≃o
      {N' : Submodule R (M ⧸ K) // ∃ s : S, IsPhiDeltaSPrimary φ' δ S N' s} where
  toFun N := ⟨N.1.map K.mkQ, let ⟨s, hs⟩ := N.2.2; ⟨s,
    (isPhiDeltaSPrimary_map_iff (Submodule.mkQ_surjective K) hφ
      (K.ker_mkQ.le.trans N.2.1)).mp hs⟩⟩
  invFun N' := ⟨N'.1.comap K.mkQ, K.le_comap_mkQ N'.1, let ⟨s, hs⟩ := N'.2; ⟨s,
    hs.comap (Submodule.mkQ_surjective K) hφ⟩⟩
  left_inv N := Subtype.ext (by
    change (N.1.map K.mkQ).comap K.mkQ = N.1
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr N.2.1])
  right_inv N' := Subtype.ext (Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K) _)
  map_rel_iff' {N₁ N₂} := by
    change N₁.1.map K.mkQ ≤ N₂.1.map K.mkQ ↔ N₁.1 ≤ N₂.1
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.map_mono h⟩
    have hc := Submodule.comap_mono (f := K.mkQ) h
    rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
      sup_eq_right.mpr N₁.2.1, sup_eq_right.mpr N₂.2.1] at hc

@[simp]
theorem phiDeltaSPrimaryQuotientOrderIsoExists_apply (K : Submodule R M)
    {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R (M ⧸ K)}
    (hφ : IsPhiHom φ φ' K.mkQ) (δ : IdealExpansion R) (S : Submonoid R)
    (N : {N : Submodule R M // K ≤ N ∧ ∃ s : S, IsPhiDeltaSPrimary φ δ S N s}) :
    (phiDeltaSPrimaryQuotientOrderIsoExists K hφ δ S N).1 = N.1.map K.mkQ :=
  rfl

@[simp]
theorem phiDeltaSPrimaryQuotientOrderIsoExists_symm_apply (K : Submodule R M)
    {φ : SubmoduleReduction R M} {φ' : SubmoduleReduction R (M ⧸ K)}
    (hφ : IsPhiHom φ φ' K.mkQ) (δ : IdealExpansion R) (S : Submonoid R)
    (N' : {N' : Submodule R (M ⧸ K) // ∃ s : S, IsPhiDeltaSPrimary φ' δ S N' s}) :
    ((phiDeltaSPrimaryQuotientOrderIsoExists K hφ δ S).symm N').1 = N'.1.comap K.mkQ :=
  rfl

end QuotientCorrespondence

/-! ### Twin zeros and free twin zeros (Definitions 3.4--3.5 and Theorem 3.6) -/

section TwinZero

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Definition 3.4: a pair $(a, m) \in R \times M$ is a *$\phi$-$\delta$-$S$-twin zero* of $N$
associated to $s \in S$ if $a \cdot m \in \phi(N)$, $s \cdot m \notin N$, and
$s \cdot a \notin \delta(N :_R M)$. -/
def IsTwinZero (φ : SubmoduleReduction R M) (δ : IdealExpansion R) (S : Submonoid R)
    (N : Submodule R M) (s : S) (a : R) (m : M) : Prop :=
  a • m ∈ φ.evalSet N ∧ (s : R) • m ∉ N ∧ (s : R) * a ∉ δ (N.colon Set.univ)

/-- Definitional unfolding of `IsTwinZero`. -/
theorem isTwinZero_def (φ : SubmoduleReduction R M) (δ : IdealExpansion R) (S : Submonoid R)
    (N : Submodule R M) (s : S) (a : R) (m : M) :
    IsTwinZero φ δ S N s a m ↔
      a • m ∈ φ.evalSet N ∧ (s : R) • m ∉ N ∧ (s : R) * a ∉ δ (N.colon Set.univ) :=
  Iff.rfl

/-- Every $\phi$-$\delta$-$S$-twin zero $(a, m)$ of $N$ satisfies $a \cdot m \in N$. -/
theorem IsTwinZero.smul_mem {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} {N : Submodule R M} {s : S} {a : R} {m : M}
    (h : IsTwinZero φ δ S N s a m) :
    a • m ∈ N :=
  φ.evalSet_subset N h.1

/-- If $N$ is $\phi$-$\delta$-$S$-primary associated to $s$ but not $\delta$-$S$-primary
associated to $s$, then $N$ admits a $\phi$-$\delta$-$S$-twin zero $(a, m)$. -/
theorem exists_isTwinZero_of_isPhiDeltaSPrimary_of_not_isDeltaSPrimary
    {φ : SubmoduleReduction R M} {δ : IdealExpansion R} {S : Submonoid R}
    {N : Submodule R M} {s : S} (hphi : IsPhiDeltaSPrimary φ δ S N s)
    (hnot : ¬ IsDeltaSPrimary δ S N s) :
    ∃ a : R, ∃ m : M, IsTwinZero φ δ S N s a m := by
  rw [isDeltaSPrimary_def] at hnot
  push Not at hnot
  obtain ⟨a, m, ham, hna, hnm⟩ := hnot hphi.1 hphi.2.1
  have hamφ : a • m ∈ φ.evalSet N := by
    by_contra hnotφ
    rcases hphi.2.2 ham hnotφ with ha | hm
    · exact hna ha
    · exact hnm hm
  exact ⟨a, m, hamφ, hnm, hna⟩

/-- Definition 3.5 (relative): $N$ is *$\phi$-$\delta$-$S$-free twin zero* with respect to
$I \cdot K$ (for an ideal $I \le R$ and submodule $K \le M$) if $I \cdot K \le N$,
$I \cdot K \not\subseteq \phi(N)$, and no pair $(a, k) \in I \times K$ is a twin zero of $N$
associated to $s$. -/
def IsFreeTwinZeroWrt (φ : SubmoduleReduction R M) (δ : IdealExpansion R) (S : Submonoid R)
    (N : Submodule R M) (s : S) (I : Ideal R) (K : Submodule R M) : Prop :=
  I • K ≤ N ∧ ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N ∧
    ∀ a ∈ I, ∀ k ∈ K, ¬ IsTwinZero φ δ S N s a k

/-- Definitional unfolding of `IsFreeTwinZeroWrt`. -/
theorem isFreeTwinZeroWrt_def (φ : SubmoduleReduction R M) (δ : IdealExpansion R)
    (S : Submonoid R) (N : Submodule R M) (s : S) (I : Ideal R) (K : Submodule R M) :
    IsFreeTwinZeroWrt φ δ S N s I K ↔
      I • K ≤ N ∧ ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N ∧
        ∀ a ∈ I, ∀ k ∈ K, ¬ IsTwinZero φ δ S N s a k :=
  Iff.rfl

/-- Definition 3.5 (global): $N$ is *$\phi$-$\delta$-$S$-free twin zero* associated to $s \in S$
if whenever $I \cdot K \le N$ and $I \cdot K \not\subseteq \phi(N)$ for an ideal $I \le R$ and
submodule $K \le M$, $N$ is $\phi$-$\delta$-$S$-free twin zero with respect to $I \cdot K$. -/
def IsFreeTwinZero (φ : SubmoduleReduction R M) (δ : IdealExpansion R) (S : Submonoid R)
    (N : Submodule R M) (s : S) : Prop :=
  ∀ (I : Ideal R) (K : Submodule R M),
    I • K ≤ N → ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N →
      IsFreeTwinZeroWrt φ δ S N s I K

/-- Definitional unfolding of `IsFreeTwinZero`. -/
theorem isFreeTwinZero_def (φ : SubmoduleReduction R M) (δ : IdealExpansion R) (S : Submonoid R)
    (N : Submodule R M) (s : S) :
    IsFreeTwinZero φ δ S N s ↔
      ∀ (I : Ideal R) (K : Submodule R M),
        I • K ≤ N → ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N →
          IsFreeTwinZeroWrt φ δ S N s I K :=
  Iff.rfl

/-- Unconditional form of Theorem 3.6 (without restricting to proper $K$): a
$\phi$-$\delta$-$S$-primary submodule $N$ associated to $s \in S$ is free twin zero iff
$I \cdot K \le N$ and $I \cdot K \not\subseteq \phi(N)$ imply $s K \subseteq N$ or
$s I \subseteq \delta(N :_R M)$. -/
theorem isFreeTwinZero_iff_forall {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} {N : Submodule R M} {s : S} (hN : IsPhiDeltaSPrimary φ δ S N s) :
    IsFreeTwinZero φ δ S N s ↔
      ∀ (I : Ideal R) (K : Submodule R M),
        I • K ≤ N → ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N →
        (∀ k ∈ K, (s : R) • k ∈ N) ∨ (∀ a ∈ I, (s : R) * a ∈ δ (N.colon Set.univ)) := by
  constructor
  · intro hfree I K hIK hnotφ
    rw [or_iff_not_imp_right]
    intro hnotI
    push Not at hnotI
    obtain ⟨a, haI, hsa⟩ := hnotI
    have hnotz := (hfree I K hIK hnotφ).2.2
    intro k hkK
    have hakN : a • k ∈ N := hIK (Submodule.smul_mem_smul haI hkK)
    by_cases hakφ : a • k ∈ φ.evalSet N
    · by_contra hskN
      exact hnotz a haI k hkK ⟨hakφ, hskN, hsa⟩
    · exact (hN.2.2 hakN hakφ).resolve_left hsa
  · intro h I K hIK hnotφ
    refine ⟨hIK, hnotφ, fun a haI k hkK htz ↦ ?_⟩
    rcases h I K hIK hnotφ with hK | hI
    · exact htz.2.1 (hK k hkK)
    · exact htz.2.2 (hI a haI)

/-- Theorem 3.6: a $\phi$-$\delta$-$S$-primary submodule $N$ associated to $s \in S$ is free twin
zero if and only if for every ideal $I \le R$ and every proper submodule $K < \top$ of $M$ with
$I \cdot K \le N$ and $I \cdot K \not\subseteq \phi(N)$, either $s K \subseteq N$ or
$s I \subseteq \delta(N :_R M)$. -/
theorem isFreeTwinZero_iff {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} {N : Submodule R M} {s : S} (hN : IsPhiDeltaSPrimary φ δ S N s) :
    IsFreeTwinZero φ δ S N s ↔
      ∀ (I : Ideal R) (K : Submodule R M), K ≠ ⊤ →
        I • K ≤ N → ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N →
        (∀ k ∈ K, (s : R) • k ∈ N) ∨ (∀ a ∈ I, (s : R) * a ∈ δ (N.colon Set.univ)) := by
  refine ⟨fun hfree I K _ hIK hnotφ ↦ (isFreeTwinZero_iff_forall hN).mp hfree I K hIK hnotφ,
    fun h ↦ (isFreeTwinZero_iff_forall hN).mpr fun I K hIK hnotφ ↦ ?_⟩
  by_cases hK : K = ⊤
  · refine Or.inr fun a haI ↦ δ.le_apply _ ?_
    rw [Submodule.mem_colon_univ_iff]
    intro x
    have hxK : x ∈ K := hK ▸ Submodule.mem_top
    have hxN : a • x ∈ N := hIK (Submodule.smul_mem_smul haI hxK)
    rw [mul_smul]
    exact N.smul_mem (s : R) hxN
  · exact h I K hK hIK hnotφ

/-- Every $\delta$-$S$-primary submodule is $\phi$-$\delta$-$S$-free twin zero. -/
theorem IsDeltaSPrimary.isFreeTwinZero (φ : SubmoduleReduction R M) {δ : IdealExpansion R}
    {S : Submonoid R} {N : Submodule R M} {s : S} (hN : IsDeltaSPrimary δ S N s) :
    IsFreeTwinZero φ δ S N s := by
  intro I K hIK hnotφ
  refine ⟨hIK, hnotφ, fun a haI k hkK htz ↦ ?_⟩
  rcases hN.2.2 (hIK (Submodule.smul_mem_smul haI hkK)) with ha | hk
  · exact htz.2.2 ha
  · exact htz.2.1 hk

end TwinZero

end Papers.arxiv_2307_16175
