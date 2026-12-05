module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Bavula, "Classification of
   multiplication modules over multiplication rings with finitely many minimal primes",
   arXiv:2312.17170, https://arxiv.org/abs/2312.17170v1, DOI:
   https://doi.org/10.1017/S0017089524000247. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.MultiplicationModule.Barnard
public import Papers.arxiv_2312_17170.ModuleClassification

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Distributive Module Characterization of Multiplication Rings with Finitely Many Minimal Primes

This module formalizes the remaining definitions and results of Volodymyr Bavula,
*Classification of multiplication modules over multiplication rings with finitely many minimal
primes* (`arXiv:2312.17170`, Glasgow Math. J. 67 (2025), 67–71):

- Equivalent characterizations of distributive submodules and distributive modules (`main.tex`,
  Section 1);
- **Theorem `\label{RES-T}`**: Barnard's unique maximal-ideal product theorem (`\cite[Corollary,
  p.177]{Barnard-MM-1981}`), Barnard's local-global characterization of finitely generated
  multiplication modules (`\cite[Lemma 2.(ii)]{Barnard-MM-1981}`), and the El-Bast--Smith
  cancellation law (`\cite[Theorem 1.3.(ii)]{El-Bast-Smith-MM-1981}`);
- **Theorem `\label{9Dec18}`**: a commutative ring $R$ is a multiplication ring with finitely many
  minimal prime ideals if and only if there exists a faithful, Noetherian, distributive
  $R$-module, together with all seven intermediate proof steps (i)–(vii) in Section 2;
- **Theorem `\label{B9Dec18}`**: over a multiplication ring $R$ with finitely many minimal prime
  ideals, the faithful, Noetherian, distributive $R$-modules coincide with the faithful
  multiplication $R$-modules;
- Concrete non-vacuity and sharpness witnesses over the mixed multiplication ring
  $R = \mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.

## Main declarations

- `distributiveSubmodule_iff_sup_inf_eq`, `distributiveSubmodule_iff_inf_sup_eq`,
  `isDistributiveModule_iff_forall_isDistributive`:
  equivalent characterizations of distributive submodules and distributive modules.
- `theorem_RES_T_part1`, `theorem_RES_T_part2_maximal`, `theorem_RES_T_part2_prime`,
  `theorem_RES_T_part3_le`, `theorem_RES_T_part3_eq`:
  the three components of Theorem `\label{RES-T}`.
- `isDistributiveModule_self_of_isDedekindDomain`,
  `isDistributiveModule_self_of_isMultiplicationRing`,
  `faithfulSMul_and_isNoetherian_and_isDistributiveModule_self`:
  forward direction of Theorem `\label{9Dec18}` showing that $R$ itself is a faithful,
  Noetherian, distributive $R$-module when $R$ is a multiplication ring with finitely many
  minimal primes.
- `isNoetherianRing_of_faithfulSMul_of_isNoetherian`,
  `minimalPrimes_finite_of_faithfulSMul_of_isNoetherian`,
  `localizedModule_faithfulSMul_isNoetherian_isDistributive`,
  `localizedModule_isMultiplicationModule`,
  `isMultiplicationModule_of_isNoetherian_of_isDistributiveModule`,
  `idealOrderIsoSubmodule_of_faithfulSMul_of_isNoetherian_of_isDistributiveModule`,
  `isMultiplicationRing_of_faithfulSMul_of_isNoetherian_of_isDistributiveModule`:
  steps (i)–(vii) of Section 2 proving the reverse direction of Theorem `\label{9Dec18}`.
- `theorem_9Dec18`, `theorem_B9Dec18`:
  Theorems `\label{9Dec18}` and `\label{B9Dec18}`.
- `int_prod_zmod_four_faithful_distributive_multiplication_witness`,
  `int_prod_zmod_four_unfaithful_multiplication_separation`,
  `int_prod_zmod_four_non_distributive_separation`:
  concrete intended-domain non-vacuity and sharpness benchmarks on $R = \mathbb{Z} \times
  \mathbb{Z}/4\mathbb{Z}$.
-/

namespace Papers.arxiv_2312_17170

open PaperLib

universe u

public section

/-! ### Distributive submodules and distributive modules -/

section DistributiveDefinitions

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- First equivalent characterization of a distributive submodule `N` of `M`:
`(M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N)` for all submodules `M₁, M₂` of `M`. -/
theorem distributiveSubmodule_iff_sup_inf_eq (N : Submodule R M) :
    N.IsDistributive ↔ ∀ M₁ M₂ : Submodule R M, (M₁ ⊔ M₂) ⊓ N = (M₁ ⊓ N) ⊔ (M₂ ⊓ N) :=
  Submodule.isDistributive_iff

/-- Second equivalent characterization of a distributive submodule `N` of `M`:
`(M₁ ⊓ M₂) ⊔ N = (M₁ ⊔ N) ⊓ (M₂ ⊔ N)` for all submodules `M₁, M₂` of `M`. -/
theorem distributiveSubmodule_iff_inf_sup_eq (N : Submodule R M) :
    N.IsDistributive ↔ ∀ M₁ M₂ : Submodule R M, (M₁ ⊓ M₂) ⊔ N = (M₁ ⊔ N) ⊓ (M₂ ⊔ N) :=
  Submodule.isDistributive_iff_inf_sup_eq

/-- An `R`-module `M` is distributive if and only if every submodule of `M` is distributive. -/
theorem isDistributiveModule_iff_forall_isDistributive :
    IsDistributiveModule R M ↔ ∀ N : Submodule R M, N.IsDistributive :=
  isDistributiveModule_iff

end DistributiveDefinitions

/-! ### Theorem `\label{RES-T}` -/

section TheoremREST

/-- **Theorem `\label{RES-T}`(1)** (`\cite[Corollary, p.177]{Barnard-MM-1981}`): if $M$ is a
Noetherian distributive $R$-module and $N \le M$ is a submodule that is locally nonzero at every
maximal ideal of $R$, then $N = IM$ for a unique ideal $I$ expressible as a finite product of
maximal ideals of $R$. -/
theorem theorem_RES_T_part1 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsDistributiveModule R M] {N : Submodule R M}
    (hN : ∀ (m : Ideal R) [m.IsMaximal], N.localized m.primeCompl ≠ ⊥) :
    ∃! I : Ideal R, I.IsMaximalIdealProduct ∧ N = I • (⊤ : Submodule R M) :=
  IsDistributiveModule.existsUnique_isMaximalIdealProduct_smul_top_eq hN

/-- **Theorem `\label{RES-T}`(2) (maximal ideals)** (`\cite[Lemma 2.(ii)]{Barnard-MM-1981}`): a
finitely generated $R$-module $M$ is a multiplication module if and only if $M_{\mathfrak{m}}$ is a
multiplication $R_{\mathfrak{m}}$-module for every maximal ideal $\mathfrak{m}$ of $R$. -/
theorem theorem_RES_T_part2_maximal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    IsMultiplicationModule R M ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        IsMultiplicationModule (Localization.AtPrime m) (LocalizedModule m.primeCompl M) :=
  isMultiplicationModule_iff_forall_isMaximal_localizedModule

/-- **Theorem `\label{RES-T}`(2) (prime ideals)** (`\cite[Lemma 2.(ii)]{Barnard-MM-1981}`): a
finitely generated $R$-module $M$ is a multiplication module if and only if $M_{\mathfrak{p}}$ is a
multiplication $R_{\mathfrak{p}}$-module for every prime ideal $\mathfrak{p}$ of $R$. -/
theorem theorem_RES_T_part2_prime {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    IsMultiplicationModule R M ↔
      ∀ (p : Ideal R) [p.IsPrime],
        IsMultiplicationModule (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
  isMultiplicationModule_iff_forall_isPrime_localizedModule

/-- **Theorem `\label{RES-T}`(3) (Cancellation Law, inclusion)**
(`\cite[Theorem 1.3.(ii)]{El-Bast-Smith-MM-1981}`): if $M$ is a finitely generated, faithful
multiplication $R$-module and $A, B$ are ideals of $R$, then
$AM \subseteq BM \iff A \subseteq B$. -/
theorem theorem_RES_T_part3_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [FaithfulSMul R M] [IsMultiplicationModule R M] (A B : Ideal R) :
    A • (⊤ : Submodule R M) ≤ B • (⊤ : Submodule R M) ↔ A ≤ B :=
  IsMultiplicationModule.smul_top_le_smul_top_iff

/-- **Theorem `\label{RES-T}`(3) (Cancellation Law, equality)**
(`\cite[Theorem 1.3.(ii)]{El-Bast-Smith-MM-1981}`): if $M$ is a finitely generated, faithful
multiplication $R$-module and $A, B$ are ideals of $R$, then $AM = BM \iff A = B$. -/
theorem theorem_RES_T_part3_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [FaithfulSMul R M] [IsMultiplicationModule R M] (A B : Ideal R) :
    A • (⊤ : Submodule R M) = B • (⊤ : Submodule R M) ↔ A = B :=
  IsMultiplicationModule.smul_top_eq_smul_top_iff

end TheoremREST

/-! ### Forward direction of Theorem `\label{9Dec18}` -/

section ForwardDirection

/-- Every Dedekind domain `D` is a distributive module over itself. -/
theorem isDistributiveModule_self_of_isDedekindDomain {D : Type*} [CommRing D]
    [IsDedekindDomain D] : IsDistributiveModule D D := by
  by_cases hbot : (⊥ : Ideal D).IsMaximal
  · refine IsDistributiveModule.of_le_or_ge fun I J ↦ ?_
    by_cases hI : I = ⊤
    · exact Or.inr (hI ▸ le_top)
    · exact Or.inl ((hbot.eq_of_le (J := I) hI bot_le).ge.trans bot_le)
  · refine isDistributiveModule_iff.mpr fun K ↦ Submodule.isDistributive_iff.mpr fun I J ↦ ?_
    refine Submodule.eq_of_localization_maximal
      (fun m _ ↦ Localization.AtPrime m)
      (fun m _ ↦ Localization.AtPrime m)
      (fun m _ ↦ Algebra.linearMap D (Localization.AtPrime m))
      fun m hm ↦ ?_
    have hm_ne : m ≠ ⊥ := by
      rintro rfl
      exact hbot hm
    let Dₘ := Localization.AtPrime m
    let fₘ := Algebra.linearMap D Dₘ
    have hdvr : IsDiscreteValuationRing Dₘ :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain D hm_ne Dₘ
    have hdist_m : IsDistributiveModule Dₘ Dₘ :=
      IsDistributiveModule.of_le_or_ge IsPrincipalIdealRing.le_or_ge_of_isLocalRing
    rw [Submodule.localized'_inf, (Submodule.localized'gi Dₘ m.primeCompl fₘ).gc.l_sup,
      (Submodule.localized'gi Dₘ m.primeCompl fₘ).gc.l_sup,
      Submodule.localized'_inf, Submodule.localized'_inf]
    exact @IsDistributiveModule.sup_inf_right Dₘ Dₘ _ _ _ hdist_m
      (I.localized' Dₘ m.primeCompl fₘ) (J.localized' Dₘ m.primeCompl fₘ)
      (K.localized' Dₘ m.primeCompl fₘ)

/-- Every multiplication ring `R` with finitely many minimal prime ideals is a distributive
module over itself. -/
theorem isDistributiveModule_self_of_isMultiplicationRing {R : Type*} [CommRing R]
    [IsMultiplicationRing R] (hmin : (minimalPrimes R).Finite) :
    IsDistributiveModule R R := by
  obtain ⟨n, D, hcomm, hD, ⟨e⟩⟩ := (theorem_C4May18 hmin).mp ‹_›
  let _ : Module R (∀ i, D i) := Module.compHom (∀ i, D i) e.toRingHom
  have hdist_i : ∀ i : Fin n, IsDistributiveModule (D i) (D i) := by
    intro i
    rcases hD i with hded | ⟨_, hloc, hpir⟩
    · exact isDistributiveModule_self_of_isDedekindDomain
    · exact IsDistributiveModule.of_le_or_ge IsPrincipalIdealRing.le_or_ge_of_isLocalRing
  have hdist_pi : IsDistributiveModule (∀ i, D i) (∀ i, D i) :=
    isDistributiveModule_pi_iff.mpr hdist_i
  have _ : IsDistributiveModule R (∀ i, D i) :=
    (RingHom.isDistributiveModule_iff_of_surjective (f := e.toRingHom) e.surjective
      (fun _ _ ↦ rfl)).mpr hdist_pi
  let eR : R ≃ₗ[R] ∀ i, D i :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := map_add e
      map_smul' := fun r s ↦ map_mul e r s }
  exact eR.symm.isDistributiveModule

/-- Forward direction of Theorem `\label{9Dec18}`: if `R` is a multiplication ring with finitely
many minimal prime ideals, then `R` itself is a faithful, Noetherian, distributive `R`-module. -/
theorem faithfulSMul_and_isNoetherian_and_isDistributiveModule_self {R : Type*} [CommRing R]
    [IsMultiplicationRing R] (hmin : (minimalPrimes R).Finite) :
    FaithfulSMul R R ∧ IsNoetherian R R ∧ IsDistributiveModule R R := by
  have _ : IsNoetherianRing R :=
    IsMultiplicationRing.minimalPrimes_finite_iff_isNoetherianRing.mp hmin
  have _ : IsDistributiveModule R R := isDistributiveModule_self_of_isMultiplicationRing hmin
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end ForwardDirection

/-! ### Steps (i)–(vii) of Section 2 and Theorems `\label{9Dec18}` and `\label{B9Dec18}` -/

section ReverseDirectionAndMain

/-- **Step (i)** of the proof of Theorem `\label{9Dec18}`: if a commutative ring `R` admits a
faithful Noetherian module `M`, then `R` is a Noetherian ring (via the embedding
`r ↦ (r • m₁, …, r • mₙ)` into a finite direct sum of copies of `M`). -/
theorem isNoetherianRing_of_faithfulSMul_of_isNoetherian {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [FaithfulSMul R M] [IsNoetherian R M] :
    IsNoetherianRing R := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite R M)
  let φ : R →ₗ[R] (s → M) :=
    { toFun := fun r x ↦ r • x.1
      map_add' := fun r₁ r₂ ↦ funext fun x ↦ add_smul r₁ r₂ x.1
      map_smul' := fun c r ↦ funext fun x ↦ mul_smul c r x.1 }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro r hr
    rw [LinearMap.mem_ker] at hr
    rw [Submodule.mem_bot]
    refine eq_of_smul_eq_smul (α := M) fun m ↦ ?_
    rw [zero_smul]
    have hm_top : m ∈ (⊤ : Submodule R M) := Submodule.mem_top
    rw [← hs] at hm_top
    refine Submodule.span_induction (fun x hx ↦ congrFun hr ⟨x, hx⟩) (smul_zero r)
      (fun x y _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [smul_comm, hx, smul_zero]) hm_top
  have _ : IsNoetherian R (LinearMap.range φ) := inferInstance
  exact isNoetherian_of_linearEquiv (LinearEquiv.ofInjective φ hinj).symm

/-- **Step (ii)** of the proof of Theorem `\label{9Dec18}`: if a commutative ring `R` admits a
faithful Noetherian module `M`, then `R` has only finitely many minimal prime ideals. -/
theorem minimalPrimes_finite_of_faithfulSMul_of_isNoetherian {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [FaithfulSMul R M] [IsNoetherian R M] :
    (minimalPrimes R).Finite := by
  have _ : IsNoetherianRing R := isNoetherianRing_of_faithfulSMul_of_isNoetherian (R := R) (M := M)
  exact minimalPrimes.finite_of_isNoetherianRing R

private lemma localizedModule_finite_atPrime {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (m : Ideal R) [m.IsPrime] :
    Module.Finite (Localization.AtPrime m) (LocalizedModule m.primeCompl M) := by
  let fₘ := LocalizedModule.mkLinearMap m.primeCompl M
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite R M)
  classical
  refine ⟨⟨s.image fₘ, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
  obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective m.primeCompl fₘ z
  have hsmul_eq : IsLocalizedModule.mk' fₘ x u =
      IsLocalization.mk' (Localization.AtPrime m) (1 : R) u • fₘ x := by
    rw [← IsLocalizedModule.mk'_one m.primeCompl fₘ x,
      IsLocalizedModule.mk'_smul_mk' (Localization.AtPrime m) fₘ 1 x u 1, one_smul, mul_one]
  change IsLocalizedModule.mk' fₘ x u ∈ _
  rw [hsmul_eq]
  refine Submodule.smul_mem _ _ ?_
  have hx_span : x ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction
    (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem fₘ hy)))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r a _ ha ↦ by
      rw [fₘ.map_smul, ← algebraMap_smul (Localization.AtPrime m) r (fₘ a)]
      exact Submodule.smul_mem _ _ ha) hx_span

/-- **Step (iii)** of the proof of Theorem `\label{9Dec18}`: if `M` is a faithful, Noetherian,
distributive `R`-module, then for every maximal ideal `m` of `R`, the localized module
`LocalizedModule m.primeCompl M` is a faithful, Noetherian, distributive
`(Localization.AtPrime m)`-module. -/
theorem localizedModule_faithfulSMul_isNoetherian_isDistributive {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [FaithfulSMul R M] [IsNoetherian R M] [IsDistributiveModule R M]
    (m : Ideal R) [m.IsMaximal] :
    FaithfulSMul (Localization.AtPrime m) (LocalizedModule m.primeCompl M) ∧
      IsNoetherian (Localization.AtPrime m) (LocalizedModule m.primeCompl M) ∧
      IsDistributiveModule (Localization.AtPrime m) (LocalizedModule m.primeCompl M) := by
  have _ : IsNoetherianRing R := isNoetherianRing_of_faithfulSMul_of_isNoetherian (R := R) (M := M)
  have _ : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) ‹_›
  have _ : Module.Finite (Localization.AtPrime m) (LocalizedModule m.primeCompl M) :=
    localizedModule_finite_atPrime m
  have hnoeth_top : IsNoetherian (Localization.AtPrime m)
      (⊤ : Submodule (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) :=
    isNoetherian_of_fg_of_noetherian (⊤ : Submodule _ _) Module.Finite.fg_top
  refine ⟨?_, isNoetherian_of_linearEquiv (LinearEquiv.ofTop (⊤ : Submodule _ _) rfl),
    inferInstance⟩
  exact IsLocalizedModule.faithfulSMul_of_finite (Localization.AtPrime m) m.primeCompl
    (LocalizedModule.mkLinearMap m.primeCompl M)

/-- **Step (iv)** of the proof of Theorem `\label{9Dec18}`: if `M` is a Noetherian distributive
`R`-module, then for every maximal ideal `m` of `R`, `LocalizedModule m.primeCompl M` is a
multiplication `(Localization.AtPrime m)`-module. -/
theorem localizedModule_isMultiplicationModule {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsDistributiveModule R M]
    (m : Ideal R) [m.IsMaximal] :
    IsMultiplicationModule (Localization.AtPrime m) (LocalizedModule m.primeCompl M) := by
  have _ : Module.Finite (Localization.AtPrime m) (LocalizedModule m.primeCompl M) :=
    localizedModule_finite_atPrime m
  exact IsDistributiveModule.isMultiplicationModule_of_isLocalRing

/-- **Step (v)** of the proof of Theorem `\label{9Dec18}`: every Noetherian distributive
`R`-module `M` over a commutative ring `R` is a multiplication `R`-module. -/
theorem isMultiplicationModule_of_isNoetherian_of_isDistributiveModule {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsDistributiveModule R M] :
    IsMultiplicationModule R M :=
  theorem_RES_T_part2_maximal.mpr fun m _ ↦ localizedModule_isMultiplicationModule m

/-- **Step (vi)** of the proof of Theorem `\label{9Dec18}`: if `M` is a faithful, Noetherian,
distributive `R`-module, then `I ↦ I • ⊤` is an order isomorphism from the ideal lattice
`Ideal R` onto the submodule lattice `Submodule R M`. -/
noncomputable def idealOrderIsoSubmodule_of_faithfulSMul_of_isNoetherian_of_isDistributiveModule
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [FaithfulSMul R M]
    [IsNoetherian R M] [IsDistributiveModule R M] :
    Ideal R ≃o Submodule R M :=
  let _ : IsMultiplicationModule R M :=
    isMultiplicationModule_of_isNoetherian_of_isDistributiveModule
  IsMultiplicationModule.idealOrderIsoSubmodule R M

/-- **Step (vii)** of the proof of Theorem `\label{9Dec18}`: if a commutative ring `R` admits a
faithful, Noetherian, distributive module `M`, then `R` is a multiplication ring. -/
theorem isMultiplicationRing_of_faithfulSMul_of_isNoetherian_of_isDistributiveModule
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [FaithfulSMul R M]
    [IsNoetherian R M] [IsDistributiveModule R M] :
    IsMultiplicationRing R := by
  have _ : IsMultiplicationModule R M :=
    isMultiplicationModule_of_isNoetherian_of_isDistributiveModule
  refine ⟨fun I J hJI ↦ ?_⟩
  let N₀ : Submodule R M := I • (⊤ : Submodule R M)
  have _ : IsDistributiveModule R N₀ := inferInstance
  have _ : IsNoetherian R N₀ := inferInstance
  have _ : IsMultiplicationModule R N₀ :=
    isMultiplicationModule_of_isNoetherian_of_isDistributiveModule (R := R) (M := N₀)
  let L : Submodule R N₀ := (J • (⊤ : Submodule R M)).comap N₀.subtype
  have hL_map : L.map N₀.subtype = J • (⊤ : Submodule R M) :=
    Submodule.map_comap_eq_of_le (by
      rw [Submodule.range_subtype]
      exact Submodule.smul_mono_left hJI)
  obtain ⟨I', hI'⟩ := IsMultiplicationModule.exists_smul_top_eq L
  refine ⟨I', ?_⟩
  apply (theorem_RES_T_part3_eq (R := R) (M := M) J (I' * I)).mp
  calc
    J • (⊤ : Submodule R M) = L.map N₀.subtype := hL_map.symm
    _ = (I' • (⊤ : Submodule R N₀)).map N₀.subtype := by rw [hI']
    _ = I' • ((⊤ : Submodule R N₀).map N₀.subtype) := Submodule.map_smul'' _ _ _
    _ = I' • N₀ := by rw [Submodule.map_top, Submodule.range_subtype]
    _ = (I' * I) • (⊤ : Submodule R M) := (mul_smul I' I (⊤ : Submodule R M)).symm

/-- **Theorem `\label{9Dec18}`**: a commutative ring $R$ is a multiplication ring with finitely
many minimal prime ideals if and only if there exists a faithful, Noetherian, distributive
$R$-module $M$. -/
theorem theorem_9Dec18 (R : Type u) [CommRing R] :
    (IsMultiplicationRing R ∧ (minimalPrimes R).Finite) ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
        FaithfulSMul R M ∧ IsNoetherian R M ∧ IsDistributiveModule R M := by
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, ?_⟩
  · obtain ⟨hfaith, hnoeth, hdist⟩ :=
      faithfulSMul_and_isNoetherian_and_isDistributiveModule_self hmin
    exact ⟨R, inferInstance, inferInstance, hfaith, hnoeth, hdist⟩
  · rintro ⟨M, _, _, _, _, _⟩
    exact ⟨isMultiplicationRing_of_faithfulSMul_of_isNoetherian_of_isDistributiveModule
        (R := R) (M := M),
      minimalPrimes_finite_of_faithfulSMul_of_isNoetherian (R := R) (M := M)⟩

/-- **Theorem `\label{B9Dec18}`**: let $R$ be a multiplication ring with finitely many minimal
prime ideals. Then every faithful, Noetherian, distributive $R$-module is a faithful
multiplication $R$-module, and vice versa. -/
theorem theorem_B9Dec18 {R M : Type*} [CommRing R] [IsMultiplicationRing R]
    (hmin : (minimalPrimes R).Finite) [AddCommGroup M] [Module R M] :
    (FaithfulSMul R M ∧ IsNoetherian R M ∧ IsDistributiveModule R M) ↔
      (FaithfulSMul R M ∧ IsMultiplicationModule R M) := by
  refine ⟨fun ⟨hfaith, _, _⟩ ↦ ⟨hfaith,
      isMultiplicationModule_of_isNoetherian_of_isDistributiveModule⟩, fun ⟨hfaith, _⟩ ↦ ?_⟩
  have _ : IsNoetherianRing R :=
    IsMultiplicationRing.minimalPrimes_finite_iff_isNoetherianRing.mp hmin
  have _ : Module.Finite R M := IsMultiplicationModule.finite_of_isNoetherianRing
  have hnoeth_top : IsNoetherian R (⊤ : Submodule R M) :=
    isNoetherian_of_fg_of_noetherian (⊤ : Submodule R M) Module.Finite.fg_top
  refine ⟨hfaith, isNoetherian_of_linearEquiv (LinearEquiv.ofTop (⊤ : Submodule R M) rfl), ?_⟩
  obtain ⟨n, D, hcomm, hD, ⟨e⟩⟩ := (theorem_C4May18 hmin).mp ‹_›
  let _ : Module R (∀ i, idempotentSummand e M i) :=
    Module.compHom (∀ i, idempotentSummand e M i) e.toRingHom
  have hclass := (theorem_A9Dec18 e hD M).mp ⟨hfaith, ‹_›⟩
  have hdist_i : ∀ i : Fin n, IsDistributiveModule (D i) (idempotentSummand e M i) := by
    intro i
    rcases hclass i with ⟨⟨φ⟩⟩ | ⟨hded, I, _, ⟨φ⟩⟩
    · have hdist_D : IsDistributiveModule (D i) (D i) := by
        rcases hD i with hded' | ⟨_, hloc, hpir⟩
        · exact isDistributiveModule_self_of_isDedekindDomain
        · exact IsDistributiveModule.of_le_or_ge IsPrincipalIdealRing.le_or_ge_of_isLocalRing
      exact φ.symm.isDistributiveModule
    · have _ : IsDistributiveModule (D i) (D i) := isDistributiveModule_self_of_isDedekindDomain
      have _ : IsDistributiveModule (D i) I := inferInstance
      exact φ.symm.isDistributiveModule
  have hdist_pi : IsDistributiveModule (∀ i, D i) (∀ i, idempotentSummand e M i) :=
    isDistributiveModule_pi_iff.mpr hdist_i
  have hdist_R_pi : IsDistributiveModule R (∀ i, idempotentSummand e M i) :=
    (RingHom.isDistributiveModule_iff_of_surjective (f := e.toRingHom) e.surjective
      (fun _ _ ↦ rfl)).mpr hdist_pi
  exact (idempotentDecompositionLinearEquiv e M).symm.isDistributiveModule

end ReverseDirectionAndMain

/-! ### Non-vacuity and sharpness witnesses over `ℤ × ZMod 4` -/

section Benchmarks

private def intZModFourRingFamily : Fin 2 → Type :=
  Fin.cases ℤ (fun _ ↦ ZMod 4)

private instance instCommRingIntZModFourRingFamily :
    ∀ i : Fin 2, CommRing (intZModFourRingFamily i) :=
  Fin.cases (inferInstance : CommRing ℤ) (fun _ ↦ (inferInstance : CommRing (ZMod 4)))

private noncomputable def intZModFourEquivPi :
    (ℤ × ZMod 4) ≃+* ∀ i : Fin 2, intZModFourRingFamily i :=
  (RingEquiv.piFinTwo intZModFourRingFamily).symm

/-- Positive joint non-vacuity witness on the mixed multiplication ring `R = ℤ × ZMod 4`: the
module `M₁ = (2) × ZMod 4` (with componentwise `(r₁, r₂) • (m₁, m₂) = (r₁ • m₁, r₂ • m₂)`) is a
faithful, Noetherian, distributive multiplication `R`-module. -/
theorem int_prod_zmod_four_faithful_distributive_multiplication_witness :
    let _ : Module (ℤ × ZMod 4) (Ideal.span {(2 : ℤ)}) :=
      Module.compHom _ (RingHom.fst ℤ (ZMod 4))
    let _ : Module (ℤ × ZMod 4) (ZMod 4) :=
      Module.compHom _ (RingHom.snd ℤ (ZMod 4))
    IsMultiplicationRing (ℤ × ZMod 4) ∧
      (minimalPrimes (ℤ × ZMod 4)).Finite ∧
      FaithfulSMul (ℤ × ZMod 4) (Ideal.span {(2 : ℤ)} × ZMod 4) ∧
      IsNoetherian (ℤ × ZMod 4) (Ideal.span {(2 : ℤ)} × ZMod 4) ∧
      IsDistributiveModule (ℤ × ZMod 4) (Ideal.span {(2 : ℤ)} × ZMod 4) ∧
      IsMultiplicationModule (ℤ × ZMod 4) (Ideal.span {(2 : ℤ)} × ZMod 4) := by
  let _ : Module (ℤ × ZMod 4) (Ideal.span {(2 : ℤ)}) :=
    Module.compHom _ (RingHom.fst ℤ (ZMod 4))
  let _ : Module (ℤ × ZMod 4) (ZMod 4) :=
    Module.compHom _ (RingHom.snd ℤ (ZMod 4))
  obtain ⟨hmultR, _, hminR, _, _, _, _, _⟩ :=
    exists_pi_dedekind_and_artinian_local_pir_int_prod_zmod_four
  have hfaith_2 : FaithfulSMul ℤ (Ideal.span {(2 : ℤ)}) :=
    isMultiplicationModule_int_quotient_span_four_and_span_two.2.2.1
  let M_fam : Fin 2 → Type := Fin.cases (Ideal.span {(2 : ℤ)}) (fun _ ↦ ZMod 4)
  let _ : ∀ i : Fin 2, AddCommGroup (M_fam i) :=
    Fin.cases (inferInstance : AddCommGroup (Ideal.span {(2 : ℤ)}))
      (fun _ ↦ (inferInstance : AddCommGroup (ZMod 4)))
  let _ : ∀ i : Fin 2, Module (intZModFourRingFamily i) (M_fam i) :=
    Fin.cases (inferInstance : Module ℤ (Ideal.span {(2 : ℤ)}))
      (fun _ ↦ (inferInstance : Module (ZMod 4) (ZMod 4)))
  let _ : Module (ℤ × ZMod 4) (∀ i : Fin 2, M_fam i) :=
    Module.compHom (∀ i : Fin 2, M_fam i) intZModFourEquivPi.toRingHom
  let φ : (Ideal.span {(2 : ℤ)} × ZMod 4) ≃ₗ[ℤ × ZMod 4] ∀ i : Fin 2, M_fam i :=
    { toFun := fun p i ↦ Fin.cases p.1 (fun _ ↦ p.2) i
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by
        ext i
        fin_cases i <;> rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
        ext i
        fin_cases i <;> rfl }
  have hmult_i : ∀ i : Fin 2, IsMultiplicationModule (intZModFourRingFamily i) (M_fam i) :=
    Fin.cases (inferInstance : IsMultiplicationModule ℤ (Ideal.span {(2 : ℤ)}))
      (fun _ ↦ (inferInstance : IsMultiplicationModule (ZMod 4) (ZMod 4)))
  have hmult_pi : IsMultiplicationModule (∀ i : Fin 2, intZModFourRingFamily i)
      (∀ i : Fin 2, M_fam i) :=
    isMultiplicationModule_pi_iff.mpr hmult_i
  have _ : IsMultiplicationModule (ℤ × ZMod 4) (∀ i : Fin 2, M_fam i) :=
    (RingHom.isMultiplicationModule_iff_of_surjective (f := intZModFourEquivPi.toRingHom)
      intZModFourEquivPi.surjective (fun _ _ ↦ rfl)).mpr hmult_pi
  have hmult_M₁ : IsMultiplicationModule (ℤ × ZMod 4) (Ideal.span {(2 : ℤ)} × ZMod 4) :=
    φ.symm.isMultiplicationModule
  have hfaith_M₁ : FaithfulSMul (ℤ × ZMod 4) (Ideal.span {(2 : ℤ)} × ZMod 4) := by
    refine ⟨fun {r₁ r₂} hr ↦ Prod.ext ?_ ?_⟩
    · refine hfaith_2.eq_of_smul_eq_smul fun x ↦ ?_
      exact congrArg Prod.fst (hr (x, (0 : ZMod 4)))
    · have h2 : r₁.2 * (1 : ZMod 4) = r₂.2 * (1 : ZMod 4) :=
        congrArg Prod.snd (hr ((0 : Ideal.span {(2 : ℤ)}), (1 : ZMod 4)))
      simpa using h2
  obtain ⟨_, hnoeth_M₁, hdist_M₁⟩ :=
    (theorem_B9Dec18 hminR).mpr ⟨hfaith_M₁, hmult_M₁⟩
  exact ⟨hmultR, hminR, hfaith_M₁, hnoeth_M₁, hdist_M₁, hmult_M₁⟩

/-- Sharpness witness for faithfulness in Theorems `\label{A9Dec18}` and `\label{B9Dec18}`:
over `R = ℤ × ZMod 4`, the module `M₂ = ℤ × (ZMod 4 ⧸ (2))` is a multiplication `R`-module that
is not faithful (annihilated by `(0, 2) ≠ 0`). -/
theorem int_prod_zmod_four_unfaithful_multiplication_separation :
    let _ : Module (ℤ × ZMod 4) ℤ :=
      Module.compHom _ (RingHom.fst ℤ (ZMod 4))
    let _ : Module (ℤ × ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) :=
      Module.compHom _ (RingHom.snd ℤ (ZMod 4))
    IsMultiplicationModule (ℤ × ZMod 4) (ℤ × (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})) ∧
      ¬ FaithfulSMul (ℤ × ZMod 4) (ℤ × (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})) := by
  let _ : Module (ℤ × ZMod 4) ℤ :=
    Module.compHom _ (RingHom.fst ℤ (ZMod 4))
  let _ : Module (ℤ × ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) :=
    Module.compHom _ (RingHom.snd ℤ (ZMod 4))
  let M_fam : Fin 2 → Type := Fin.cases ℤ (fun _ ↦ ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})
  let _ : ∀ i : Fin 2, AddCommGroup (M_fam i) :=
    Fin.cases (inferInstance : AddCommGroup ℤ)
      (fun _ ↦ (inferInstance : AddCommGroup (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})))
  let _ : ∀ i : Fin 2, Module (intZModFourRingFamily i) (M_fam i) :=
    Fin.cases (inferInstance : Module ℤ ℤ)
      (fun _ ↦ (inferInstance : Module (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})))
  let _ : Module (ℤ × ZMod 4) (∀ i : Fin 2, M_fam i) :=
    Module.compHom (∀ i : Fin 2, M_fam i) intZModFourEquivPi.toRingHom
  let φ : (ℤ × (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})) ≃ₗ[ℤ × ZMod 4] ∀ i : Fin 2, M_fam i :=
    { toFun := fun p i ↦ Fin.cases p.1 (fun _ ↦ p.2) i
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by
        ext i
        fin_cases i <;> rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
        ext i
        fin_cases i <;> rfl }
  have hmult_i : ∀ i : Fin 2, IsMultiplicationModule (intZModFourRingFamily i) (M_fam i) :=
    Fin.cases (inferInstance : IsMultiplicationModule ℤ ℤ)
      (fun _ ↦ (inferInstance : IsMultiplicationModule (ZMod 4)
        (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})))
  have _ : IsMultiplicationModule (ℤ × ZMod 4) (∀ i : Fin 2, M_fam i) :=
    (RingHom.isMultiplicationModule_iff_of_surjective (f := intZModFourEquivPi.toRingHom)
      intZModFourEquivPi.surjective (fun _ _ ↦ rfl)).mpr
      (isMultiplicationModule_pi_iff.mpr hmult_i)
  have hmult_M₂ : IsMultiplicationModule (ℤ × ZMod 4)
      (ℤ × (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})) :=
    φ.symm.isMultiplicationModule
  refine ⟨hmult_M₂, fun hfaith ↦ ?_⟩
  have h02 : ((0 : ℤ), (2 : ZMod 4)) = 0 :=
    eq_of_smul_eq_smul (α := ℤ × (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})) fun ⟨z, q⟩ ↦ by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine Prod.ext rfl ?_
      change Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)}) (2 * c) =
        Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)}) (0 * c)
      rw [zero_mul]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩)
  have h2_eq : (2 : ZMod 4) = 0 := congrArg Prod.snd h02
  revert h2_eq
  decide

/-- Sharpness witness for distributivity in Theorems `\label{9Dec18}` and `\label{B9Dec18}`:
over `R = ℤ × ZMod 4`, the module `M₃ = (ℤ × ℤ) × ZMod 4` is faithful and Noetherian, yet neither
distributive nor a multiplication `R`-module. -/
theorem int_prod_zmod_four_non_distributive_separation :
    let _ : Module (ℤ × ZMod 4) (ℤ × ℤ) :=
      Module.compHom _ (RingHom.fst ℤ (ZMod 4))
    let _ : Module (ℤ × ZMod 4) (ZMod 4) :=
      Module.compHom _ (RingHom.snd ℤ (ZMod 4))
    FaithfulSMul (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) ∧
      IsNoetherian (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) ∧
      ¬ IsDistributiveModule (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) ∧
      ¬ IsMultiplicationModule (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) := by
  let _ : Module (ℤ × ZMod 4) (ℤ × ℤ) :=
    Module.compHom _ (RingHom.fst ℤ (ZMod 4))
  let _ : Module (ℤ × ZMod 4) (ZMod 4) :=
    Module.compHom _ (RingHom.snd ℤ (ZMod 4))
  have hfaith_M₃ : FaithfulSMul (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) := by
    refine ⟨fun {r₁ r₂} hr ↦ Prod.ext ?_ ?_⟩
    · have h1 : r₁.1 * (1 : ℤ) = r₂.1 * (1 : ℤ) :=
        congrArg (fun x : (ℤ × ℤ) × ZMod 4 ↦ x.1.1) (hr (((1, 0), 0)))
      simpa using h1
    · have h2 : r₁.2 * (1 : ZMod 4) = r₂.2 * (1 : ZMod 4) :=
        congrArg Prod.snd (hr (((0, 0), 1)))
      simpa using h2
  have hnoeth_M₃ : IsNoetherian (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) := by
    obtain ⟨_, hnoethR, _, _, _, _, _, _⟩ :=
      exists_pi_dedekind_and_artinian_local_pir_int_prod_zmod_four
    let s : Finset ((ℤ × ℤ) × ZMod 4) := {((1, 0), 0), ((0, 1), 0), ((0, 0), 1)}
    have hfg : Module.Finite (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) := by
      refine ⟨⟨s, eq_top_iff.mpr fun ⟨⟨a, b⟩, c⟩ _ ↦ ?_⟩⟩
      have hdecomp : ((a, b), c) =
          (a, (0 : ZMod 4)) • ((1, 0), (0 : ZMod 4)) +
            ((b, (0 : ZMod 4)) • ((0, 1), (0 : ZMod 4)) +
              ((0 : ℤ), c) • ((0, 0), (1 : ZMod 4))) := by
        ext
        · change a = a * 1 + (b * 0 + 0 * 0)
          ring
        · change b = a * 0 + (b * 1 + 0 * 0)
          ring
        · change c = 0 * 0 + (0 * 0 + c * 1)
          ring
      rw [hdecomp]
      refine Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s])))
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s])))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s]))))
    have hnoeth_top : IsNoetherian (ℤ × ZMod 4)
        (⊤ : Submodule (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4)) :=
      isNoetherian_of_fg_of_noetherian (⊤ : Submodule _ _) Module.Finite.fg_top
    exact isNoetherian_of_linearEquiv (LinearEquiv.ofTop (⊤ : Submodule _ _) rfl)
  have hnot_dist : ¬ IsDistributiveModule (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) := by
    intro hdist
    apply not_isDistributiveModule_int_prod_int
    refine isDistributiveModule_iff.mpr fun N ↦ Submodule.isDistributive_iff.mpr fun M₁ M₂ ↦ ?_
    let lift : Submodule ℤ (ℤ × ℤ) → Submodule (ℤ × ZMod 4) ((ℤ × ℤ) × ZMod 4) := fun P ↦
      { carrier := { x | x.1 ∈ P ∧ x.2 = 0 }
        zero_mem' := ⟨P.zero_mem, rfl⟩
        add_mem' := fun hx hy ↦ ⟨P.add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
        smul_mem' := fun r {x} hx ↦ ⟨P.smul_mem r.1 hx.1, by
          change r.2 • x.2 = 0
          simp [hx.2]⟩ }
    have hinf_sup := @IsDistributiveModule.sup_inf_right _ _ _ _ _ hdist
      (lift M₁) (lift M₂) (lift N)
    ext p
    have hp := SetLike.ext_iff.mp hinf_sup (p, 0)
    simpa [lift, Submodule.mem_sup, Submodule.mem_inf] using hp
  refine ⟨hfaith_M₃, hnoeth_M₃, hnot_dist, fun hmult ↦ hnot_dist ?_⟩
  obtain ⟨_, _, hminR, _, _, _, _, _⟩ :=
    exists_pi_dedekind_and_artinian_local_pir_int_prod_zmod_four
  exact ((theorem_B9Dec18 hminR).mpr ⟨hfaith_M₃, hmult⟩).2.2

end Benchmarks

end

end Papers.arxiv_2312_17170
