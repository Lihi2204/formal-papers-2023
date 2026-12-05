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

public import PaperLib.RingTheory.Ideal.MultiplicationModule.Basic
public import Mathlib.Algebra.DirectSum.Module

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Direct-Sum Criteria for Multiplication Modules

This module formalizes Section 2 (`\label{PRFS}`, Definitions `\label{a1.20}`, and Theorem
`\label{1.20}`) of Volodymyr Bavula, *Classification of
multiplication modules over multiplication rings with finitely many minimal primes*
(`arXiv:2312.17170`, Glasgow Math. J. 67 (2025), 67–71).

## Main declarations

- `IntersectionCondition`, `intersectionCondition_def`:
  the intersection condition for a direct sum $M = \bigoplus_{\lambda \in \Lambda}
  M_\lambda$.
- `OrthogonalityCondition`, `orthogonalityCondition_def`,
  `OrthogonalityCondition.inf_annihilator_ne_bot`,
  `OrthogonalityCondition.annihilator_ne_bot`:
  the orthogonality condition and non-vanishing of the co-annihilators
  $\mathfrak{a}'_\lambda$ and annihilators $\mathfrak{a}_\lambda$.
- `IsOrthogonalizer`, `StrongOrthogonalityCondition`, `strongOrthogonalityCondition_def`:
  orthogonalizers and the strong orthogonality condition.
- `isMultiplicationModule_iff_intersection_and_strongOrthogonality`:
  the Alsuraiheed--Bavula direct-sum criterion, characterizing when
  $\bigoplus_{\lambda \in \Lambda} M_\lambda$ is a multiplication module in terms of the
  intersection and strong orthogonality conditions, together with internal direct-sum bridges
  (`InternalIntersectionCondition`, `InternalStrongOrthogonalityCondition`,
  `DirectSum.IsInternal.isMultiplicationModule_iff`).
- `not_strongOrthogonalityCondition_self_prod_self`,
  `not_isMultiplicationModule_quotient_pow_prod`:
  obstructions for repeated summands and non-coprime prime-power cyclic summands over a Dedekind
  domain, used in the classification over Dedekind domains.

## Source correspondence

- `main.tex`:
  - Definition `\label{a1.20}` (lines 1081–1083): `IntersectionCondition`,
    `intersectionCondition_def`, `InternalIntersectionCondition`.
  - Definition `\label{a1.28}` (lines 1085–1087): `OrthogonalityCondition`,
    `orthogonalityCondition_def`, `OrthogonalityCondition.inf_annihilator_ne_bot`,
    `OrthogonalityCondition.annihilator_ne_bot`.
  - Definition `\label{C1.20}` (lines 1089–1091): `IsOrthogonalizer`,
    `StrongOrthogonalityCondition`, `strongOrthogonalityCondition_def`,
    `InternalStrongOrthogonalityCondition`.
  - Theorem `\label{1.20}` (lines 1098–1106):
    `isMultiplicationModule_iff_intersection_and_strongOrthogonality`,
    `DirectSum.IsInternal.isMultiplicationModule_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2312_17170

open PaperLib
open scoped DirectSum

public section

/-! ### External direct-sum conditions -/

section ExternalDefinitions

variable (R : Type*) {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- **Intersection condition**: for a direct sum $M = \bigoplus_{\lambda \in
\Lambda} M_\lambda$ of nonzero $R$-modules, every submodule $N \le M$ decomposes as
$N = \bigoplus_{\lambda \in \Lambda} (N \cap M_\lambda)$, where $M_\lambda$ is identified with the
range of the canonical inclusion `DirectSum.lof R ι M i`. -/
def IntersectionCondition : Prop :=
  ∀ N : Submodule R (⨁ i, M i),
    N = ⨆ i : ι, N ⊓ LinearMap.range (DirectSum.lof R ι M i)

/-- Definitional expansion of `IntersectionCondition`. -/
theorem intersectionCondition_def :
    IntersectionCondition R M ↔
      ∀ N : Submodule R (⨁ i, M i),
        N = ⨆ i : ι, N ⊓ LinearMap.range (DirectSum.lof R ι M i) :=
  Iff.rfl

/-- **Orthogonality condition**: for a direct sum $M = \bigoplus_{\lambda \in
\Lambda} M_\lambda$ of nonzero $R$-modules with $\mathrm{card}(\Lambda) \ge 2$ (`Nontrivial ι`),
setting $\mathfrak{a}_\lambda = \mathrm{ann}_R(M_\lambda)$ and
$\mathfrak{a}'_\lambda = \bigcap_{\mu \ne \lambda} \mathfrak{a}_\mu$, one has
$\mathfrak{a}'_\lambda M_\mu = \delta_{\lambda\mu} M_\mu$ for all $\lambda, \mu \in \Lambda$. -/
def OrthogonalityCondition : Prop :=
  ∀ i j : ι,
    (⨅ (k : ι) (_ : k ≠ i), Module.annihilator R (M k)) •
        LinearMap.range (DirectSum.lof R ι M j) =
      if i = j then LinearMap.range (DirectSum.lof R ι M j) else ⊥

/-- Definitional expansion of `OrthogonalityCondition`. -/
theorem orthogonalityCondition_def :
    OrthogonalityCondition R M ↔
      ∀ i j : ι,
        (⨅ (k : ι) (_ : k ≠ i), Module.annihilator R (M k)) •
            LinearMap.range (DirectSum.lof R ι M j) =
          if i = j then LinearMap.range (DirectSum.lof R ι M j) else ⊥ :=
  Iff.rfl

/-- A family of ideals `{I_λ}_{λ ∈ Λ}` of `R` is an **orthogonalizer** of a family
of submodules `{N_λ}_{λ ∈ Λ}` (`N_λ ≤ M_λ`) if $I_\lambda M_\mu = \delta_{\lambda\mu} N_\lambda$
for all $\lambda, \mu \in \Lambda$. -/
def IsOrthogonalizer (N : ∀ i : ι, Submodule R (M i)) (I : ι → Ideal R) : Prop :=
  ∀ i j : ι,
    I i • LinearMap.range (DirectSum.lof R ι M j) =
      if i = j then (N i).map (DirectSum.lof R ι M i) else ⊥

/-- **Strong orthogonality condition**: for a direct sum $M = \bigoplus_{\lambda
\in \Lambda} M_\lambda$ of nonzero $R$-modules with $\mathrm{card}(\Lambda) \ge 2$
(`Nontrivial ι`), every family of submodules $\{N_\lambda\}_{\lambda \in \Lambda}$ admits an
orthogonalizer $\{I_\lambda\}_{\lambda \in \Lambda}$. -/
def StrongOrthogonalityCondition : Prop :=
  ∀ N : ∀ i : ι, Submodule R (M i), ∃ I : ι → Ideal R, IsOrthogonalizer R M N I

/-- Definitional expansion of `StrongOrthogonalityCondition`. -/
theorem strongOrthogonalityCondition_def :
    StrongOrthogonalityCondition R M ↔
      ∀ N : ∀ i : ι, Submodule R (M i), ∃ I : ι → Ideal R, IsOrthogonalizer R M N I :=
  Iff.rfl

end ExternalDefinitions

/-! ### Helper lemmas for coordinate projections in direct sums -/

section DirectSumHelpers

variable {R : Type*} {ι : Type*} [DecidableEq ι] {M : ι → Type*}
  [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

private lemma lof_injective (i : ι) : Function.Injective (DirectSum.lof R ι M i) := by
  intro x y hxy
  have h := congrArg (fun z : ⨁ k, M k ↦ z i) hxy
  simpa only [DirectSum.lof_apply] using h

private lemma lof_apply_mem_smul_top_of_mem_smul_top {I : Ideal R}
    {x : ⨁ i, M i} (hx : x ∈ I • (⊤ : Submodule R (⨁ i, M i))) (i : ι) :
    DirectSum.lof R ι M i (x i) ∈ I • (⊤ : Submodule R (⨁ k, M k)) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) fun u v hu hv ↦ ?_
  · have hcoord : (r • y) i = r • y i := DFinsupp.smul_apply r y i
    rw [hcoord, map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · have hcoord : (u + v) i = u i + v i := DFinsupp.add_apply u v i
    rw [hcoord, map_add]
    exact add_mem hu hv

private lemma inf_range_lof_eq_map_comap (N : Submodule R (⨁ i, M i)) (i : ι) :
    N ⊓ LinearMap.range (DirectSum.lof R ι M i) =
      (N.comap (DirectSum.lof R ι M i)).map (DirectSum.lof R ι M i) := by
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map, Submodule.mem_comap]
  refine ⟨fun ⟨hxN, m, hm⟩ ↦ ⟨m, hm ▸ hxN, hm⟩, fun ⟨m, hmN, hm⟩ ↦ ⟨hm ▸ hmN, m, hm⟩⟩

private lemma iSup_range_lof_eq_top :
    (⨆ i : ι, LinearMap.range (DirectSum.lof R ι M i)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine DirectSum.induction_on x (Submodule.zero_mem _) (fun i m ↦ ?_) fun _ _ hx hy ↦
    Submodule.add_mem _ hx hy
  rw [← DirectSum.lof_eq_of R]
  exact Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ m)

private lemma smul_range_lof_eq_map_smul_top (I : Ideal R) (j : ι) :
    I • LinearMap.range (DirectSum.lof R ι M j) =
      (I • (⊤ : Submodule R (M j))).map (DirectSum.lof R ι M j) := by
  rw [← Submodule.map_top, ← Submodule.map_smul'']

private lemma map_lof_eq_bot_iff {j : ι} (Q : Submodule R (M j)) :
    Q.map (DirectSum.lof R ι M j) = ⊥ ↔ Q = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun m hm ↦ ?_, fun h ↦ by rw [h, Submodule.map_bot]⟩
  have hmem : DirectSum.lof R ι M j m ∈ Q.map (DirectSum.lof R ι M j) :=
    Submodule.mem_map_of_mem hm
  rw [h, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot R).mpr (lof_injective j (hmem.trans (map_zero _).symm))

private lemma map_lof_injective {j : ι} {Q₁ Q₂ : Submodule R (M j)}
    (h : Q₁.map (DirectSum.lof R ι M j) = Q₂.map (DirectSum.lof R ι M j)) :
    Q₁ = Q₂ :=
  Submodule.map_injective_of_injective (lof_injective j) h

end DirectSumHelpers

/-! ### Non-vanishing of co-annihilators under orthogonality -/

section OrthogonalityConsequences

variable {R : Type*} {ι : Type*} [DecidableEq ι] {M : ι → Type*}
  [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, Nontrivial (M i)]

/-- Under the orthogonality condition, each co-annihilator
$\mathfrak{a}'_\lambda = \bigcap_{\nu \ne \lambda} \mathrm{ann}_R(M_\nu)$ is nonzero. -/
theorem OrthogonalityCondition.inf_annihilator_ne_bot
    (horth : OrthogonalityCondition R M) (i : ι) :
    (⨅ (k : ι) (_ : k ≠ i), Module.annihilator R (M k)) ≠ ⊥ := by
  intro hbot
  have hdiag := horth i i
  simp only [↓reduceIte] at hdiag
  rw [hbot] at hdiag
  have hbot_smul : (⊥ : Ideal R) • LinearMap.range (DirectSum.lof R ι M i) = ⊥ :=
    Submodule.bot_smul _
  rw [hbot_smul] at hdiag
  obtain ⟨m, hm0⟩ := exists_ne (0 : M i)
  have hmem : DirectSum.lof R ι M i m ∈ LinearMap.range (DirectSum.lof R ι M i) :=
    LinearMap.mem_range_self _ m
  rw [← hdiag, Submodule.mem_bot] at hmem
  exact hm0 (lof_injective i (hmem.trans (map_zero _).symm))

/-- Under the orthogonality condition, each annihilator
$\mathfrak{a}_\lambda = \mathrm{ann}_R(M_\lambda)$ is nonzero. -/
theorem OrthogonalityCondition.annihilator_ne_bot [Nontrivial ι]
    (horth : OrthogonalityCondition R M) (i : ι) :
    Module.annihilator R (M i) ≠ ⊥ := by
  obtain ⟨j, hji⟩ := exists_ne i
  intro hbot
  apply OrthogonalityCondition.inf_annihilator_ne_bot horth j
  rw [eq_bot_iff]
  intro r hr
  have hr_i : r ∈ Module.annihilator R (M i) :=
    (Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp hr) i)) hji.symm
  rwa [hbot] at hr_i

end OrthogonalityConsequences

/-! ### Alsuraiheed--Bavula direct-sum criterion -/

section DirectSumCriterion

variable {R : Type*} {ι : Type*} [DecidableEq ι] {M : ι → Type*}
  [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- **Theorem `\label{1.20}` (`\cite{Als-Bav-N2}`)**: let $M = \bigoplus_{\lambda \in \Lambda}
M_\lambda$ be a direct sum of $R$-modules (in particular of nonzero modules with
$\mathrm{card}(\Lambda) \ge 2$). Then $M$ is a multiplication $R$-module if and only if both the
intersection condition and the strong orthogonality condition
hold for $M = \bigoplus_{\lambda \in \Lambda} M_\lambda$. -/
theorem isMultiplicationModule_iff_intersection_and_strongOrthogonality :
    IsMultiplicationModule R (⨁ i, M i) ↔
      IntersectionCondition R M ∧ StrongOrthogonalityCondition R M := by
  refine ⟨fun hmult ↦ ⟨fun N ↦ ?_, fun N ↦ ?_⟩, fun ⟨hinter, hstrong⟩ ↦ ⟨fun N ↦ ?_⟩⟩
  · -- Necessity of the intersection condition
    obtain ⟨I, rfl⟩ := IsMultiplicationModule.exists_smul_top_eq N
    refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
    refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) fun _ _ hu hv ↦
      Submodule.add_mem _ hu hv
    refine DirectSum.induction_on y (by rw [smul_zero]; exact Submodule.zero_mem _)
      (fun i m ↦ ?_) fun _ _ hy₁ hy₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ hy₁ hy₂
    rw [← DirectSum.lof_eq_of R]
    exact Submodule.mem_iSup_of_mem i
      ⟨Submodule.smul_mem_smul hr Submodule.mem_top,
        Submodule.smul_mem _ r (LinearMap.mem_range_self _ m)⟩
  · -- Necessity of the strong orthogonality condition
    choose I hI using fun i : ι ↦
      IsMultiplicationModule.exists_smul_top_eq ((N i).map (DirectSum.lof R ι M i))
    refine ⟨I, fun i j ↦ ?_⟩
    rw [smul_range_lof_eq_map_smul_top]
    have hproj :
        ((I i • (⊤ : Submodule R (⨁ k, M k))).comap (DirectSum.lof R ι M j)).map
            (DirectSum.lof R ι M j) =
          (((N i).map (DirectSum.lof R ι M i)).comap (DirectSum.lof R ι M j)).map
            (DirectSum.lof R ι M j) := by
      rw [← hI i]
    have hlin_eq :
        ((I i • (⊤ : Submodule R (⨁ k, M k))).comap (DirectSum.lof R ι M j)).map
            (DirectSum.lof R ι M j) =
          (I i • (⊤ : Submodule R (M j))).map (DirectSum.lof R ι M j) := by
      rw [← inf_range_lof_eq_map_comap, ← smul_range_lof_eq_map_smul_top]
      refine le_antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_)
        (le_inf (Submodule.smul_mono le_rfl le_top)
          (Submodule.smul_le.mpr fun r _ y hy ↦ Submodule.smul_mem _ r hy))
      rcases hx2 with ⟨m, rfl⟩
      have hcoord : (DirectSum.lof R ι M j m) j = m := DirectSum.lof_apply R j m
      have hmem := lof_apply_mem_smul_top_of_mem_smul_top hx1 j
      rw [hcoord] at hmem
      have hind : ∀ z : ⨁ k, M k, z ∈ I i • (⊤ : Submodule R (⨁ k, M k)) →
          DirectSum.lof R ι M j (z j) ∈ I i • LinearMap.range (DirectSum.lof R ι M j) := by
        intro z hz
        refine Submodule.smul_induction_on hz (fun r hr y _ ↦ ?_) fun u v hu hv ↦ ?_
        · have hproj_y : (r • y) j = r • y j := DFinsupp.smul_apply r y j
          rw [hproj_y, map_smul]
          exact Submodule.smul_mem_smul hr (LinearMap.mem_range_self _ (y j))
        · have hproj_uv : (u + v) j = u j + v j := DFinsupp.add_apply u v j
          rw [hproj_uv, map_add]
          exact add_mem hu hv
      have hres := hind (DirectSum.lof R ι M j m) hmem
      rwa [hcoord] at hres
    rw [← hlin_eq, hproj]
    rcases eq_or_ne i j with rfl | hne
    · simp only [↓reduceIte]
      congr 1
      ext m
      simp only [Submodule.mem_comap, Submodule.mem_map]
      exact ⟨fun ⟨m', hm', heq⟩ ↦ lof_injective i heq ▸ hm', fun hm ↦ ⟨m, hm, rfl⟩⟩
    · simp only [hne, ↓reduceIte]
      rw [map_lof_eq_bot_iff, eq_bot_iff]
      intro m hm
      rw [Submodule.mem_comap, Submodule.mem_map] at hm
      obtain ⟨m', _, heq⟩ := hm
      have h0 := congrArg (fun z : ⨁ k, M k ↦ z j) heq
      rw [DirectSum.lof_apply, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne (β := M) i j m' hne.symm] at h0
      exact (Submodule.mem_bot R).mpr h0.symm
  · -- Sufficiency of the intersection and strong orthogonality conditions
    obtain ⟨I, hI⟩ := hstrong fun i ↦ N.comap (DirectSum.lof R ι M i)
    refine ⟨⨆ i : ι, I i, ?_⟩
    calc
      N = ⨆ j : ι, N ⊓ LinearMap.range (DirectSum.lof R ι M j) := hinter N
      _ = ⨆ j : ι, (N.comap (DirectSum.lof R ι M j)).map (DirectSum.lof R ι M j) := by
          simp_rw [inf_range_lof_eq_map_comap]
      _ = ⨆ j : ι, ⨆ i : ι, I i • LinearMap.range (DirectSum.lof R ι M j) := by
          refine iSup_congr fun j ↦ le_antisymm ?_ (iSup_le fun i ↦ ?_)
          · refine le_iSup_of_le j ?_
            have hjj := hI j j
            simp only [↓reduceIte] at hjj
            exact hjj.ge
          · rw [hI i j]
            split_ifs with h
            · subst h
              exact le_rfl
            · exact bot_le
      _ = ⨆ j : ι, (⨆ i : ι, I i) • LinearMap.range (DirectSum.lof R ι M j) := by
          simp_rw [Submodule.iSup_smul]
      _ = (⨆ i : ι, I i) • ⨆ j : ι, LinearMap.range (DirectSum.lof R ι M j) := by
          rw [← Submodule.smul_iSup]
      _ = (⨆ i : ι, I i) • (⊤ : Submodule R (⨁ j, M j)) := by
          rw [iSup_range_lof_eq_top]

end DirectSumCriterion

section DirectSumSummand

variable {R : Type*} {ι : Type*} {M : ι → Type*}
  [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Every summand `M i` of a direct-sum multiplication module `⨁ k, M k` is a multiplication
`R`-module. -/
theorem IsMultiplicationModule.summand_of_directSum
    [IsMultiplicationModule R (⨁ k, M k)] (i : ι) :
    IsMultiplicationModule R (M i) := by
  classical
  let proj : (⨁ k, M k) →ₗ[R] M i := DirectSum.component R ι M i
  have hsurj : Function.Surjective proj := fun m ↦ ⟨DirectSum.lof R ι M i m, by simp [proj]⟩
  exact proj.isMultiplicationModule_of_surjective hsurj

end DirectSumSummand

/-! ### Internal direct-sum formulation -/

section InternalDirectSum

variable {R E : Type*} {ι : Type*} [DecidableEq ι] [CommRing R] [AddCommGroup E] [Module R E]

/-- Internal **intersection condition** for an internal direct sum
$E = \bigoplus_{\lambda \in \Lambda} A_\lambda$ of submodules `A : ι → Submodule R E`. -/
def InternalIntersectionCondition (A : ι → Submodule R E) : Prop :=
  ∀ N : Submodule R E, N = ⨆ i : ι, N ⊓ A i

/-- Internal **strong orthogonality condition** for an internal direct sum
$E = \bigoplus_{\lambda \in \Lambda} A_\lambda$ of submodules `A : ι → Submodule R E`. -/
def InternalStrongOrthogonalityCondition (A : ι → Submodule R E) : Prop :=
  ∀ N : ∀ i : ι, Submodule R (A i),
    ∃ I : ι → Ideal R, ∀ i j : ι, I i • A j = if i = j then (N i).map (A i).subtype else ⊥

/-- Equivalence between external `IntersectionCondition` on `fun i ↦ A i` and
`InternalIntersectionCondition A` when `DirectSum.IsInternal A` holds. -/
theorem DirectSum.IsInternal.intersectionCondition_iff {A : ι → Submodule R E}
    (hA : DirectSum.IsInternal A) :
    IntersectionCondition R (fun i ↦ A i) ↔ InternalIntersectionCondition A := by
  let e : (⨁ i, A i) ≃ₗ[R] E := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA
  have hrange : ∀ i : ι,
      (LinearMap.range (DirectSum.lof R ι (fun k ↦ A k) i)).map e.toLinearMap = A i := by
    intro i
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨?_, fun hx ↦ ⟨DirectSum.lof R ι (fun k ↦ A k) i ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      change DirectSum.coeLinearMap A (DirectSum.lof R ι (fun k ↦ A k) i y) ∈ A i
      rw [DirectSum.coeLinearMap_lof]
      exact y.2
    · change DirectSum.coeLinearMap A (DirectSum.lof R ι (fun k ↦ A k) i ⟨x, hx⟩) = x
      rw [DirectSum.coeLinearMap_lof]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · have hN := congrArg (Submodule.map e.toLinearMap) (h (N.comap e.toLinearMap))
    rw [Submodule.map_comap_eq_of_surjective e.surjective, Submodule.map_iSup] at hN
    refine hN.trans (iSup_congr fun i ↦ ?_)
    rw [Submodule.map_inf _ e.injective,
      Submodule.map_comap_eq_of_surjective e.surjective, hrange i]
  · have hN := congrArg (Submodule.comap e.toLinearMap) (h (N.map e.toLinearMap))
    rw [Submodule.comap_map_eq_of_injective e.injective] at hN
    refine hN.trans ?_
    apply Submodule.map_injective_of_injective e.injective
    rw [Submodule.map_comap_eq_of_surjective e.surjective, Submodule.map_iSup]
    refine iSup_congr fun i ↦ ?_
    rw [Submodule.map_inf _ e.injective, hrange i]

/-- Equivalence between external `StrongOrthogonalityCondition` on `fun i ↦ A i` and
`InternalStrongOrthogonalityCondition A` when `DirectSum.IsInternal A` holds. -/
theorem DirectSum.IsInternal.strongOrthogonalityCondition_iff {A : ι → Submodule R E}
    (hA : DirectSum.IsInternal A) :
    StrongOrthogonalityCondition R (fun i ↦ A i) ↔ InternalStrongOrthogonalityCondition A := by
  let e : (⨁ i, A i) ≃ₗ[R] E := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA
  have hcomp : ∀ j : ι,
      e.toLinearMap.comp (DirectSum.lof R ι (fun k ↦ A k) j) = (A j).subtype := by
    intro j
    ext y
    change DirectSum.coeLinearMap A (DirectSum.lof R ι (fun k ↦ A k) j y) = y.1
    rw [DirectSum.coeLinearMap_lof]
  have hrange : ∀ j : ι,
      (LinearMap.range (DirectSum.lof R ι (fun k ↦ A k) j)).map e.toLinearMap = A j := by
    intro j
    rw [← LinearMap.range_comp, hcomp j, Submodule.range_subtype]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨I, hI⟩ := h N
    refine ⟨I, fun i j ↦ ?_⟩
    have hstep := congrArg (Submodule.map e.toLinearMap) (hI i j)
    rw [Submodule.map_smul'', hrange j] at hstep
    refine hstep.trans ?_
    split_ifs with hij
    · subst hij
      rw [← Submodule.map_comp, hcomp i]
    · exact Submodule.map_bot _
  · obtain ⟨I, hI⟩ := h N
    refine ⟨I, fun i j ↦ ?_⟩
    apply Submodule.map_injective_of_injective e.injective
    rw [Submodule.map_smul'', hrange j, hI i j]
    split_ifs with hij
    · subst hij
      rw [← Submodule.map_comp, hcomp i]
    · exact (Submodule.map_bot _).symm

/-- Internal version of Theorem `\label{1.20}`: an internal direct sum $E = \bigoplus_{\lambda \in
\Lambda} A_\lambda$ of submodules is a multiplication $R$-module if and only if
`InternalIntersectionCondition A` and `InternalStrongOrthogonalityCondition A` hold. -/
theorem DirectSum.IsInternal.isMultiplicationModule_iff {A : ι → Submodule R E}
    (hA : DirectSum.IsInternal A) :
    IsMultiplicationModule R E ↔
      InternalIntersectionCondition A ∧ InternalStrongOrthogonalityCondition A := by
  let e : (⨁ i, A i) ≃ₗ[R] E := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA
  rw [← e.isMultiplicationModule_iff,
    isMultiplicationModule_iff_intersection_and_strongOrthogonality,
    DirectSum.IsInternal.intersectionCondition_iff hA,
    DirectSum.IsInternal.strongOrthogonalityCondition_iff hA]

end InternalDirectSum

/-! ### Obstructions to strong orthogonality over Dedekind domains -/

section DedekindObstructions

/-- Over a nonzero commutative ring `D`, the direct sum `D ⊕ D` fails
`StrongOrthogonalityCondition`: if an ideal `I₀` satisfied `I₀ • ⊤ = ⊤` on the first factor and
`I₀ • ⊤ = ⊥` on the second factor, then `1 ∈ I₀` would annihilate `(0, 1)`. -/
theorem not_strongOrthogonalityCondition_self_prod_self (D : Type*) [CommRing D] [Nontrivial D] :
    ¬ StrongOrthogonalityCondition D (fun _ : Fin 2 ↦ D) := by
  intro hstrong
  obtain ⟨I, hI⟩ := hstrong (fun _ : Fin 2 ↦ (⊤ : Submodule D D))
  have h00 := hI 0 0
  have h01 := hI 0 1
  simp only [↓reduceIte, Submodule.map_top, smul_range_lof_eq_map_smul_top] at h00
  simp only [(by decide : (0 : Fin 2) ≠ 1), ↓reduceIte, smul_range_lof_eq_map_smul_top,
    map_lof_eq_bot_iff] at h01
  have htop : I 0 • (⊤ : Submodule D D) = ⊤ := by
    apply map_lof_injective (R := D) (M := fun _ : Fin 2 ↦ D) (j := 0)
    rw [h00, Submodule.map_top]
  rw [htop] at h01
  exact top_ne_bot h01

/-- Over a commutative ring `D`, if `p` is a proper ideal (`p ≠ ⊤`) and `a, b ≥ 1`, then the direct
product `(D ⧸ p ^ a) × (D ⧸ p ^ b)` is not a multiplication `D`-module. -/
theorem not_isMultiplicationModule_quotient_pow_prod {D : Type*} [CommRing D]
    {p : Ideal D} (hp_ne_top : p ≠ ⊤) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ IsMultiplicationModule D ((D ⧸ p ^ a) × (D ⧸ p ^ b)) := by
  intro hmult
  let u : (D ⧸ p ^ a) × (D ⧸ p ^ b) :=
    (Ideal.Quotient.mk (p ^ a) 1, Ideal.Quotient.mk (p ^ b) 1)
  let N : Submodule D ((D ⧸ p ^ a) × (D ⧸ p ^ b)) := Submodule.span D {u}
  obtain ⟨I, hI⟩ := IsMultiplicationModule.exists_smul_top_eq N
  have hu_mem : u ∈ I • (⊤ : Submodule D ((D ⧸ p ^ a) × (D ⧸ p ^ b))) :=
    hI ▸ Submodule.mem_span_singleton_self u
  have hgen : ∀ z ∈ I • (⊤ : Submodule D ((D ⧸ p ^ a) × (D ⧸ p ^ b))),
      (z.1, (0 : D ⧸ p ^ b)) ∈ I • (⊤ : Submodule D ((D ⧸ p ^ a) × (D ⧸ p ^ b))) := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun r hr y _ ↦ ?_) fun x₁ x₂ hx₁ hx₂ ↦ ?_
    · have hprod : ((r • y).1, (0 : D ⧸ p ^ b)) = r • (y.1, (0 : D ⧸ p ^ b)) := by
        ext <;> simp
      rw [hprod]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · have hadd : ((x₁ + x₂).1, (0 : D ⧸ p ^ b)) = (x₁.1, 0) + (x₂.1, 0) := by
        ext <;> simp
      rw [hadd]
      exact Submodule.add_mem _ hx₁ hx₂
  have h10_mem : ((Ideal.Quotient.mk (p ^ a) 1, 0) : (D ⧸ p ^ a) × (D ⧸ p ^ b)) ∈ N := by
    rw [hI]
    exact hgen u hu_mem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h10_mem
  have hr1 : r • Ideal.Quotient.mk (p ^ a) 1 = Ideal.Quotient.mk (p ^ a) 1 :=
    congrArg Prod.fst hr
  have hr0 : r • Ideal.Quotient.mk (p ^ b) 1 = 0 :=
    congrArg Prod.snd hr
  have hmk_a : r • Ideal.Quotient.mk (p ^ a) 1 = Ideal.Quotient.mk (p ^ a) r := by
    change r • (Submodule.Quotient.mk 1 : D ⧸ p ^ a) = Submodule.Quotient.mk r
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hmk_b : r • Ideal.Quotient.mk (p ^ b) 1 = Ideal.Quotient.mk (p ^ b) r := by
    change r • (Submodule.Quotient.mk 1 : D ⧸ p ^ b) = Submodule.Quotient.mk r
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hmk_a] at hr1
  rw [hmk_b] at hr0
  have hsub_mem : 1 - r ∈ p ^ a :=
    Ideal.Quotient.eq.mp hr1.symm
  have hr_mem : r ∈ p ^ b :=
    Ideal.Quotient.eq_zero_iff_mem.mp hr0
  have h1_mem : (1 : D) ∈ p := by
    have h1_eq : (1 : D) = (1 - r) + r := (sub_add_cancel 1 r).symm
    rw [h1_eq]
    exact p.add_mem ((Ideal.pow_le_self (by omega)) hsub_mem)
      ((Ideal.pow_le_self (by omega)) hr_mem)
  exact hp_ne_top (Ideal.eq_top_of_isUnit_mem p h1_mem isUnit_one)

end DedekindObstructions

end

end Papers.arxiv_2312_17170
