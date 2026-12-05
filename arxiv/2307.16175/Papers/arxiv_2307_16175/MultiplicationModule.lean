module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
"phi-delta-S-primary submodule", arXiv:2307.16175v1 (2023-07-30),
https://arxiv.org/abs/2307.16175v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.RingTheory.Ideal.Operations

import PaperLib.LinearAlgebra.Submodule.Saturation
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Multiplication Modules, Submodule Products, and Prime Radicals

This module develops the multiplication-module, residual submodule product, and submodule prime
radical prerequisites used in Section 2 of `arXiv:2307.16175v1` under standard Lean axioms, built
on canonical `Mathlib` ideals/submodules and `PaperLib` prime submodules (`Submodule.IsPrime`).

## Main declarations

- `Papers.arxiv_2307_16175.IsMultiplicationModule`,
  `Papers.arxiv_2307_16175.isMultiplicationModule_def`,
  `Papers.arxiv_2307_16175.isMultiplicationModule_iff`,
  `Papers.arxiv_2307_16175.exists_ideal_smul_top`,
  `Papers.arxiv_2307_16175.colon_univ_smul_top_le`,
  `Papers.arxiv_2307_16175.colon_univ_smul_top_eq`,
  `Papers.arxiv_2307_16175.isMultiplicationModule_iff_colon_univ_smul_top`: multiplication
  modules and their colon-ideal characterization $(N :_R M) M = N$.
- `Papers.arxiv_2307_16175.IsMultiplicationModule.of_span_singleton_eq_top`,
  `Papers.arxiv_2307_16175.IsMultiplicationModule.of_surjective`,
  `Papers.arxiv_2307_16175.instIsMultiplicationModuleSelf`,
  `Papers.arxiv_2307_16175.instIsMultiplicationModuleQuotient`: cyclic, self, and quotient
  multiplication modules.
- `Papers.arxiv_2307_16175.mulMod`, `Papers.arxiv_2307_16175.mulMod_def`,
  `Papers.arxiv_2307_16175.mulMod_eq_smul_smul_top`, `Papers.arxiv_2307_16175.mulMod_comm`,
  `Papers.arxiv_2307_16175.mulMod_assoc`: residual submodule product $N K = (N :_R M) K$.
- `Papers.arxiv_2307_16175.primeRadical`, `Papers.arxiv_2307_16175.primeRadical_def`,
  `Papers.arxiv_2307_16175.primeRadical_mulMod_self`,
  `Papers.arxiv_2307_16175.primeRadical_eq_radical_colon_univ_smul_top`: prime radical of a
  submodule and the El-Bast--Smith formula $\sqrt{N} = \sqrt{(N :_R M)} M$.

## Source correspondence

- `main.tex` (`arXiv:2307.16175v1`):
  - Lines 290--293 (multiplication-module product $L N = I J M$): `IsMultiplicationModule`,
    `mulMod`, `mulMod_eq_smul_smul_top`, `mulMod_comm`.
  - Lines 327--331 (recall of multiplication modules from `\cite{ALBAST}` and $N = I M$):
    `exists_ideal_smul_top`, `colon_univ_smul_top_eq`.
  - Lines 353--359 (submodule radical and `\cite{ALBAST}` Theorem 2.12 $\sqrt{N} = \sqrt{I} M$,
    $\sqrt{N^2} = \sqrt{N}$): `primeRadical`, `primeRadical_eq_radical_colon_univ_smul_top`,
    `primeRadical_mulMod_self`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2307_16175

open Submodule

/-! ### Multiplication modules -/

section MultiplicationBasic

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An $R$-module $M$ over a commutative semiring $R$ is a *multiplication module* if every
submodule $N \le M$ has the form $I \cdot \top$ for some ideal $I$ of $R$. -/
class IsMultiplicationModule : Prop where
  /-- Every submodule of $M$ is obtained by scaling $\top$ by an ideal of $R$. -/
  exists_ideal_smul_top' : ∀ N : Submodule R M, ∃ I : Ideal R, N = I • (⊤ : Submodule R M)

/-- Definitional unfolding of `IsMultiplicationModule`. -/
theorem isMultiplicationModule_def :
    IsMultiplicationModule R M ↔
      ∀ N : Submodule R M, ∃ I : Ideal R, N = I • (⊤ : Submodule R M) :=
  ⟨fun h ↦ h.exists_ideal_smul_top', fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsMultiplicationModule` by existence of scaling ideals. -/
@[simp]
theorem isMultiplicationModule_iff :
    IsMultiplicationModule R M ↔
      ∀ N : Submodule R M, ∃ I : Ideal R, N = I • (⊤ : Submodule R M) :=
  isMultiplicationModule_def R M

end MultiplicationBasic

section ColonCharacterization

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- In a multiplication $R$-module $M$, every submodule $N$ equals $I \cdot \top$ for some ideal
$I$ of $R$. -/
theorem exists_ideal_smul_top [IsMultiplicationModule R M] (N : Submodule R M) :
    ∃ I : Ideal R, N = I • (⊤ : Submodule R M) :=
  IsMultiplicationModule.exists_ideal_smul_top' N

/-- For an ideal $I$ and submodule $N \le M$, $I \le (N :_R M)$ holds iff $I \cdot \top \le N$. -/
theorem le_colon_univ_iff_smul_top_le {I : Ideal R} {N : Submodule R M} :
    I ≤ N.colon Set.univ ↔ I • (⊤ : Submodule R M) ≤ N := by
  refine ⟨fun h ↦ smul_le.mpr fun r hr x _ ↦ mem_colon_univ_iff.mp (h hr) x,
    fun h r hr ↦ mem_colon_univ_iff.mpr fun x ↦ h (smul_mem_smul hr mem_top)⟩

/-- For every submodule $N \le M$, $(N :_R M) \cdot \top \le N$. -/
theorem colon_univ_smul_top_le (N : Submodule R M) :
    N.colon Set.univ • (⊤ : Submodule R M) ≤ N :=
  le_colon_univ_iff_smul_top_le.mp le_rfl

/-- In a multiplication $R$-module $M$, every submodule $N$ satisfies $(N :_R M) \cdot \top = N$. -/
@[simp]
theorem colon_univ_smul_top_eq [IsMultiplicationModule R M] (N : Submodule R M) :
    N.colon Set.univ • (⊤ : Submodule R M) = N := by
  refine le_antisymm (colon_univ_smul_top_le N) ?_
  obtain ⟨I, rfl⟩ := exists_ideal_smul_top N
  exact smul_mono_left (le_colon_univ_iff_smul_top_le.mpr le_rfl)

/-- An $R$-module $M$ is a multiplication module iff $(N :_R M) \cdot \top = N$ for all
$N \le M$. -/
theorem isMultiplicationModule_iff_colon_univ_smul_top :
    IsMultiplicationModule R M ↔
      ∀ N : Submodule R M, N.colon Set.univ • (⊤ : Submodule R M) = N :=
  ⟨fun _ N ↦ colon_univ_smul_top_eq N,
    fun h ↦ ⟨fun N ↦ ⟨N.colon Set.univ, (h N).symm⟩⟩⟩

/-- Every cyclic $R$-module $M = R x$ is a multiplication $R$-module. -/
theorem IsMultiplicationModule.of_span_singleton_eq_top {x : M}
    (hx : Submodule.span R {x} = ⊤) : IsMultiplicationModule R M := by
  refine ⟨fun N ↦ ⟨N.colon {x}, le_antisymm (fun m hm ↦ ?_) ?_⟩⟩
  · have hm_top : m ∈ Submodule.span R {x} := hx ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm_top
    exact Submodule.smul_mem_smul (Submodule.mem_colon_singleton.mpr hm) Submodule.mem_top
  · refine Submodule.smul_le.mpr fun r hr m _ ↦ ?_
    have hm_top : m ∈ Submodule.span R {x} := hx ▸ Submodule.mem_top
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hm_top
    rw [smul_comm]
    exact N.smul_mem s (Submodule.mem_colon_singleton.mp hr)

/-- Surjective $R$-linear images of multiplication modules are multiplication modules. -/
theorem IsMultiplicationModule.of_surjective {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] M'} (hf : Function.Surjective f) [IsMultiplicationModule R M] :
    IsMultiplicationModule R M' := by
  refine ⟨fun N' ↦ ?_⟩
  obtain ⟨I, hI⟩ := exists_ideal_smul_top (N'.comap f)
  refine ⟨I, ?_⟩
  calc
    N' = (N'.comap f).map f := (Submodule.map_comap_eq_of_surjective hf N').symm
    _ = (I • (⊤ : Submodule R M)).map f := by rw [hI]
    _ = I • ((⊤ : Submodule R M).map f) := Submodule.map_smul'' (I := I) (N := ⊤) f
    _ = I • (⊤ : Submodule R M') := by rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf]

end ColonCharacterization

section MultiplicationInstances

/-- Every commutative semiring $R$ is a multiplication module over itself. -/
instance instIsMultiplicationModuleSelf (R : Type*) [CommSemiring R] :
    IsMultiplicationModule R R :=
  IsMultiplicationModule.of_span_singleton_eq_top Ideal.span_singleton_one

/-- Every quotient of a multiplication module over a commutative ring is a multiplication module. -/
instance instIsMultiplicationModuleQuotient {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [IsMultiplicationModule R M] (K : Submodule R M) :
    IsMultiplicationModule R (M ⧸ K) :=
  IsMultiplicationModule.of_surjective K.mkQ_surjective

end MultiplicationInstances

/-! ### Residual submodule product -/

section MulMod

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The residual product of two $R$-submodules $N, K \le M$ is $(N :_R M) \cdot K$. -/
def mulMod (N K : Submodule R M) : Submodule R M :=
  N.colon Set.univ • K

/-- Definitional unfolding of `mulMod`. -/
theorem mulMod_def (N K : Submodule R M) :
    mulMod N K = N.colon Set.univ • K :=
  rfl

/-- The residual product `mulMod N K` is contained in the right factor `K`. -/
theorem mulMod_le_right (N K : Submodule R M) : mulMod N K ≤ K :=
  smul_le_right

/-- The residual product `mulMod N K` is contained in the left factor `N`. -/
theorem mulMod_le_left (N K : Submodule R M) : mulMod N K ≤ N :=
  smul_le.mpr fun _ hr _ _ ↦ mem_colon_univ_iff.mp hr _

/-- Viewing ideals $I, J$ of $R$ as $R$-submodules of $R$, `mulMod` agrees with ideal product. -/
@[simp]
theorem mulMod_ideal (I J : Ideal R) :
    mulMod (I : Submodule R R) (J : Submodule R R) = I * J := by
  rw [mulMod_def, colon_univ, Ideal.smul_eq_mul]

/-- Monotonicity of `mulMod` in both arguments. -/
theorem mulMod_mono {N₁ N₂ K₁ K₂ : Submodule R M} (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    mulMod N₁ K₁ ≤ mulMod N₂ K₂ :=
  smul_mono (colon_mono hN Set.Subset.rfl) hK

section MultiplicationProduct

variable [IsMultiplicationModule R M]

/-- In a multiplication module, if $N = I \cdot \top$ and $K = J \cdot \top$, then
`mulMod N K = (I * J) • ⊤` independently of the choices of $I$ and $J$. -/
theorem mulMod_eq_smul_smul_top {N K : Submodule R M} {I J : Ideal R}
    (hN : N = I • (⊤ : Submodule R M)) (hK : K = J • (⊤ : Submodule R M)) :
    mulMod N K = (I * J) • (⊤ : Submodule R M) := by
  rw [mulMod_def, hK, ← Submodule.mul_smul, Ideal.mul_comm, Submodule.mul_smul,
    colon_univ_smul_top_eq, hN, ← Submodule.mul_smul, Ideal.mul_comm]

/-- Commutativity of `mulMod` on a multiplication module. -/
theorem mulMod_comm (N K : Submodule R M) : mulMod N K = mulMod K N := by
  obtain ⟨I, hI⟩ := exists_ideal_smul_top N
  obtain ⟨J, hJ⟩ := exists_ideal_smul_top K
  rw [mulMod_eq_smul_smul_top hI hJ, mulMod_eq_smul_smul_top hJ hI, Ideal.mul_comm]

/-- Associativity of `mulMod` on a multiplication module. -/
theorem mulMod_assoc (N K L : Submodule R M) :
    mulMod (mulMod N K) L = mulMod N (mulMod K L) := by
  obtain ⟨I, hI⟩ := exists_ideal_smul_top N
  obtain ⟨J, hJ⟩ := exists_ideal_smul_top K
  obtain ⟨H, hH⟩ := exists_ideal_smul_top L
  rw [mulMod_eq_smul_smul_top hI hJ, mulMod_eq_smul_smul_top rfl hH,
    mulMod_eq_smul_smul_top hJ hH, mulMod_eq_smul_smul_top hI rfl, Ideal.mul_assoc]

/-- Right identity law for `mulMod` on a multiplication module. -/
@[simp]
theorem mulMod_top (N : Submodule R M) : mulMod N (⊤ : Submodule R M) = N :=
  colon_univ_smul_top_eq N

/-- Left identity law for `mulMod` on a multiplication module. -/
@[simp]
theorem top_mulMod (N : Submodule R M) : mulMod (⊤ : Submodule R M) N = N := by
  rw [mulMod_comm, mulMod_top]

end MultiplicationProduct

end MulMod

/-! ### Prime radical of a submodule and the El-Bast--Smith theorem -/

section PrimeRadicalSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The *prime radical* of a submodule $N \le M$ is the intersection of all prime submodules
$P \le M$ containing $N$. -/
def primeRadical (N : Submodule R M) : Submodule R M :=
  sInf {P : Submodule R M | N ≤ P ∧ P.IsPrime}

/-- Definitional unfolding of `primeRadical`. -/
theorem primeRadical_def (N : Submodule R M) :
    primeRadical N = sInf {P : Submodule R M | N ≤ P ∧ P.IsPrime} :=
  rfl

/-- Membership in `primeRadical N` means membership in every prime submodule containing `N`. -/
@[simp]
theorem mem_primeRadical_iff {N : Submodule R M} {x : M} :
    x ∈ primeRadical N ↔ ∀ P : Submodule R M, N ≤ P → P.IsPrime → x ∈ P := by
  simp [primeRadical_def]

/-- Every submodule is contained in its prime radical. -/
theorem le_primeRadical (N : Submodule R M) : N ≤ primeRadical N :=
  le_sInf fun _ hP ↦ hP.1

/-- Any prime submodule containing `N` contains `primeRadical N`. -/
theorem primeRadical_le_of_isPrime {N P : Submodule R M} (hNP : N ≤ P) (hP : P.IsPrime) :
    primeRadical N ≤ P :=
  sInf_le ⟨hNP, hP⟩

/-- Monotonicity of `primeRadical`. -/
theorem primeRadical_mono {N K : Submodule R M} (hNK : N ≤ K) :
    primeRadical N ≤ primeRadical K :=
  le_sInf fun _ hP ↦ sInf_le ⟨hNK.trans hP.1, hP.2⟩

/-- The prime radical of `⊤` is `⊤`. -/
@[simp]
theorem primeRadical_top : primeRadical (⊤ : Submodule R M) = ⊤ :=
  eq_top_iff.mpr (le_primeRadical ⊤)

/-- Viewing an ideal $I$ of $R$ as an $R$-submodule of $R$, `primeRadical` equals
`Ideal.radical`. -/
@[simp]
theorem primeRadical_ideal_eq (I : Ideal R) :
    primeRadical (I : Submodule R R) = I.radical := by
  rw [Ideal.radical_eq_sInf, primeRadical_def]
  congr 1
  ext P
  exact and_congr_right fun _ ↦ isPrime_iff_idealIsPrime

/-- For every submodule $N \le M$, $\sqrt{(N :_R M)} \cdot \top \le \mathrm{rad}_M(N)$. -/
theorem radical_colon_univ_smul_top_le_primeRadical (N : Submodule R M) :
    (N.colon Set.univ).radical • (⊤ : Submodule R M) ≤ primeRadical N := by
  refine le_sInf fun P ⟨hNP, hP⟩ ↦ le_colon_univ_iff_smul_top_le.mp ?_
  exact hP.isPrime_colon_univ.radical_le_iff.mpr (colon_mono hNP Set.Subset.rfl)

/-- In a multiplication module over a commutative semiring, squaring a submodule under `mulMod`
preserves its prime radical. -/
theorem primeRadical_mulMod_self [IsMultiplicationModule R M] (N : Submodule R M) :
    primeRadical (mulMod N N) = primeRadical N := by
  refine le_antisymm (primeRadical_mono (mulMod_le_left N N)) (le_sInf fun P ⟨hN2, hP⟩ ↦ ?_)
  refine primeRadical_le_of_isPrime ?_ hP
  have hmul : mulMod N N = (N.colon Set.univ ^ 2) • (⊤ : Submodule R M) := by
    rw [sq]
    exact mulMod_eq_smul_smul_top (colon_univ_smul_top_eq N).symm
      (colon_univ_smul_top_eq N).symm
  have hcol2 : N.colon Set.univ ^ 2 ≤ P.colon Set.univ :=
    le_colon_univ_iff_smul_top_le.mpr (hmul ▸ hN2)
  have hcol : N.colon Set.univ ≤ P.colon Set.univ := fun r hr ↦
    hP.isPrime_colon_univ.mem_of_pow_mem 2 (hcol2 (Ideal.pow_mem_pow hr 2))
  rw [← colon_univ_smul_top_eq N]
  exact le_colon_univ_iff_smul_top_le.mp hcol

end PrimeRadicalSemiring

section ElBastSmith

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma radical_colon_not_eq_top_of_notMem
    (N : Submodule R M) {x : M} (hx : x ∉ (N.colon Set.univ).radical • (⊤ : Submodule R M)) :
    (((N.colon Set.univ).radical • (⊤ : Submodule R M)).colon {x}) ≠ ⊤ := by
  intro htop
  exact hx ((mem_colon_singleton.mp (htop ▸ mem_top) : (1 : R) • x ∈ _) |> fun h ↦ by
    simpa only [one_smul] using h)

private lemma maximal_smul_top_ne_top_of_notMem [IsMultiplicationModule R M]
    (N : Submodule R M) {x : M}
    {𝔪 : Ideal R} (hmax : 𝔪.IsMaximal)
    (hJ : (((N.colon Set.univ).radical • (⊤ : Submodule R M)).colon {x}) ≤ 𝔪) :
    𝔪 • (⊤ : Submodule R M) ≠ ⊤ := by
  intro hm_top
  obtain ⟨A, hA⟩ := exists_ideal_smul_top (span R {x})
  have hfg : (span R {x}).FG := fg_span_singleton x
  have hle : span R {x} ≤ 𝔪 • span R {x} := by
    conv_lhs => rw [hA, ← hm_top, ← Submodule.mul_smul, Ideal.mul_comm, Submodule.mul_smul, ← hA]
  obtain ⟨m, hm, hmx⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 _ hfg hle
  have hmemJ : m ∈ (((N.colon Set.univ).radical • (⊤ : Submodule R M)).colon {x}) := by
    rw [mem_colon_singleton, hmx x (mem_span_singleton_self x)]
    exact zero_mem _
  have h1 : (1 : R) ∈ 𝔪 := by
    have hsub := 𝔪.sub_mem (hJ hmemJ) hm
    simpa only [sub_sub_cancel] using hsub
  exact hmax.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)

private lemma exists_prime_le_maximal_avoiding
    (N : Submodule R M) {x y : M}
    {𝔪 : Ideal R} (hmax : 𝔪.IsMaximal)
    (hJ : (((N.colon Set.univ).radical • (⊤ : Submodule R M)).colon {x}) ≤ 𝔪)
    {r m : R} (hm : m ∈ 𝔪) (hrm : (1 - m) • x = r • y) :
    ∃ 𝔭 : Ideal R, 𝔭.IsPrime ∧ 𝔭 ≤ 𝔪 ∧ (N.colon Set.univ).radical ≤ 𝔭 ∧ r ∉ 𝔭 := by
  have : 𝔪.IsPrime := hmax.isPrime
  let L := Localization.AtPrime 𝔪
  let f := algebraMap R L
  let Iloc : Ideal L := ((N.colon Set.univ).radical).map f
  have hnot_rad : f r ∉ Iloc.radical := by
    intro hrad
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hrad
    rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl L] at hk
    obtain ⟨v, hv, hvr⟩ := hk
    have hm1 : 1 - m ∉ 𝔪 := fun h1m ↦ by
      have h1 : (1 : R) ∈ 𝔪 := by simpa using 𝔪.add_mem h1m hm
      exact hmax.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)
    have hvr_rad : (v : R) * r ∈ (N.colon Set.univ).radical := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [pow_zero, mul_one] at hvr
        exact ((N.colon Set.univ).radical).mul_mem_right r hvr
      · have hv_pow : (v : R) ^ k = (v : R) ^ (k - 1) * (v : R) := by
          conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ]
        have hmul_pow : ((v : R) * r) ^ k = (v : R) ^ (k - 1) * ((v : R) * r ^ k) := by
          rw [mul_pow, hv_pow, mul_assoc]
        exact Ideal.radical_isRadical _
          ⟨k, hmul_pow ▸ ((N.colon Set.univ).radical).mul_mem_left ((v : R) ^ (k - 1)) hvr⟩
    have hmemJ : (v : R) * (1 - m) ∈
        (((N.colon Set.univ).radical • (⊤ : Submodule R M)).colon {x}) := by
      rw [mem_colon_singleton, mul_smul, hrm, ← mul_smul]
      exact smul_mem_smul hvr_rad mem_top
    rcases hmax.isPrime.mem_or_mem (hJ hmemJ) with hv_mem | h1m_mem
    · exact hv hv_mem
    · exact hm1 h1m_mem
  rw [Ideal.radical_eq_sInf] at hnot_rad
  simp only [Ideal.mem_sInf, Set.mem_ofPred_eq, not_forall] at hnot_rad
  obtain ⟨𝔭', ⟨hIloc, h𝔭'⟩, hr𝔭'⟩ := hnot_rad
  refine ⟨𝔭'.comap f, h𝔭'.comap f, ?_, Ideal.map_le_iff_le_comap.mp hIloc, hr𝔭'⟩
  have hle_max : 𝔭' ≤ IsLocalRing.maximalIdeal L := IsLocalRing.le_maximalIdeal h𝔭'.ne_top
  calc
    𝔭'.comap f ≤ (IsLocalRing.maximalIdeal L).comap f := Ideal.comap_mono hle_max
    _ = 𝔪 := Localization.AtPrime.under_maximalIdeal

/-- **El-Bast--Smith prime radical formula.** In any multiplication module $M$ over a commutative
ring $R$, the prime radical `primeRadical N` of a submodule $N \le M$ equals
$\sqrt{(N :_R M)} \cdot \top$. -/
theorem primeRadical_eq_radical_colon_univ_smul_top [IsMultiplicationModule R M]
    (N : Submodule R M) :
    primeRadical N = (N.colon Set.univ).radical • (⊤ : Submodule R M) := by
  refine le_antisymm ?_ (radical_colon_univ_smul_top_le_primeRadical N)
  intro x hx
  by_contra hx_rad
  let J := ((N.colon Set.univ).radical • (⊤ : Submodule R M)).colon {x}
  obtain ⟨𝔪, hmax, hJ⟩ := Ideal.exists_le_maximal J (radical_colon_not_eq_top_of_notMem N hx_rad)
  have hm_ne_top : 𝔪 • (⊤ : Submodule R M) ≠ ⊤ :=
    maximal_smul_top_ne_top_of_notMem N hmax hJ
  have hm_not_top : ¬ (⊤ : Submodule R M) ≤ 𝔪 • (⊤ : Submodule R M) :=
    fun h ↦ hm_ne_top (top_unique h)
  obtain ⟨y, _, hy⟩ := IsConcreteLE.not_le_iff_exists.mp hm_not_top
  obtain ⟨B, hB⟩ := exists_ideal_smul_top (span R {y})
  have hB_not_le : ¬ B ≤ 𝔪 := fun hBm ↦ hy <| by
    have hyB : y ∈ B • (⊤ : Submodule R M) := hB ▸ mem_span_singleton_self y
    exact smul_mono_left hBm hyB
  have hlt : 𝔪 < B ⊔ 𝔪 := lt_of_le_of_ne le_sup_right fun h ↦ hB_not_le (h ▸ le_sup_left)
  have hsup : B ⊔ 𝔪 = ⊤ := (Ideal.isMaximal_def.mp hmax).2 (B ⊔ 𝔪) hlt
  have h1 : (1 : R) ∈ B ⊔ 𝔪 := hsup.symm ▸ Submodule.mem_top
  obtain ⟨b, hb, m, hm, hbm⟩ := mem_sup.mp h1
  have hb_eq : b = 1 - m := eq_sub_of_add_eq hbm
  have h1m_mem : ∀ w : M, (1 - m) • w ∈ span R {y} := by
    intro w
    have hwB : (1 - m) • w ∈ B • (⊤ : Submodule R M) := by
      rw [← hb_eq]
      exact smul_mem_smul hb mem_top
    exact hB ▸ hwB
  obtain ⟨r, hr_eq⟩ := mem_span_singleton.mp (h1m_mem x)
  have hrm : (1 - m) • x = r • y := hr_eq.symm
  obtain ⟨𝔭, h𝔭_prime, h𝔭_le, hrad_le, hr_not⟩ :=
    exists_prime_le_maximal_avoiding N hmax hJ hm hrm
  let P : Submodule R M := (𝔭 • (⊤ : Submodule R M)).saturationBy 𝔪.primeCompl
  have hm1 : 1 - m ∉ 𝔪 := fun h1m ↦ by
    have h1m' : (1 : R) ∈ 𝔪 := by simpa using 𝔪.add_mem h1m hm
    exact hmax.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1m')
  have hmul_mem : ∀ w ∈ 𝔭 • (⊤ : Submodule R M), (1 - m) • w ∈ 𝔭 • span R {y} := by
    intro w hw
    refine Submodule.smul_induction_on hw (fun p hp q _ ↦ ?_)
      (fun a b ha hb ↦ by rw [smul_add]; exact add_mem ha hb)
    rw [smul_comm]
    exact smul_mem_smul hp (h1m_mem q)
  have hkill_of_zero : ∀ c : R, c • y = 0 → (1 - m) * c ∈ N.colon Set.univ := by
    intro c hc
    rw [mem_colon_univ_iff]
    intro z
    obtain ⟨s, hs⟩ := mem_span_singleton.mp (h1m_mem z)
    rw [mul_comm (1 - m), mul_smul, ← hs, smul_comm, hc, smul_zero]
    exact N.zero_mem
  have hN_le_P : N ≤ P := by
    rw [← colon_univ_smul_top_eq N]
    exact (smul_mono_left (Ideal.le_radical.trans hrad_le)).trans (le_saturationBy _ _)
  have hx_not_P : x ∉ P := by
    intro hxP
    rw [mem_saturationBy_iff] at hxP
    obtain ⟨u, hu_not, hux⟩ := hxP
    have hux' : (1 - m) • (u • x) ∈ 𝔭 • span R {y} := hmul_mem _ hux
    have hury : (u * r) • y ∈ 𝔭 • span R {y} := by
      rwa [mul_smul, ← hrm, smul_comm u (1 - m) x]
    rw [mem_smul_span_singleton] at hury
    obtain ⟨p, hp, hpy⟩ := hury
    have hurp_in : (1 - m) * (u * r - p) ∈ 𝔭 :=
      hrad_le (Ideal.le_radical (hkill_of_zero _ (by rw [sub_smul, hpy, sub_self])))
    have hur_in : (1 - m) * (u * r) ∈ 𝔭 := by
      have hsub : (1 - m) * (u * r) = (1 - m) * (u * r - p) + (1 - m) * p := by ring
      rw [hsub]
      exact 𝔭.add_mem hurp_in (𝔭.mul_mem_left _ hp)
    rcases h𝔭_prime.mem_or_mem hur_in with h1m | hur
    · exact hm1 (h𝔭_le h1m)
    · rcases h𝔭_prime.mem_or_mem hur with hu | hr
      · exact hu_not (h𝔭_le hu)
      · exact hr_not hr
  have hP_prime : P.IsPrime := by
    rw [isPrime_iff]
    refine ⟨fun htop ↦ hx_not_P (htop ▸ mem_top), fun {a z} haz ↦ ?_⟩
    by_cases ha : a ∈ 𝔭
    · refine Or.inr (mem_colon_univ_iff.mpr fun w ↦ ?_)
      exact le_saturationBy _ _ (smul_mem_smul ha mem_top)
    · refine Or.inl ?_
      rw [mem_saturationBy_iff] at haz ⊢
      obtain ⟨u, hu_not, huaz⟩ := haz
      obtain ⟨t, ht⟩ := mem_span_singleton.mp (h1m_mem z)
      have huat_y : (u * a * t) • y ∈ 𝔭 • span R {y} := by
        have huaz' := hmul_mem _ huaz
        rw [smul_comm (1 - m) u, smul_comm (1 - m) a, ← ht, smul_comm a, ← mul_smul,
          ← mul_smul, mul_right_comm u t a] at huaz'
        exact huaz'
      rw [mem_smul_span_singleton] at huat_y
      obtain ⟨p, hp, hpy⟩ := huat_y
      have huat_in : (1 - m) * (u * a * t) ∈ 𝔭 := by
        have huatp_in : (1 - m) * (u * a * t - p) ∈ 𝔭 :=
          hrad_le (Ideal.le_radical (hkill_of_zero _ (by rw [sub_smul, hpy, sub_self])))
        have hsub : (1 - m) * (u * a * t) =
            (1 - m) * (u * a * t - p) + (1 - m) * p := by ring
        rw [hsub]
        exact 𝔭.add_mem huatp_in (𝔭.mul_mem_left _ hp)
      have ht_in : t ∈ 𝔭 := by
        rcases h𝔭_prime.mem_or_mem huat_in with h1m | huat
        · exact False.elim (hm1 (h𝔭_le h1m))
        · rcases h𝔭_prime.mem_or_mem huat with hua | ht'
          · rcases h𝔭_prime.mem_or_mem hua with hu | ha'
            · exact False.elim (hu_not (h𝔭_le hu))
            · exact False.elim (ha ha')
          · exact ht'
      refine ⟨1 - m, hm1, ?_⟩
      rw [← ht]
      exact smul_mem_smul ht_in mem_top
  exact hx_not_P (primeRadical_le_of_isPrime hN_le_P hP_prime hx)

end ElBastSmith

end Papers.arxiv_2307_16175
