module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Se Wook Jang, Byeong Moon Kim, Kwang Hoon
   Kim, "The Euler-Glaisher Theorem over Totally Real Number Fields", arXiv:2311.18515,
   https://arxiv.org/abs/2311.18515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Papers.arxiv_2311_18515.FormalQSums
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Ideal Partitions and the Euler-Glaisher Theorem over Totally Real Number Fields

Let $K$ be a totally real number field with ring of integers $\mathcal{O}_K$ and totally positive
cone $\mathcal{O}_K^+$. This module formalizes Section 4 of Jang, Kim, and Kim
(`arXiv:2311.18515`) under standard Lean axioms:

1. **$\mathfrak{p}$-adic order and Dedekind-domain ideal factorization**:
   For a prime ideal $\mathfrak{p}$ of $\mathcal{O}_K$ and $\delta \in \mathcal{O}_K \setminus
   \{0\}$, we define `padicOrderIdeal 𝔭 δ` ($\nu_{\mathfrak{p}}(\delta)$) and prove the
   characterization $\nu_{\mathfrak{p}}(\delta) = k \leftrightarrow \delta \in \mathfrak{p}^k
   \wedge \delta \notin \mathfrak{p}^{k+1}$ (`padicOrderIdeal_eq_iff`), additivity on products
   (`padicOrderIdeal_mul`), and joint prime-ideal factorization of $(d)$ and $\mathfrak{a}$
   whenever $d \in \mathbb{Z}^+ \cap \mathfrak{a}$
   (`exists_prime_factorization_span_natCast_and_ideal`).
2. **Ideal partition set $S$ and main partition identity**:
   For an ideal $\mathfrak{a}$ of $\mathcal{O}_K$ and $d \in \mathbb{Z}^+ \cap \mathfrak{a}$, we
   define $S = \mathcal{O}_K^+ \setminus \bigcup_{j=0}^\infty (\mathfrak{a}(d^j) \setminus
   (d^{j+1}))$ (`idealPartitionSet`), establish the base-$d$ ray bijection
   $(\mathcal{O}_K^+ \setminus \mathfrak{a}) \times \mathbb{N} \simeq S$ for $d \ge 2$
   (`idealPartitionRayEquiv`), and prove the infinite-product, generating-function, and partition
   identities $p(''\mathcal{O}_K^+ \setminus \mathfrak{a}'', \delta) = p(''S''(\le d - 1), \delta)$
   (`tprod_sdiff_ideal_eq_tprod_idealPartitionSet`, `partGenFun_sdiff_ideal_eq_partGenFunLe`,
   `partCountSub_sdiff_ideal_eq_idealPartitionSet`).
3. **The Euler-Glaisher theorem over totally real number fields**:
   Specializing $\mathfrak{a} = (d)$ yields $\mathcal{O}_K^+ \setminus (d) = \mathcal{O}_{K,d}^+$
   (`totallyPosNotDvd`) and $S = \mathcal{O}_K^+$ (`idealPartitionSet_span_eq`), proving
   $p(''\mathcal{O}_{K,d}^+'', \delta) = p(''\mathcal{O}_K^+''(\le d - 1), \delta)$
   (`euler_glaisher_totallyReal`) and its $d = 2$ Euler specialization (`euler_totallyReal`,
   `euler_distinct_totallyReal`).
4. **Concrete instantiations and partition evaluations over $\mathbb{Q}(\sqrt{2})$**:
   We instantiate $\mathbb{Q}(\sqrt{2})$ as a totally real number field (`QSqrt2`, `mkIntSqrt2`),
   characterize $\mathcal{O}_{\mathbb{Q}(\sqrt{2})}^+$ (`mkIntSqrt2_mem_totallyPosIntegers_iff`),
   establish the $\mathfrak{p}$-adic descriptions of $S$ for $\mathfrak{a} = (\sqrt{2}), d = 2$
   and $\mathfrak{a} = (3\sqrt{2}), d = 6$, and verify all concrete partition counts for
   $6 + 2\sqrt{2}$ and $7 + 4\sqrt{2}$.

## Main declarations

- `Papers.arxiv_2311_18515.padicOrderIdeal`,
  `Papers.arxiv_2311_18515.padicOrderIdeal_eq_iff`,
  `Papers.arxiv_2311_18515.padicOrderIdeal_mul`,
  `Papers.arxiv_2311_18515.exists_prime_factorization_span_natCast_and_ideal`:
  $\mathfrak{p}$-adic order on $\mathcal{O}_K$ and joint prime ideal factorization of $(d)$ and
  $\mathfrak{a}$.
- `Papers.arxiv_2311_18515.idealPartitionSet`,
  `Papers.arxiv_2311_18515.idealPartitionRayEquiv`,
  `Papers.arxiv_2311_18515.tprod_sdiff_ideal_eq_tprod_idealPartitionSet`,
  `Papers.arxiv_2311_18515.partGenFun_sdiff_ideal_eq_partGenFunLe`,
  `Papers.arxiv_2311_18515.partCountSub_sdiff_ideal_eq_idealPartitionSet`:
  the ideal partition set $S$, base-$d$ ray bijection, and main ideal partition theorem.
- `Papers.arxiv_2311_18515.totallyPosNotDvd`,
  `Papers.arxiv_2311_18515.idealPartitionSet_span_eq`,
  `Papers.arxiv_2311_18515.euler_glaisher_totallyReal`,
  `Papers.arxiv_2311_18515.euler_totallyReal`:
  the Euler-Glaisher and Euler partition theorems over totally real number fields.
- `Papers.arxiv_2311_18515.QSqrt2`, `Papers.arxiv_2311_18515.mkIntSqrt2`,
  `Papers.arxiv_2311_18515.mkIntSqrt2_mem_totallyPosIntegers_iff`,
  `Papers.arxiv_2311_18515.idealPartitionSet_span_sqrt2_two`,
  `Papers.arxiv_2311_18515.partCount_six_add_two_sqrt2`,
  `Papers.arxiv_2311_18515.idealPartitionSet_span_three_sqrt2_six`,
  `Papers.arxiv_2311_18515.partCount_seven_add_four_sqrt2`:
  non-degenerate instantiation and explicit worked examples over $\mathbb{Q}(\sqrt{2})$.

## Source correspondence

- `main.tex` (Section 4, lines 176–255):
  - Prime ideal factorization and $\mathfrak{p}$-adic order (lines 179–180):
    `padicOrderIdeal`, `padicOrderIdeal_eq_iff`, `padicOrderIdeal_mul`,
    `exists_prime_factorization_span_natCast_and_ideal`.
  - Ideal partition theorem (Theorem 4.1, lines 181–204): `idealPartitionSet`,
    `idealPartitionRayEquiv`, `tprod_sdiff_ideal_eq_tprod_idealPartitionSet`,
    `partGenFun_sdiff_ideal_eq_partGenFunLe`, `partCountSub_sdiff_ideal_eq_idealPartitionSet`,
    `partCountSub_sdiff_ideal_eq_idealPartitionSet_of_ringOfIntegers`.
  - Example 1 on $\mathbb{Q}(\sqrt{2})$, $\mathfrak{a} = (\sqrt{2})$, $d = 2$, $\delta = 6 +
    2\sqrt{2}$ (lines 206–224): `isPrime_span_sqrt2`, `idealPartitionSet_span_sqrt2_two`,
    `partCount_six_add_two_sqrt2`, `partCountSub_sdiff_span_sqrt2_six_add_two_sqrt2`,
    `partCountSub_idealPartitionSet_span_sqrt2_six_add_two_sqrt2`.
  - Example 2 on $\mathbb{Q}(\sqrt{2})$, $\mathfrak{a} = (3\sqrt{2})$, $d = 6$ (lines 226–234):
    `isPrime_span_three_qsqrt2`, `span_three_sqrt2_eq_mul`,
    `idealPartitionSet_span_three_sqrt2_six`.
  - Corollary 4.2 (`\label{glg}`, lines 236–242): `totallyPosNotDvd`, `idealPartitionSet_span_eq`,
    `euler_glaisher_totallyReal`, `euler_totallyReal`, `euler_distinct_totallyReal`.
  - Example 3 on $\mathbb{Q}(\sqrt{2})$, $\delta = 7 + 4\sqrt{2}$ (lines 244–255):
    `partCount_seven_add_four_sqrt2`, `partCountSub_totallyPosNotDvd_two_seven_add_four_sqrt2`,
    `partCountSub_totallyPosIntegers_le_one_seven_add_four_sqrt2`.

## Formalization Notes

None.
-/

public section

open scoped NumberField Topology

namespace Papers.arxiv_2311_18515

/-! ### $\mathfrak{p}$-adic Order and Dedekind-Domain Ideal Factorization -/

/-- For an ideal $\mathfrak{p}$ of $\mathcal{O}_K$ and $\delta \in \mathcal{O}_K$, the
$\mathfrak{p}$-adic order $\nu_{\mathfrak{p}}(\delta)$ counting the multiplicity of $\mathfrak{p}$
in the factorization of the principal ideal $(\delta)$. -/
noncomputable def padicOrderIdeal {K : Type*} [Field K] [NumberField K]
    (𝔭 : Ideal (𝓞 K)) (δ : 𝓞 K) : ℕ :=
  (Associates.mk 𝔭).count (Associates.mk (Ideal.span {δ})).factors

theorem padicOrderIdeal_def {K : Type*} [Field K] [NumberField K]
    (𝔭 : Ideal (𝓞 K)) (δ : 𝓞 K) :
    padicOrderIdeal 𝔭 δ = (Associates.mk 𝔭).count (Associates.mk (Ideal.span {δ})).factors := by
  rw [padicOrderIdeal]

section PadicOrderAndFactorization

variable {K : Type*} [Field K] [NumberField K]

private lemma irreducible_associates_mk_of_isPrime {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥) : Irreducible (Associates.mk 𝔭) :=
  Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime h𝔭0 h𝔭).irreducible

omit [NumberField K] in
private lemma associates_mk_span_ne_zero {δ : 𝓞 K} (hδ : δ ≠ 0) :
    Associates.mk (Ideal.span {δ}) ≠ 0 := by
  rw [Associates.mk_ne_zero, Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  exact hδ

/-- For a nonzero prime ideal $\mathfrak{p}$ of $\mathcal{O}_K$ and nonzero $\delta \in
\mathcal{O}_K$, $n \le \nu_{\mathfrak{p}}(\delta)$ if and only if $\delta \in \mathfrak{p}^n$. -/
theorem le_padicOrderIdeal_iff {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    {δ : 𝓞 K} (hδ : δ ≠ 0) (n : ℕ) :
    n ≤ padicOrderIdeal 𝔭 δ ↔ δ ∈ 𝔭 ^ n := by
  rw [padicOrderIdeal_def, ← Associates.le_singleton_iff]
  simp only [← Associates.dvd_eq_le]
  exact (Associates.prime_pow_dvd_iff_le (associates_mk_span_ne_zero hδ)
    (irreducible_associates_mk_of_isPrime h𝔭 h𝔭0)).symm

/-- Exact characterization of the $\mathfrak{p}$-adic order on $\mathcal{O}_K \setminus \{0\}$:
$\nu_{\mathfrak{p}}(\delta) = k$ if and only if $\delta \in \mathfrak{p}^k$ and
$\delta \notin \mathfrak{p}^{k+1}$. -/
theorem padicOrderIdeal_eq_iff {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    {δ : 𝓞 K} (hδ : δ ≠ 0) (k : ℕ) :
    padicOrderIdeal 𝔭 δ = k ↔ δ ∈ 𝔭 ^ k ∧ δ ∉ 𝔭 ^ (k + 1) := by
  rw [← le_padicOrderIdeal_iff h𝔭 h𝔭0 hδ k, ← le_padicOrderIdeal_iff h𝔭 h𝔭0 hδ (k + 1)]
  omega

/-- Additivity of $\nu_{\mathfrak{p}}$ on nonzero elements of $\mathcal{O}_K$:
$\nu_{\mathfrak{p}}(\alpha \beta) = \nu_{\mathfrak{p}}(\alpha) + \nu_{\mathfrak{p}}(\beta)$. -/
theorem padicOrderIdeal_mul {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    {α β : 𝓞 K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    padicOrderIdeal 𝔭 (α * β) = padicOrderIdeal 𝔭 α + padicOrderIdeal 𝔭 β := by
  rw [padicOrderIdeal_def, padicOrderIdeal_def, padicOrderIdeal_def,
    ← Ideal.span_singleton_mul_span_singleton, ← Associates.mk_mul_mk,
    Associates.count_mul (associates_mk_span_ne_zero hα) (associates_mk_span_ne_zero hβ)
      (irreducible_associates_mk_of_isPrime h𝔭 h𝔭0)]

/-- Joint Dedekind-domain prime ideal factorization of $(d)$ and $\mathfrak{a}$: for any ideal
$\mathfrak{a}$ of $\mathcal{O}_K$ and positive integer $d \in \mathfrak{a}$, there exist a finite
set $P$ of nonzero prime ideals of $\mathcal{O}_K$ and exponent functions $e, e'$ with
$e'(\mathfrak{p}) \le e(\mathfrak{p})$ on $P$ such that $(d) = \prod_{\mathfrak{p} \in P}
\mathfrak{p}^{e(\mathfrak{p})}$ and $\mathfrak{a} = \prod_{\mathfrak{p} \in P}
\mathfrak{p}^{e'(\mathfrak{p})}$. -/
theorem exists_prime_factorization_span_natCast_and_ideal (𝔞 : Ideal (𝓞 K)) {d : ℕ}
    (hd : 0 < d) (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) :
    ∃ (P : Finset (Ideal (𝓞 K))) (e e' : Ideal (𝓞 K) → ℕ),
      (∀ 𝔭 ∈ P, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ e' 𝔭 ≤ e 𝔭) ∧
        Ideal.span {(d : 𝓞 K)} = ∏ 𝔭 ∈ P, 𝔭 ^ e 𝔭 ∧
        𝔞 = ∏ 𝔭 ∈ P, 𝔭 ^ e' 𝔭 := by
  classical
  have hd0 : (d : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let I : Ideal (𝓞 K) := Ideal.span {(d : 𝓞 K)}
  have hI0 : I ≠ 0 := by rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hd0
  have h𝔞_dvd_I : 𝔞 ∣ I :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd𝔞))
  have h𝔞0 : 𝔞 ≠ 0 := fun h0 ↦ hI0 (zero_dvd_iff.mp (h0 ▸ h𝔞_dvd_I))
  have hfI : (Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      v.maxPowDividing I).Finite := Ideal.hasFiniteMulSupport hI0
  have hf𝔞 : (Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      v.maxPowDividing 𝔞).Finite := Ideal.hasFiniteMulSupport h𝔞0
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := hfI.toFinset
  let P : Finset (Ideal (𝓞 K)) := S.image IsDedekindDomain.HeightOneSpectrum.asIdeal
  let e : Ideal (𝓞 K) → ℕ := fun 𝔭 ↦ (Associates.mk 𝔭).count (Associates.mk I).factors
  let e' : Ideal (𝓞 K) → ℕ := fun 𝔭 ↦ (Associates.mk 𝔭).count (Associates.mk 𝔞).factors
  have hinj : Function.Injective (IsDedekindDomain.HeightOneSpectrum.asIdeal (R := 𝓞 K)) :=
    fun _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h
  have hle_exp : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      e' v.asIdeal ≤ e v.asIdeal := fun v ↦ by
    have hv_irr : Irreducible (Associates.mk v.asIdeal) := v.associates_irreducible
    rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI0) hv_irr]
    exact dvd_trans
      ((Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h𝔞0) hv_irr).mpr le_rfl)
      (Associates.mk_dvd_mk.mpr h𝔞_dvd_I)
  have hsub : hf𝔞.toFinset ⊆ S := fun v hv ↦ by
    rw [hf𝔞.mem_toFinset, Function.mem_mulSupport] at hv
    rw [hfI.mem_toFinset, Function.mem_mulSupport]
    intro hvI; apply hv
    have he0 : e v.asIdeal = 0 := by
      by_contra hne
      have hdvd1 : v.asIdeal ∣ 1 := hvI ▸ dvd_pow_self v.asIdeal hne
      exact v.isPrime.ne_top
        (top_le_iff.mp (Ideal.one_eq_top (R := 𝓞 K) ▸ Ideal.dvd_iff_le.mp hdvd1))
    have he'0 : e' v.asIdeal = 0 := Nat.eq_zero_of_le_zero ((hle_exp v).trans_eq he0)
    change v.asIdeal ^ e' v.asIdeal = 1; rw [he'0, pow_zero]
  refine ⟨P, e, e', fun 𝔭 h𝔭 ↦ ?_, ?_, ?_⟩
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h𝔭; exact ⟨v.isPrime, v.ne_bot, hle_exp v⟩
  · calc I = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.maxPowDividing I :=
          (Ideal.finprod_heightOneSpectrum_factorization hI0).symm
      _ = ∏ v ∈ S, v.asIdeal ^ e v.asIdeal := finprod_eq_prod _ hfI
      _ = ∏ 𝔭 ∈ P, 𝔭 ^ e 𝔭 :=
        (Finset.prod_image (f := fun 𝔭 : Ideal (𝓞 K) ↦ 𝔭 ^ e 𝔭) fun _ _ _ _ h ↦ hinj h).symm
  · calc 𝔞 = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.maxPowDividing 𝔞 :=
          (Ideal.finprod_heightOneSpectrum_factorization h𝔞0).symm
      _ = ∏ v ∈ hf𝔞.toFinset, v.maxPowDividing 𝔞 := finprod_eq_prod _ hf𝔞
      _ = ∏ v ∈ S, v.asIdeal ^ e' v.asIdeal := Finset.prod_subset hsub fun v _ hvnot ↦ by
          rwa [hf𝔞.mem_toFinset, Function.mem_mulSupport, not_not] at hvnot
      _ = ∏ 𝔭 ∈ P, 𝔭 ^ e' 𝔭 :=
        (Finset.prod_image (f := fun 𝔭 : Ideal (𝓞 K) ↦ 𝔭 ^ e' 𝔭) fun _ _ _ _ h ↦ hinj h).symm

end PadicOrderAndFactorization

/-! ### Ideal Partition Set $S$ and the Main Ideal Partition Theorem -/

/-- The ideal partition set
$S = \mathcal{O}_K^+ \setminus \bigcup_{j=0}^\infty (\mathfrak{a}(d^j) \setminus (d^{j+1}))$
associated to an ideal $\mathfrak{a}$ of $\mathcal{O}_K$ and $d \in \mathbb{N}$. -/
def idealPartitionSet {K : Type*} [Field K] (𝔞 : Ideal (𝓞 K)) (d : ℕ) : Set (𝓞 K) :=
  totallyPosIntegers K \
    ⋃ j : ℕ, ((𝔞 * Ideal.span {((d : 𝓞 K) ^ j)}) : Set (𝓞 K)) \
      (Ideal.span {((d : 𝓞 K) ^ (j + 1))} : Set (𝓞 K))

theorem idealPartitionSet_def {K : Type*} [Field K] (𝔞 : Ideal (𝓞 K)) (d : ℕ) :
    idealPartitionSet 𝔞 d = totallyPosIntegers K \
      ⋃ j : ℕ, ((𝔞 * Ideal.span {((d : 𝓞 K) ^ j)}) : Set (𝓞 K)) \
        (Ideal.span {((d : 𝓞 K) ^ (j + 1))} : Set (𝓞 K)) := by
  rw [idealPartitionSet]

@[simp, grind =]
theorem mem_idealPartitionSet {K : Type*} [Field K] {𝔞 : Ideal (𝓞 K)} {d : ℕ} {δ : 𝓞 K} :
    δ ∈ idealPartitionSet 𝔞 d ↔ δ ∈ totallyPosIntegers K ∧
      ∀ j : ℕ, δ ∈ 𝔞 * Ideal.span {((d : 𝓞 K) ^ j)} →
        δ ∈ Ideal.span {((d : 𝓞 K) ^ (j + 1))} := by
  simp only [idealPartitionSet_def, Set.mem_sdiff, Set.mem_iUnion, SetLike.mem_coe, not_exists,
    not_and, Classical.not_not]

theorem idealPartitionSet_subset_totallyPosIntegers {K : Type*} [Field K]
    (𝔞 : Ideal (𝓞 K)) (d : ℕ) : idealPartitionSet 𝔞 d ⊆ totallyPosIntegers K := by
  rw [idealPartitionSet_def]; exact Set.sdiff_subset

section IdealPartitionTheorem

private lemma mem_ideal_mul_span_singleton {R : Type*} [CommRing R] (𝔞 : Ideal R) (c x : R) :
    x ∈ 𝔞 * Ideal.span {c} ↔ ∃ a ∈ 𝔞, a * c = x := by
  refine ⟨fun hx ↦ Submodule.mul_induction_on hx (fun r hr s hs ↦ ?_)
    (fun _ _ ⟨a₁, ha₁, hy⟩ ⟨a₂, ha₂, hz⟩ ↦ ⟨a₁ + a₂, 𝔞.add_mem ha₁ ha₂, by rw [add_mul, hy, hz]⟩),
    fun ⟨a, ha, hmul⟩ ↦ hmul ▸ Ideal.mul_mem_mul ha (Ideal.mem_span_singleton_self c)⟩
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hs
  exact ⟨r * t, 𝔞.mul_mem_right t hr, by ring⟩

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

omit [NumberField.IsTotallyReal K] in
private lemma mem_totallyPosIntegers_of_natCast_pow_mul {d k : ℕ} (hd : 0 < d) {γ : 𝓞 K}
    (h : ((d : 𝓞 K) ^ k) * γ ∈ totallyPosIntegers K) : γ ∈ totallyPosIntegers K := by
  rw [mem_totallyPosIntegers] at h ⊢
  have hdk_pos : 0 < d ^ k := pow_pos hd k
  have hdk_mem := mem_totallyPosIntegers.mp (natCast_mem_totallyPosIntegers (K := K) hdk_pos)
  have hdk_ne : (((d ^ k : ℕ) : 𝓞 K) : K) ≠ 0 := by
    have h1 : (((d ^ k : ℕ) : 𝓞 K) : K) = ((d ^ k : ℕ) : K) := by norm_cast
    rw [h1]; exact Nat.cast_ne_zero.mpr hdk_pos.ne'
  have hcast : ((((d : 𝓞 K) ^ k) * γ : 𝓞 K) : K) = (((d ^ k : ℕ) : 𝓞 K) : K) * (γ : K) := by
    push_cast; rfl
  rw [hcast] at h; rw [(mul_div_cancel_left₀ (γ : K) hdk_ne).symm]
  exact NumberField.isTotallyPositive_div h hdk_mem

omit [NumberField.IsTotallyReal K] in
private lemma pow_nsmul_mem_idealPartitionSet {𝔞 : Ideal (𝓞 K)} {d : ℕ} (hd2 : 2 ≤ d)
    {δ₀ : 𝓞 K} (hδ₀ : δ₀ ∈ totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) (k : ℕ) :
    (d ^ k) • δ₀ ∈ idealPartitionSet 𝔞 d := by
  obtain ⟨hpos, hnot⟩ := hδ₀; rw [SetLike.mem_coe] at hnot
  have hd0 : (d : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_idealPartitionSet]
  refine ⟨nsmul_mem_totallyPosIntegers (pow_pos (by omega) k) hpos, fun j hj ↦ ?_⟩
  obtain ⟨a, ha, heq⟩ := (mem_ideal_mul_span_singleton 𝔞 ((d : 𝓞 K) ^ j) ((d ^ k) • δ₀)).mp hj
  rw [nsmul_eq_mul, Nat.cast_pow] at heq
  rcases le_or_gt k j with hkj | hjk
  · exfalso; obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = k + m := ⟨j - k, by omega⟩
    have heq' : (d : 𝓞 K) ^ k * (a * (d : 𝓞 K) ^ m) = (d : 𝓞 K) ^ k * δ₀ := by
      calc (d : 𝓞 K) ^ k * (a * (d : 𝓞 K) ^ m) = a * (d : 𝓞 K) ^ (k + m) := by rw [pow_add]; ring
        _ = (d : 𝓞 K) ^ k * δ₀ := heq
    exact hnot ((mul_left_cancel₀ (pow_ne_zero k hd0) heq').symm ▸
      𝔞.mul_mem_right ((d : 𝓞 K) ^ m) ha)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (j + 1) + m := ⟨k - (j + 1), by omega⟩
    exact Ideal.mem_span_singleton.mpr
      ⟨(d : 𝓞 K) ^ m * δ₀, by rw [nsmul_eq_mul, Nat.cast_pow, pow_add, mul_assoc]⟩

omit [NumberField.IsTotallyReal K] in
private lemma idealPartitionRay_injective {𝔞 : Ideal (𝓞 K)} {d : ℕ} (hd2 : 2 ≤ d)
    (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) :
    Function.Injective (fun p : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) × ℕ ↦
      (⟨(d ^ p.2) • (p.1 : 𝓞 K), pow_nsmul_mem_idealPartitionSet hd2 p.1.2 p.2⟩ :
        ↑(idealPartitionSet 𝔞 d))) := by
  rintro ⟨⟨δ₁, h₁pos, h₁not⟩, k₁⟩ ⟨⟨δ₂, h₂pos, h₂not⟩, k₂⟩ h
  rw [SetLike.mem_coe] at h₁not h₂not
  have heq : ((d : 𝓞 K) ^ k₁) * δ₁ = ((d : 𝓞 K) ^ k₂) * δ₂ := by
    simpa only [nsmul_eq_mul, Nat.cast_pow] using congrArg Subtype.val h
  have hd0 : (d : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_eq : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso; obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₂ = k₁ + 1 + m := ⟨k₂ - (k₁ + 1), by omega⟩
      have heq' : (d : 𝓞 K) ^ k₁ * δ₁ =
          (d : 𝓞 K) ^ k₁ * ((d : 𝓞 K) * ((d : 𝓞 K) ^ m * δ₂)) := by
        calc (d : 𝓞 K) ^ k₁ * δ₁ = (d : 𝓞 K) ^ (k₁ + 1 + m) * δ₂ := heq
          _ = (d : 𝓞 K) ^ k₁ * ((d : 𝓞 K) * ((d : 𝓞 K) ^ m * δ₂)) := by
            rw [pow_add, pow_add, pow_one]; ring
      exact h₁not ((mul_left_cancel₀ (pow_ne_zero k₁ hd0) heq') ▸ 𝔞.mul_mem_right _ hd𝔞)
    · rfl
    · exfalso; obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₁ = k₂ + 1 + m := ⟨k₁ - (k₂ + 1), by omega⟩
      have heq' : (d : 𝓞 K) ^ k₂ * ((d : 𝓞 K) * ((d : 𝓞 K) ^ m * δ₁)) =
          (d : 𝓞 K) ^ k₂ * δ₂ := by
        calc (d : 𝓞 K) ^ k₂ * ((d : 𝓞 K) * ((d : 𝓞 K) ^ m * δ₁)) =
            (d : 𝓞 K) ^ (k₂ + 1 + m) * δ₁ := by rw [pow_add, pow_add, pow_one]; ring
          _ = (d : 𝓞 K) ^ k₂ * δ₂ := heq
      exact h₂not ((mul_left_cancel₀ (pow_ne_zero k₂ hd0) heq').symm ▸ 𝔞.mul_mem_right _ hd𝔞)
  subst hk_eq; exact Prod.ext (Subtype.ext (mul_left_cancel₀ (pow_ne_zero k₁ hd0) heq)) rfl

private lemma idealPartitionRay_surjective {𝔞 : Ideal (𝓞 K)} {d : ℕ} (hd2 : 2 ≤ d) :
    Function.Surjective (fun p : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) × ℕ ↦
      (⟨(d ^ p.2) • (p.1 : 𝓞 K), pow_nsmul_mem_idealPartitionSet hd2 p.1.2 p.2⟩ :
        ↑(idealPartitionSet 𝔞 d))) := by
  classical
  rintro ⟨δ, hδS⟩; obtain ⟨hδpos, hδcond⟩ := mem_idealPartitionSet.mp hδS
  have hex_not_dvd : ∃ k : ℕ, ¬ ((d : 𝓞 K) ^ (k + 1)) ∣ δ := by
    let N : ℕ := (Algebra.trace ℤ (𝓞 K) δ).natAbs
    refine ⟨N, fun ⟨γ, hγ⟩ ↦ ?_⟩
    have hγtr := one_le_trace_int_of_mem_totallyPosIntegers
      (mem_totallyPosIntegers_of_natCast_pow_mul (by omega) (hγ ▸ hδpos))
    have hδtr_eq : Algebra.trace ℤ (𝓞 K) δ = (d ^ (N + 1) : ℤ) * Algebra.trace ℤ (𝓞 K) γ := by
      have hnsmul : δ = (d ^ (N + 1)) • γ := by rw [nsmul_eq_mul, Nat.cast_pow]; exact hγ
      rw [hnsmul, ← natCast_zsmul, map_zsmul, smul_eq_mul]; push_cast; rfl
    have h1 : (N + 1 : ℤ) < (d ^ (N + 1) : ℤ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2))
        (Nat.pow_le_pow_left hd2 (N + 1))
    have h2 : (d ^ (N + 1) : ℤ) ≤ Algebra.trace ℤ (𝓞 K) δ := by rw [hδtr_eq]; nlinarith
    omega
  let k : ℕ := Nat.find hex_not_dvd
  have hnot_succ : ¬ ((d : 𝓞 K) ^ (k + 1)) ∣ δ := Nat.find_spec hex_not_dvd
  have hdvd_k : ((d : 𝓞 K) ^ k) ∣ δ := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero]; exact one_dvd δ
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hnn := Nat.find_min hex_not_dvd (by omega : m < k); rw [not_not] at hnn; rwa [hm]
  obtain ⟨δ₀, hδ₀_eq⟩ := hdvd_k
  have hδ₀_pos := mem_totallyPosIntegers_of_natCast_pow_mul (by omega) (hδ₀_eq ▸ hδpos)
  have hδ₀_not : δ₀ ∉ 𝔞 := fun hmem ↦ hnot_succ (Ideal.mem_span_singleton.mp (hδcond k
    ((mem_ideal_mul_span_singleton 𝔞 ((d : 𝓞 K) ^ k) δ).mpr
      ⟨δ₀, hmem, by rw [mul_comm, ← hδ₀_eq]⟩)))
  refine ⟨(⟨δ₀, hδ₀_pos, hδ₀_not⟩, k), Subtype.ext ?_⟩
  change (d ^ k) • δ₀ = δ; rw [nsmul_eq_mul, Nat.cast_pow, ← hδ₀_eq]

/-- Base-$d$ ray bijection $(\mathcal{O}_K^+ \setminus \mathfrak{a}) \times \mathbb{N} \simeq S$
sending $(\delta_0, k) \mapsto d^k \delta_0$ for $d \ge 2$ with $d \in \mathfrak{a}$. -/
noncomputable def idealPartitionRayEquiv (𝔞 : Ideal (𝓞 K)) {d : ℕ} (hd2 : 2 ≤ d)
    (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) :
    ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) × ℕ ≃ ↑(idealPartitionSet 𝔞 d) :=
  Equiv.ofBijective
    (fun p ↦ ⟨(d ^ p.2) • (p.1 : 𝓞 K), pow_nsmul_mem_idealPartitionSet hd2 p.1.2 p.2⟩)
    ⟨idealPartitionRay_injective hd2 hd𝔞, idealPartitionRay_surjective hd2⟩

@[simp]
theorem coe_idealPartitionRayEquiv (𝔞 : Ideal (𝓞 K)) {d : ℕ} (hd2 : 2 ≤ d)
    (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) (p : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) × ℕ) :
    (idealPartitionRayEquiv 𝔞 hd2 hd𝔞 p : 𝓞 K) = (d ^ p.2) • (p.1 : 𝓞 K) := by
  rw [idealPartitionRayEquiv]
  rfl

private lemma finite_ray_geomSum_coeff_ne (𝔞 : Ideal (𝓞 K)) {d : ℕ} (hd2 : 2 ≤ d) (γ : 𝓞 K) :
    {p : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) × ℕ |
      (∑ i ∈ Finset.range d, qPow (K := K) (i • ((d ^ p.2) • (p.1 : 𝓞 K)))).coeff γ ≠
        (1 : FormalQSum K).coeff γ}.Finite := by
  classical
  by_cases hγ0 : γ = 0
  · subst hγ0
    refine Set.finite_empty.subset fun p hp ↦ ?_
    rw [Set.mem_ofPred_eq, FormalQSum.sum_coeff, FormalQSum.one_coeff_zero] at hp
    refine hp ((Finset.sum_eq_single 0 (fun i _ hi ↦ ?_)
      (fun h0 ↦ (h0 (Finset.mem_range.mpr (by omega))).elim)).trans (by simp))
    rw [← mul_nsmul']
    have hpos : (i * d ^ p.2) • (p.1 : 𝓞 K) ∈ totallyPosIntegers K :=
      nsmul_mem_totallyPosIntegers (Nat.mul_pos (Nat.pos_of_ne_zero hi) (pow_pos (by omega) p.2))
        p.1.2.1
    exact coeff_qPow_of_ne (ne_zero_of_mem_totallyPosIntegers hpos).symm
  · let T : Set (𝓞 K) :=
      {α : 𝓞 K | α ∈ totallyPosIntegers K ∧
        (Algebra.trace ℚ K (α : K) : ℝ) ≤ (Algebra.trace ℤ (𝓞 K) γ : ℝ)}
    have hT : T.Finite := finite_totallyPosIntegers_trace_le (Algebra.trace ℤ (𝓞 K) γ : ℝ)
    have hsub1 : (Subtype.val ⁻¹' T :
        Set ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K)))).Finite :=
      hT.preimage fun _ _ _ _ h ↦ Subtype.ext h
    refine (hsub1.prod (Set.finite_Iio ((Algebra.trace ℤ (𝓞 K) γ).natAbs + 1))).subset ?_
    rintro ⟨δ₀, k⟩ hp
    rw [Set.mem_ofPred_eq, FormalQSum.sum_coeff, FormalQSum.one_coeff_of_ne_zero hγ0] at hp
    obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have hi0 : i ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, qPow_zero] at hi_ne
      exact hi_ne (FormalQSum.one_coeff_of_ne_zero hγ0)
    have heq : γ = i • ((d ^ k) • (δ₀ : 𝓞 K)) := by
      by_contra hne; exact hi_ne (coeff_qPow_of_ne hne)
    rw [← mul_nsmul'] at heq
    have hδ₀_tr : 1 ≤ Algebra.trace ℤ (𝓞 K) (δ₀ : 𝓞 K) :=
      one_le_trace_int_of_mem_totallyPosIntegers δ₀.2.1
    have hγ_tr : Algebra.trace ℤ (𝓞 K) γ =
        ((i * d ^ k : ℕ) : ℤ) * Algebra.trace ℤ (𝓞 K) (δ₀ : 𝓞 K) := by
      rw [heq, ← natCast_zsmul, map_zsmul, smul_eq_mul]
    have hm_pos : 1 ≤ i * d ^ k :=
      Nat.succ_le_iff.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hi0) (pow_pos (by omega) k))
    have hkle : k < i * d ^ k := lt_of_lt_of_le
      (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) (Nat.pow_le_pow_left hd2 k))
      (Nat.le_mul_of_pos_left (d ^ k) (Nat.pos_of_ne_zero hi0))
    refine ⟨⟨δ₀.2.1, ?_⟩, ?_⟩
    · rw [trace_rat_eq_trace_int_real]
      apply Int.cast_le.mpr
      rw [hγ_tr]
      have hm_int : (1 : ℤ) ≤ ((i * d ^ k : ℕ) : ℤ) := by exact_mod_cast hm_pos
      nlinarith
    · rw [Set.mem_Iio]
      have h1 : ((i * d ^ k : ℕ) : ℤ) ≤ Algebra.trace ℤ (𝓞 K) γ := by rw [hγ_tr]; nlinarith
      omega

/-- Infinite-product identity for ideal-restricted partitions: for any ideal $\mathfrak{a}$ of
$\mathcal{O}_K$ and positive integer $d \in \mathfrak{a}$,
$$\prod_{\delta \in \mathcal{O}_K^+ \setminus \mathfrak{a}} \frac{1}{1 - q^\delta} =
\prod_{\delta \in S} \sum_{i=0}^{d-1} q^{i\delta}$$
in `FormalQSum K`, where $S = \mathrm{idealPartitionSet}\,\mathfrak{a}\,d$. -/
theorem tprod_sdiff_ideal_eq_tprod_idealPartitionSet (𝔞 : Ideal (𝓞 K)) {d : ℕ} (hd : 0 < d)
    (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) :
    (∏' δ : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))),
        ((1 : FormalQSum K) / (1 - qPow (K := K) (δ : 𝓞 K)))) =
      ∏' δ : ↑(idealPartitionSet 𝔞 d),
        ∑ i ∈ Finset.range d, qPow (K := K) (i • (δ : 𝓞 K)) := by
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hd) with h1 | hd2
  · subst h1
    have h1mem : (1 : 𝓞 K) ∈ 𝔞 := by simpa using hd𝔞
    have hempty : IsEmpty ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) :=
      ⟨fun ⟨δ, _, hnot⟩ ↦ hnot (mul_one δ ▸ 𝔞.mul_mem_left δ h1mem)⟩
    rw [tprod_empty]
    symm
    exact (tprod_congr fun _ ↦ by simp).trans tprod_one
  · symm
    calc
      (∏' δ : ↑(idealPartitionSet 𝔞 d), ∑ i ∈ Finset.range d, qPow (K := K) (i • (δ : 𝓞 K))) =
          ∏' p : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) × ℕ,
            ∑ i ∈ Finset.range d, qPow (K := K) (i • (idealPartitionRayEquiv 𝔞 hd2 hd𝔞 p : 𝓞 K)) :=
        (tprod_equiv (idealPartitionRayEquiv 𝔞 hd2 hd𝔞)
          (fun δ : ↑(idealPartitionSet 𝔞 d) ↦
            ∑ i ∈ Finset.range d, qPow (K := K) (i • (δ : 𝓞 K)))).symm
      _ = ∏' p : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) × ℕ,
            ∑ i ∈ Finset.range d, qPow (K := K) (i • ((d ^ p.2) • (p.1 : 𝓞 K))) :=
        tprod_congr fun p ↦ by rw [coe_idealPartitionRayEquiv]
      _ = ∏' δ₀ : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))),
            ∏' k : ℕ, ∑ i ∈ Finset.range d, qPow (K := K) (i • ((d ^ k) • (δ₀ : 𝓞 K))) :=
        tprod_prod_of_finite_coeff_ne _ (finite_ray_geomSum_coeff_ne 𝔞 hd2)
      _ = ∏' δ₀ : ↑(totallyPosIntegers K \ (𝔞 : Set (𝓞 K))),
            ((1 : FormalQSum K) / (1 - qPow (K := K) (δ₀ : 𝓞 K))) :=
        tprod_congr fun δ₀ ↦ tprod_geomSum_pow_mul hd2 δ₀.2.1

/-- Generating-function identity for ideal-restricted partitions: for any ideal $\mathfrak{a}$ of
$\mathcal{O}_K$ and positive integer $d \in \mathfrak{a}$,
`partGenFun K (totallyPosIntegers K \ 𝔞) = partGenFunLe K (idealPartitionSet 𝔞 d) (d - 1)`. -/
theorem partGenFun_sdiff_ideal_eq_partGenFunLe (𝔞 : Ideal (𝓞 K)) {d : ℕ} (hd : 0 < d)
    (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) :
    partGenFun K (totallyPosIntegers K \ (𝔞 : Set (𝓞 K))) =
      partGenFunLe K (idealPartitionSet 𝔞 d) (d - 1) := by
  rw [partGenFun_eq_tprod Set.sdiff_subset,
    partGenFunLe_eq_tprod_geomSum (idealPartitionSet_subset_totallyPosIntegers 𝔞 d) (d - 1),
    Nat.sub_add_cancel hd]
  exact tprod_sdiff_ideal_eq_tprod_idealPartitionSet 𝔞 hd hd𝔞

private lemma summable_totallyPosIntegers_smul_qPow (c : ↑(totallyPosIntegers K) → ℝ) :
    Summable (fun α : ↑(totallyPosIntegers K) ↦ c α • qPow (K := K) (α : 𝓞 K)) := by
  classical
  refine summable_iff_forall_coeff.mpr fun γ ↦ ?_
  by_cases hγ : γ ∈ totallyPosIntegers K
  · refine summable_of_ne_finset_zero (s := {⟨γ, hγ⟩}) fun α hα ↦ ?_
    rw [Finset.mem_singleton] at hα
    rw [FormalQSum.smul_coeff, coeff_qPow_of_ne (fun heq ↦ hα (Subtype.ext heq.symm)), mul_zero]
  · refine summable_of_ne_finset_zero (s := ∅) fun α _ ↦ ?_
    rw [FormalQSum.smul_coeff,
      coeff_qPow_of_ne (fun heq ↦ hγ (by rw [heq]; exact α.2)), mul_zero]

private lemma coeff_tsum_totallyPosIntegers_smul_qPow (c : ↑(totallyPosIntegers K) → ℝ)
    {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    (∑' α : ↑(totallyPosIntegers K), c α • qPow (K := K) (α : 𝓞 K)).coeff δ = c ⟨δ, hδ⟩ := by
  rw [coeff_tsum (summable_totallyPosIntegers_smul_qPow c) δ, tsum_eq_single ⟨δ, hδ⟩]
  · rw [FormalQSum.smul_coeff, coeff_qPow_self (subset_totallyPosOrZero hδ), mul_one]
  · intro α hα
    rw [FormalQSum.smul_coeff, coeff_qPow_of_ne (fun heq ↦ hα (Subtype.ext heq.symm)), mul_zero]

private lemma eq_one_add_tsum_totallyPosIntegers_of_coeff (F : FormalQSum K) (p : 𝓞 K → ℕ)
    (hp0 : p 0 = 1) (hcoeff : ∀ γ : 𝓞 K, F.coeff γ = (p γ : ℝ)) :
    F = 1 + ∑' α : ↑(totallyPosIntegers K),
      (p (α : 𝓞 K) : ℝ) • qPow (K := K) (α : 𝓞 K) := by
  refine FormalQSum.ext_coeff fun γ ↦ ?_
  rw [hcoeff, FormalQSum.add_coeff]
  by_cases hγ0 : γ = 0
  · subst hγ0
    rw [hp0, Nat.cast_one, FormalQSum.one_coeff_zero,
      coeff_tsum (summable_totallyPosIntegers_smul_qPow _) 0]
    have h0 : (∑' α : ↑(totallyPosIntegers K),
        ((p (α : 𝓞 K) : ℝ) • qPow (K := K) (α : 𝓞 K)).coeff 0) = 0 :=
      (tsum_congr fun α ↦ by
        rw [FormalQSum.smul_coeff,
          coeff_qPow_of_ne (ne_zero_of_mem_totallyPosIntegers α.2).symm, mul_zero]).trans tsum_zero
    rw [h0, add_zero]
  · rw [FormalQSum.one_coeff_of_ne_zero hγ0, zero_add]
    by_cases hγ : γ ∈ totallyPosIntegers K
    · rw [coeff_tsum_totallyPosIntegers_smul_qPow _ hγ]
    · have hnot : γ ∉ totallyPosOrZero K := fun hm ↦ (mem_totallyPosOrZero.mp hm).elim hγ0 hγ
      have hp_zero : (p γ : ℝ) = 0 := by
        rw [← hcoeff]; exact FormalQSum.coeff_eq_zero_of_notMem hnot
      rw [hp_zero, FormalQSum.coeff_eq_zero_of_notMem hnot]

/-- Generating-sum equality over $\mathcal{O}_K^+$: for any ideal $\mathfrak{a}$ of
$\mathcal{O}_K$ and positive integer $d \in \mathfrak{a}$,
$$\sum_{\delta \in \mathcal{O}_K^+} p(''\mathcal{O}_K^+ \setminus \mathfrak{a}'', \delta) q^\delta =
\sum_{\delta \in \mathcal{O}_K^+} p(''S''(\le d - 1), \delta) q^\delta.$$ -/
theorem tsum_totallyPosIntegers_sdiff_ideal_eq (𝔞 : Ideal (𝓞 K)) {d : ℕ} (hd : 0 < d)
    (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) :
    (∑' δ : ↑(totallyPosIntegers K),
        (partCountSub (partsIn (totallyPosIntegers K \ (𝔞 : Set (𝓞 K)))) (δ : 𝓞 K) : ℝ) •
          qPow (K := K) (δ : 𝓞 K)) =
      ∑' δ : ↑(totallyPosIntegers K),
        (partCountSub (partsInCountLe (idealPartitionSet 𝔞 d) (d - 1)) (δ : 𝓞 K) : ℝ) •
          qPow (K := K) (δ : 𝓞 K) := by
  have hgen := partGenFun_sdiff_ideal_eq_partGenFunLe 𝔞 hd hd𝔞
  rw [eq_one_add_tsum_totallyPosIntegers_of_coeff _ _ (partCountSub_partsIn_zero _)
      (partGenFun_coeff _),
    eq_one_add_tsum_totallyPosIntegers_of_coeff _ _ (partCountSub_partsInCountLe_zero _ _)
      (partGenFunLe_coeff _ _)] at hgen
  exact add_left_cancel hgen

/-- **Main Ideal Partition Theorem**: for every ideal $\mathfrak{a}$ of $\mathcal{O}_K$, every
positive integer $d \in \mathfrak{a}$, and every $\delta \in \mathcal{O}_K^+$, the number of
partitions of $\delta$ with parts in $\mathcal{O}_K^+ \setminus \mathfrak{a}$ equals the number of
partitions of $\delta$ with parts in $S = \mathrm{idealPartitionSet}\,\mathfrak{a}\,d$ in which
each part appears at most $d - 1$ times. -/
theorem partCountSub_sdiff_ideal_eq_idealPartitionSet (𝔞 : Ideal (𝓞 K)) {δ : 𝓞 K}
    (hδ : δ ∈ totallyPosIntegers K) {d : ℕ} (hd : 0 < d) (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) :
    partCountSub (partsIn (totallyPosIntegers K \ (𝔞 : Set (𝓞 K)))) δ =
      partCountSub (partsInCountLe (idealPartitionSet 𝔞 d) (d - 1)) δ := by
  have hc := congrArg (fun f : FormalQSum K ↦ f.coeff δ)
    (tsum_totallyPosIntegers_sdiff_ideal_eq 𝔞 hd hd𝔞)
  rw [coeff_tsum_totallyPosIntegers_smul_qPow _ hδ,
    coeff_tsum_totallyPosIntegers_smul_qPow _ hδ] at hc
  exact Nat.cast_injective hc

/-- Unrestricted-exponent form of `partCountSub_sdiff_ideal_eq_idealPartitionSet` holding for all
$\delta \in \mathcal{O}_K$. -/
theorem partCountSub_sdiff_ideal_eq_idealPartitionSet_of_ringOfIntegers (𝔞 : Ideal (𝓞 K))
    {d : ℕ} (hd : 0 < d) (hd𝔞 : (d : 𝓞 K) ∈ 𝔞) (δ : 𝓞 K) :
    partCountSub (partsIn (totallyPosIntegers K \ (𝔞 : Set (𝓞 K)))) δ =
      partCountSub (partsInCountLe (idealPartitionSet 𝔞 d) (d - 1)) δ := by
  have hc := congrArg (fun f : FormalQSum K ↦ f.coeff δ)
    (partGenFun_sdiff_ideal_eq_partGenFunLe 𝔞 hd hd𝔞)
  rw [partGenFun_coeff, partGenFunLe_coeff] at hc
  exact Nat.cast_injective hc

end IdealPartitionTheorem

/-! ### The Euler-Glaisher Theorem over Totally Real Number Fields -/

/-- The subset $\mathcal{O}_{K,d}^+$ of totally positive algebraic integers of $K$ not divisible
by $d$ in $\mathcal{O}_K$. -/
def totallyPosNotDvd (K : Type*) [Field K] (d : ℕ) : Set (𝓞 K) :=
  {δ ∈ totallyPosIntegers K | ¬ (d : 𝓞 K) ∣ δ}

theorem totallyPosNotDvd_def (K : Type*) [Field K] (d : ℕ) :
    totallyPosNotDvd K d = {δ ∈ totallyPosIntegers K | ¬ (d : 𝓞 K) ∣ δ} := by
  rw [totallyPosNotDvd]

@[simp, grind =]
theorem mem_totallyPosNotDvd {K : Type*} [Field K] {d : ℕ} {δ : 𝓞 K} :
    δ ∈ totallyPosNotDvd K d ↔ δ ∈ totallyPosIntegers K ∧ ¬ (d : 𝓞 K) ∣ δ := by
  rw [totallyPosNotDvd_def]; rfl

theorem totallyPosNotDvd_eq_sdiff_span {K : Type*} [Field K] (d : ℕ) :
    totallyPosNotDvd K d = totallyPosIntegers K \ (Ideal.span {(d : 𝓞 K)} : Set (𝓞 K)) := by
  ext δ; rw [mem_totallyPosNotDvd, Set.mem_sdiff, SetLike.mem_coe, Ideal.mem_span_singleton]

/-- When $\mathfrak{a} = (d)$ is the principal ideal generated by $d$, every difference
$(d)(d^j) \setminus (d^{j+1}) = (d^{j+1}) \setminus (d^{j+1})$ is empty, so
`idealPartitionSet (Ideal.span {(d : 𝓞 K)}) d = totallyPosIntegers K`. -/
@[simp]
theorem idealPartitionSet_span_eq {K : Type*} [Field K] (d : ℕ) :
    idealPartitionSet (Ideal.span {(d : 𝓞 K)}) d = totallyPosIntegers K := by
  ext δ; rw [mem_idealPartitionSet, and_iff_left_iff_imp]; intro _ j hj
  rwa [Ideal.span_singleton_mul_span_singleton, ← pow_succ'] at hj

section EulerGlaisherTotallyReal

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- **The Euler-Glaisher Theorem over Totally Real Number Fields**: for every
$\delta \in \mathcal{O}_K^+$ and positive integer $d$, the number of partitions of $\delta$ into
totally positive algebraic integers not divisible by $d$ equals the number of partitions of
$\delta$ into totally positive algebraic integers in which each part appears at most $d - 1$
times. -/
theorem euler_glaisher_totallyReal {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) {d : ℕ}
    (hd : 0 < d) :
    partCountSub (partsIn (totallyPosNotDvd K d)) δ =
      partCountSub (partsInCountLe (totallyPosIntegers K) (d - 1)) δ := by
  rw [totallyPosNotDvd_eq_sdiff_span]; conv_rhs => rw [← idealPartitionSet_span_eq d]
  exact partCountSub_sdiff_ideal_eq_idealPartitionSet (Ideal.span {(d : 𝓞 K)}) hδ hd
    (Ideal.mem_span_singleton_self (d : 𝓞 K))

/-- Unrestricted-exponent form of `euler_glaisher_totallyReal` holding for all
$\delta \in \mathcal{O}_K$. -/
theorem euler_glaisher_totallyReal_of_ringOfIntegers {d : ℕ} (hd : 0 < d) (δ : 𝓞 K) :
    partCountSub (partsIn (totallyPosNotDvd K d)) δ =
      partCountSub (partsInCountLe (totallyPosIntegers K) (d - 1)) δ := by
  rw [totallyPosNotDvd_eq_sdiff_span]; conv_rhs => rw [← idealPartitionSet_span_eq d]
  exact partCountSub_sdiff_ideal_eq_idealPartitionSet_of_ringOfIntegers (Ideal.span {(d : 𝓞 K)})
    hd (Ideal.mem_span_singleton_self (d : 𝓞 K)) δ

/-- **Euler's Partition Theorem over Totally Real Number Fields** ($d = 2$ specialization): for
every $\delta \in \mathcal{O}_K^+$, the number of partitions of $\delta$ into totally positive
algebraic integers not divisible by $2$ equals the number of partitions of $\delta$ into totally
positive algebraic integers with multiplicity at most $1$. -/
theorem euler_totallyReal {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    partCountSub (partsIn (totallyPosNotDvd K 2)) δ =
      partCountSub (partsInCountLe (totallyPosIntegers K) 1) δ := by
  exact euler_glaisher_totallyReal hδ (by norm_num)

/-- Distinct-parts (`Multiset.Nodup`) formulation of Euler's partition theorem over a totally real
number field $K$. -/
theorem euler_distinct_totallyReal {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    partCountSub (partsIn (totallyPosNotDvd K 2)) δ =
      partCountSub {μ : Partition K | μ.parts.Nodup} δ := by
  rw [euler_totallyReal hδ]; refine partCountSub_congr fun μ _ ↦ ?_; classical
  rw [mem_partsInCountLe, Set.mem_ofPred_eq, Multiset.nodup_iff_count_le_one]
  refine ⟨fun ⟨_, hle⟩ a ↦ ?_, fun h ↦ ⟨μ.parts_totallyPos, fun a _ ↦ ?_⟩⟩
  · by_cases ha : a ∈ μ.parts
    · simpa only [partMult_eq_count] using hle a ha
    · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le 1
  · rw [partMult_eq_count]; exact h a

end EulerGlaisherTotallyReal

/-! ### Non-degenerate Instantiation and Worked Examples over $\mathbb{Q}(\sqrt{2})$ -/

/-- The real quadratic number field $\mathbb{Q}(\sqrt{2})$, modeled as `QuadraticAlgebra ℚ 2 0`. -/
abbrev QSqrt2 : Type := QuadraticAlgebra ℚ 2 0

private lemma int_two_not_isSquare : ¬ IsSquare (2 : ℤ) := by
  rintro ⟨k, hk⟩; rcases le_or_gt k (-2) with h1 | h1
  · nlinarith
  · rcases le_or_gt 2 k with h2 | h2
    · nlinarith
    · interval_cases k <;> omega

instance instFactNotIsSquareTwoInt : Fact (¬ IsSquare (2 : ℤ)) := ⟨int_two_not_isSquare⟩

private lemma forall_rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 + 0 * r := by
  rw [zero_mul, add_zero, sq]; intro h
  exact int_two_not_isSquare (Rat.isSquare_intCast_iff.mp ⟨r, by simpa using h.symm⟩)

instance instFactForallRatSqNeTwo : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) := ⟨forall_rat_sq_ne_two⟩

instance instIsTotallyRealQSqrt2 : NumberField.IsTotallyReal QSqrt2 :=
  NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := 2))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := 2)) (by norm_num)

private lemma squarefree_two_int : Squarefree (2 : ℤ) := Int.prime_two.squarefree
private lemma two_mod_four_ne_one : (2 : ℤ) % 4 ≠ 1 := by decide

/-- Canonical $\mathbb{Z}$-algebra isomorphism $\mathcal{O}_{\mathbb{Q}(\sqrt{2})} \simeq
\mathbb{Z}[\sqrt{2}]$. -/
noncomputable def intSqrt2Equiv : 𝓞 QSqrt2 ≃ₐ[ℤ] QuadraticAlgebra ℤ 2 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv (d := 2) squarefree_two_int two_mod_four_ne_one

/-- Constructor for $a + b\sqrt{2} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2})}$. -/
noncomputable def mkIntSqrt2 (a b : ℤ) : 𝓞 QSqrt2 := intSqrt2Equiv.symm ⟨a, b⟩

theorem mkIntSqrt2_def (a b : ℤ) : mkIntSqrt2 a b = intSqrt2Equiv.symm ⟨a, b⟩ := by rw [mkIntSqrt2]

@[simp] theorem intSqrt2Equiv_mkIntSqrt2 (a b : ℤ) : intSqrt2Equiv (mkIntSqrt2 a b) = ⟨a, b⟩ := by
  rw [mkIntSqrt2_def, intSqrt2Equiv.apply_symm_apply]

@[simp] theorem mkIntSqrt2_inj {a₁ b₁ a₂ b₂ : ℤ} :
    mkIntSqrt2 a₁ b₁ = mkIntSqrt2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have h' := congrArg intSqrt2Equiv h
  rwa [intSqrt2Equiv_mkIntSqrt2, intSqrt2Equiv_mkIntSqrt2, QuadraticAlgebra.mk.injEq] at h'

theorem mkIntSqrt2_surjective (δ : 𝓞 QSqrt2) :
    mkIntSqrt2 (intSqrt2Equiv δ).re (intSqrt2Equiv δ).im = δ := by
  rw [mkIntSqrt2_def]; exact intSqrt2Equiv.symm_apply_apply δ

@[simp] theorem coe_mkIntSqrt2 (a b : ℤ) : (mkIntSqrt2 a b : QSqrt2) = ⟨(a : ℚ), (b : ℚ)⟩ := by
  rw [mkIntSqrt2_def, intSqrt2Equiv]
  exact QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe
    squarefree_two_int two_mod_four_ne_one ⟨a, b⟩

@[simp] theorem mkIntSqrt2_zero_zero : mkIntSqrt2 0 0 = 0 := by
  rw [mkIntSqrt2_def]; exact map_zero intSqrt2Equiv.symm

@[simp] theorem mkIntSqrt2_one_zero : mkIntSqrt2 1 0 = 1 := by
  rw [mkIntSqrt2_def]; exact map_one intSqrt2Equiv.symm

theorem mkIntSqrt2_intCast (z : ℤ) : mkIntSqrt2 z 0 = (z : 𝓞 QSqrt2) := by
  have hz : (⟨z, 0⟩ : QuadraticAlgebra ℤ 2 0) = (z : QuadraticAlgebra ℤ 2 0) := by ext <;> simp
  rw [mkIntSqrt2_def, hz, map_intCast]

theorem mkIntSqrt2_natCast (n : ℕ) : mkIntSqrt2 (n : ℤ) 0 = (n : 𝓞 QSqrt2) := by
  simpa using mkIntSqrt2_intCast (n : ℤ)

theorem mkIntSqrt2_add (a₁ b₁ a₂ b₂ : ℤ) :
    mkIntSqrt2 a₁ b₁ + mkIntSqrt2 a₂ b₂ = mkIntSqrt2 (a₁ + a₂) (b₁ + b₂) := by
  rw [mkIntSqrt2_def, mkIntSqrt2_def, ← map_add, mkIntSqrt2_def]; rfl

theorem mkIntSqrt2_mul (a₁ b₁ a₂ b₂ : ℤ) :
    mkIntSqrt2 a₁ b₁ * mkIntSqrt2 a₂ b₂ =
      mkIntSqrt2 (a₁ * a₂ + 2 * b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  rw [mkIntSqrt2_def, mkIntSqrt2_def, ← map_mul, mkIntSqrt2_def]; congr 1; ext <;> simp

theorem norm_mkIntSqrt2 (a b : ℤ) : Algebra.norm ℤ (mkIntSqrt2 a b) = a ^ 2 - 2 * b ^ 2 := by
  rw [mkIntSqrt2_def, intSqrt2Equiv]
  exact QuadraticAlgebra.norm_ringOfIntegersEquiv_symm squarefree_two_int two_mod_four_ne_one ⟨a, b⟩

theorem trace_mkIntSqrt2 (a b : ℤ) : Algebra.trace ℤ (𝓞 QSqrt2) (mkIntSqrt2 a b) = 2 * a := by
  rw [mkIntSqrt2_def, intSqrt2Equiv]
  exact QuadraticAlgebra.trace_ringOfIntegersEquiv_symm
    squarefree_two_int two_mod_four_ne_one ⟨a, b⟩

/-! #### Total Positivity on $\mathcal{O}_{\mathbb{Q}(\sqrt{2})}$ -/

private noncomputable def realEmbQSqrt2 (s : ℝ) (hs : s * s = 2) : QSqrt2 →+* ℝ where
  toFun z := (z.re : ℝ) + (z.im : ℝ) * s
  map_one' := by
    change ((1 : QSqrt2).re : ℝ) + ((1 : QSqrt2).im : ℝ) * s = 1
    simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; norm_num
  map_mul' x y := by
    change ((x * y).re : ℝ) + ((x * y).im : ℝ) * s = _
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; push_cast
    linear_combination -(x.im : ℝ) * (y.im : ℝ) * hs
  map_zero' := by
    change ((0 : QSqrt2).re : ℝ) + ((0 : QSqrt2).im : ℝ) * s = 0
    simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]; norm_num
  map_add' x y := by
    change ((x + y).re : ℝ) + ((x + y).im : ℝ) * s = _
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; push_cast; ring

private lemma realEmbQSqrt2_mkIntSqrt2 (s : ℝ) (hs : s * s = 2) (a b : ℤ) :
    realEmbQSqrt2 s hs (mkIntSqrt2 a b : QSqrt2) = (a : ℝ) + (b : ℝ) * s := by
  rw [coe_mkIntSqrt2]
  change ((a : ℚ) : ℝ) + ((b : ℚ) : ℝ) * s = (a : ℝ) + (b : ℝ) * s; norm_cast

private lemma ringHom_real_mkIntSqrt2_eq (σ : QSqrt2 →+* ℝ) (a b : ℤ) :
    σ (mkIntSqrt2 a b : QSqrt2) = (a : ℝ) + (b : ℝ) * Real.sqrt 2 ∨
      σ (mkIntSqrt2 a b : QSqrt2) = (a : ℝ) - (b : ℝ) * Real.sqrt 2 := by
  let u : QSqrt2 := ⟨0, 1⟩
  have hu2 : u * u = 2 := by ext <;> simp [u]
  have hσu : σ u * σ u = Real.sqrt 2 * Real.sqrt 2 := by
    rw [← map_mul, hu2, map_ofNat, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmk : (mkIntSqrt2 a b : QSqrt2) = (a : QSqrt2) + (b : QSqrt2) * u := by
    rw [coe_mkIntSqrt2]; ext <;> simp [u]
  have hval : σ (mkIntSqrt2 a b : QSqrt2) = (a : ℝ) + (b : ℝ) * σ u := by
    rw [hmk, map_add, map_mul, map_intCast, map_intCast]
  exact (mul_self_eq_mul_self_iff.mp hσu).imp (fun hp ↦ by rw [hval, hp])
    (fun hn ↦ by rw [hval, hn]; ring)

/-- Coordinate characterization of total positivity in $\mathcal{O}_{\mathbb{Q}(\sqrt{2})} =
\mathbb{Z}[\sqrt{2}]$: $a + b\sqrt{2} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2})}^+$ if and only if
$0 < a$ and $2b^2 < a^2$. -/
theorem mkIntSqrt2_mem_totallyPosIntegers_iff {a b : ℤ} :
    mkIntSqrt2 a b ∈ totallyPosIntegers QSqrt2 ↔ 0 < a ∧ 2 * b ^ 2 < a ^ 2 := by
  rw [mem_totallyPosIntegers, NumberField.isTotallyPositive_iff_forall_ringHom_real]
  have hs_pos : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_neg : (-Real.sqrt 2) * (-Real.sqrt 2) = 2 := by rw [neg_mul_neg]; exact hs_pos
  refine ⟨fun h ↦ ?_, fun ⟨ha, hnorm⟩ σ ↦ ?_⟩
  · have h1 : 0 < (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
      have hp := h (realEmbQSqrt2 (Real.sqrt 2) hs_pos); rwa [realEmbQSqrt2_mkIntSqrt2] at hp
    have h2 : 0 < (a : ℝ) - (b : ℝ) * Real.sqrt 2 := by
      have hn := h (realEmbQSqrt2 (-Real.sqrt 2) hs_neg); rw [realEmbQSqrt2_mkIntSqrt2] at hn
      linarith
    have ha_real : (0 : ℝ) < (a : ℝ) := by linarith
    have hprod := mul_pos h1 h2
    have hexp : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * ((a : ℝ) - (b : ℝ) * Real.sqrt 2) =
        (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
    rw [hexp, hs_pos] at hprod
    have hnorm_real : 2 * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 := by linarith
    exact ⟨by exact_mod_cast ha_real, by exact_mod_cast hnorm_real⟩
  · have ha_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hnorm_real : 2 * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 := by exact_mod_cast hnorm
    have hsq_lt : ((b : ℝ) * Real.sqrt 2) ^ 2 < (a : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have habs : |(b : ℝ) * Real.sqrt 2| < (a : ℝ) := by
      have h1 := sq_lt_sq.mp hsq_lt; rwa [abs_of_pos ha_real] at h1
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
    rcases ringHom_real_mkIntSqrt2_eq σ a b with hσ | hσ <;> linarith

/-! #### Divisibility and Prime Ideals $(\sqrt{2})$ and $(3)$ in $\mathbb{Z}[\sqrt{2}]$ -/

theorem mkIntSqrt2_mem_span_sqrt2_iff {a b : ℤ} :
    mkIntSqrt2 a b ∈ Ideal.span {mkIntSqrt2 0 1} ↔ (2 : ℤ) ∣ a := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨mkIntSqrt2 b k, by subst hk; rw [mkIntSqrt2_mul]; simp⟩⟩
  rw [← mkIntSqrt2_surjective γ, mkIntSqrt2_mul, mkIntSqrt2_inj] at hγ
  exact ⟨(intSqrt2Equiv γ).im, by linarith [hγ.1]⟩

theorem mkIntSqrt2_dvd_two_iff {a b : ℤ} :
    ((2 : ℕ) : 𝓞 QSqrt2) ∣ mkIntSqrt2 a b ↔ (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  rw [← mkIntSqrt2_natCast 2]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
    ⟨mkIntSqrt2 x y, by subst hx; subst hy; rw [mkIntSqrt2_mul]; simp⟩⟩
  rw [← mkIntSqrt2_surjective γ, mkIntSqrt2_mul, mkIntSqrt2_inj] at hγ
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, add_zero] at hγ
  exact ⟨⟨(intSqrt2Equiv γ).re, hγ.1⟩, ⟨(intSqrt2Equiv γ).im, hγ.2⟩⟩

theorem mkIntSqrt2_mem_span_three_iff {a b : ℤ} :
    mkIntSqrt2 a b ∈ Ideal.span {(3 : 𝓞 QSqrt2)} ↔ (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have h3 : (3 : 𝓞 QSqrt2) = mkIntSqrt2 3 0 := by simpa using (mkIntSqrt2_natCast 3).symm
  rw [Ideal.mem_span_singleton, h3]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
    ⟨mkIntSqrt2 x y, by subst hx; subst hy; rw [mkIntSqrt2_mul]; simp⟩⟩
  rw [← mkIntSqrt2_surjective γ, mkIntSqrt2_mul, mkIntSqrt2_inj] at hγ
  exact ⟨⟨(intSqrt2Equiv γ).re, by linarith [hγ.1]⟩,
    ⟨(intSqrt2Equiv γ).im, by linarith [hγ.2]⟩⟩

/-- The principal ideal $(\sqrt{2})$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{2})}$ is prime. -/
theorem isPrime_span_sqrt2 : (Ideal.span {mkIntSqrt2 0 1}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : mkIntSqrt2 1 0 ∈ Ideal.span {mkIntSqrt2 0 1} := htop ▸ Submodule.mem_top
    rw [mkIntSqrt2_mem_span_sqrt2_iff] at h1; omega
  · rw [← mkIntSqrt2_surjective x, ← mkIntSqrt2_surjective y] at hxy ⊢
    rw [mkIntSqrt2_mul, mkIntSqrt2_mem_span_sqrt2_iff] at hxy
    rw [mkIntSqrt2_mem_span_sqrt2_iff, mkIntSqrt2_mem_span_sqrt2_iff]
    obtain ⟨k, hk⟩ := hxy
    exact Int.prime_two.dvd_or_dvd ⟨k - (intSqrt2Equiv x).im * (intSqrt2Equiv y).im, by linarith⟩

theorem span_sqrt2_ne_bot : Ideal.span {mkIntSqrt2 0 1} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot, ← mkIntSqrt2_zero_zero, mkIntSqrt2_inj]; omega

private lemma three_dvd_coords_of_dvd_norm {a b : ℤ} (h : (3 : ℤ) ∣ a ^ 2 - 2 * b ^ 2) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have hmod : (a ^ 2 - 2 * b ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have hmod' : ((a % 3) ^ 2 - 2 * (b % 3) ^ 2) % 3 = 0 := by
    have ha : a = 3 * (a / 3) + a % 3 := by omega
    have hb : b = 3 * (b / 3) + b % 3 := by omega
    have heq : a ^ 2 - 2 * b ^ 2 = ((a % 3) ^ 2 - 2 * (b % 3) ^ 2) +
        3 * (2 * (a / 3) * (a % 3) + 3 * (a / 3) ^ 2 -
          2 * (2 * (b / 3) * (b % 3) + 3 * (b / 3) ^ 2)) := by
      linear_combination (a + (3 * (a / 3) + a % 3)) * ha - 2 * (b + (3 * (b / 3) + b % 3)) * hb
    rwa [heq, Int.add_mul_emod_self_left] at hmod
  have ha0 : 0 ≤ a % 3 := Int.emod_nonneg a (by omega)
  have ha3 : a % 3 < 3 := Int.emod_lt_of_pos a (by omega)
  have hb0 : 0 ≤ b % 3 := Int.emod_nonneg b (by omega)
  have hb3 : b % 3 < 3 := Int.emod_lt_of_pos b (by omega)
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  interval_cases (a % 3) <;> interval_cases (b % 3) <;> omega

/-- The principal ideal $(3)$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{2})}$ is prime ($3$ is inert in
$\mathbb{Q}(\sqrt{2})$). -/
theorem isPrime_span_three_qsqrt2 : (Ideal.span {(3 : 𝓞 QSqrt2)}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : mkIntSqrt2 1 0 ∈ Ideal.span {(3 : 𝓞 QSqrt2)} := htop ▸ Submodule.mem_top
    rw [mkIntSqrt2_mem_span_three_iff] at h1; omega
  · obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp hxy
    have hnorm := congrArg (Algebra.norm ℤ) hγ
    have h3 : (3 : 𝓞 QSqrt2) = mkIntSqrt2 3 0 := by simpa using (mkIntSqrt2_natCast 3).symm
    rw [map_mul, map_mul, h3, norm_mkIntSqrt2] at hnorm
    have hdvd : (3 : ℤ) ∣ Algebra.norm ℤ x * Algebra.norm ℤ y := ⟨3 * Algebra.norm ℤ γ, by linarith⟩
    rw [← mkIntSqrt2_surjective x, ← mkIntSqrt2_surjective y] at hdvd ⊢
    rw [norm_mkIntSqrt2, norm_mkIntSqrt2] at hdvd
    rw [mkIntSqrt2_mem_span_three_iff, mkIntSqrt2_mem_span_three_iff]
    exact (Int.prime_three.dvd_or_dvd hdvd).imp three_dvd_coords_of_dvd_norm
      three_dvd_coords_of_dvd_norm

theorem span_three_qsqrt2_ne_bot : Ideal.span {(3 : 𝓞 QSqrt2)} ≠ ⊥ := by
  have h3 : (3 : 𝓞 QSqrt2) = mkIntSqrt2 3 0 := by simpa using (mkIntSqrt2_natCast 3).symm
  rw [ne_eq, Ideal.span_singleton_eq_bot, h3, ← mkIntSqrt2_zero_zero, mkIntSqrt2_inj]; omega

/-! #### Specialization to $\mathfrak{a} = (\sqrt{2})$ and $d = 2$ -/

private lemma span_two_eq_span_sqrt2_sq :
    Ideal.span {((2 : ℕ) : 𝓞 QSqrt2)} = (Ideal.span {mkIntSqrt2 0 1}) ^ 2 := by
  have hsq : (mkIntSqrt2 0 1) ^ 2 = ((2 : ℕ) : 𝓞 QSqrt2) := by
    rw [sq, mkIntSqrt2_mul]; simpa using mkIntSqrt2_natCast 2
  rw [Ideal.span_singleton_pow, hsq]

/-- For $K = \mathbb{Q}(\sqrt{2})$, $\mathfrak{a} = (\sqrt{2})$, and $d = 2$, the ideal partition
set is $S = \{\delta \in \mathcal{O}_K^+ \mid \nu_{(\sqrt{2})}(\delta) \text{ is even}\}$. -/
theorem idealPartitionSet_span_sqrt2_two :
    idealPartitionSet (Ideal.span {mkIntSqrt2 0 1}) 2 =
      {δ ∈ totallyPosIntegers QSqrt2 | Even (padicOrderIdeal (Ideal.span {mkIntSqrt2 0 1}) δ)} := by
  let 𝔭₂ : Ideal (𝓞 QSqrt2) := Ideal.span {mkIntSqrt2 0 1}
  ext δ; rw [mem_idealPartitionSet, Set.mem_sep_iff]; refine and_congr_right fun hδpos ↦ ?_
  have hδ0 : δ ≠ 0 := ne_zero_of_mem_totallyPosIntegers hδpos
  have hspan_pow : ∀ m : ℕ, Ideal.span {(((2 : ℕ) : 𝓞 QSqrt2) ^ m)} = 𝔭₂ ^ (2 * m) := fun m ↦ by
    rw [← Ideal.span_singleton_pow, span_two_eq_span_sqrt2_sq, ← pow_mul]
  have hmul_pow : ∀ j : ℕ, 𝔭₂ * Ideal.span {(((2 : ℕ) : 𝓞 QSqrt2) ^ j)} = 𝔭₂ ^ (2 * j + 1) :=
    fun j ↦ by rw [hspan_pow, ← pow_succ']
  have hiff : (∀ j : ℕ, δ ∈ 𝔭₂ * Ideal.span {(((2 : ℕ) : 𝓞 QSqrt2) ^ j)} →
      δ ∈ Ideal.span {(((2 : ℕ) : 𝓞 QSqrt2) ^ (j + 1))}) ↔
      ∀ j : ℕ, δ ∈ 𝔭₂ ^ (2 * j + 1) → δ ∈ 𝔭₂ ^ (2 * (j + 1)) :=
    forall_congr' fun j ↦ by rw [hmul_pow, hspan_pow]
  rw [hiff, ← Nat.not_odd_iff_even, Odd]
  refine ⟨fun h ⟨j, hj⟩ ↦ ?_, fun hnot j hmem1 ↦ ?_⟩
  · have ⟨hmem1, hnot2⟩ :=
      (padicOrderIdeal_eq_iff isPrime_span_sqrt2 span_sqrt2_ne_bot hδ0 (2 * j + 1)).mp hj
    have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    exact hnot2 (h2 ▸ h j hmem1)
  · by_contra hnot2; have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := (by omega); rw [h2] at hnot2
    exact hnot ⟨j, (padicOrderIdeal_eq_iff isPrime_span_sqrt2 span_sqrt2_ne_bot hδ0
      (2 * j + 1)).mpr ⟨hmem1, hnot2⟩⟩

/-! #### Specialization to $\mathfrak{a} = (3\sqrt{2})$ and $d = 6$ -/

/-- Prime ideal factorization $(3\sqrt{2}) = (3)(\sqrt{2})$ in
$\mathcal{O}_{\mathbb{Q}(\sqrt{2})}$. -/
theorem span_three_sqrt2_eq_mul :
    Ideal.span {mkIntSqrt2 0 3} = Ideal.span {(3 : 𝓞 QSqrt2)} * Ideal.span {mkIntSqrt2 0 1} := by
  rw [Ideal.span_singleton_mul_span_singleton]
  have h3 : (3 : 𝓞 QSqrt2) = mkIntSqrt2 3 0 := by simpa using (mkIntSqrt2_natCast 3).symm
  rw [h3, mkIntSqrt2_mul]; simp

private lemma isCoprime_span_three_span_sqrt2_pow (m n : ℕ) :
    IsCoprime ((Ideal.span {(3 : 𝓞 QSqrt2)}) ^ m) ((Ideal.span {mkIntSqrt2 0 1}) ^ n) := by
  have hmax3 := isPrime_span_three_qsqrt2.isMaximal span_three_qsqrt2_ne_bot
  have hmax2 := isPrime_span_sqrt2.isMaximal span_sqrt2_ne_bot
  have hne : Ideal.span {(3 : 𝓞 QSqrt2)} ≠ Ideal.span {mkIntSqrt2 0 1} := fun heq ↦ by
    have hmem : mkIntSqrt2 0 1 ∈ Ideal.span {(3 : 𝓞 QSqrt2)} :=
      heq ▸ Ideal.mem_span_singleton_self (mkIntSqrt2 0 1)
    rw [mkIntSqrt2_mem_span_three_iff] at hmem; omega
  exact (Ideal.isCoprime_of_isMaximal hne).pow

/-- For $K = \mathbb{Q}(\sqrt{2})$, $\mathfrak{a} = (3\sqrt{2})$, and $d = 6$, the ideal partition
set is $S = \{\delta \in \mathcal{O}_K^+ \mid \nu_{(\sqrt{2})}(\delta) \text{ is even or }
\nu_{(3)}(\delta) < (\nu_{(\sqrt{2})}(\delta) + 1) / 2\}$. -/
theorem idealPartitionSet_span_three_sqrt2_six :
    idealPartitionSet (Ideal.span {mkIntSqrt2 0 3}) 6 =
      {δ ∈ totallyPosIntegers QSqrt2 |
        Even (padicOrderIdeal (Ideal.span {mkIntSqrt2 0 1}) δ) ∨
          (padicOrderIdeal (Ideal.span {(3 : 𝓞 QSqrt2)}) δ : ℝ) <
            ((padicOrderIdeal (Ideal.span {mkIntSqrt2 0 1}) δ : ℝ) + 1) / 2} := by
  let 𝔭₃ : Ideal (𝓞 QSqrt2) := Ideal.span {(3 : 𝓞 QSqrt2)}
  let 𝔭₂ : Ideal (𝓞 QSqrt2) := Ideal.span {mkIntSqrt2 0 1}
  have h6 : Ideal.span {((6 : ℕ) : 𝓞 QSqrt2)} = 𝔭₃ * 𝔭₂ ^ 2 := by
    have h6eq : ((6 : ℕ) : 𝓞 QSqrt2) = (3 : 𝓞 QSqrt2) * ((2 : ℕ) : 𝓞 QSqrt2) := by norm_num
    rw [h6eq, ← Ideal.span_singleton_mul_span_singleton, span_two_eq_span_sqrt2_sq]
  have hpow6 : ∀ m : ℕ, Ideal.span {(((6 : ℕ) : 𝓞 QSqrt2) ^ m)} = 𝔭₃ ^ m * 𝔭₂ ^ (2 * m) :=
    fun m ↦ by rw [← Ideal.span_singleton_pow, h6, mul_pow, ← pow_mul]
  have hmul6 : ∀ j : ℕ, Ideal.span {mkIntSqrt2 0 3} * Ideal.span {(((6 : ℕ) : 𝓞 QSqrt2) ^ j)} =
      𝔭₃ ^ (j + 1) * 𝔭₂ ^ (2 * j + 1) := fun j ↦ by
    rw [span_three_sqrt2_eq_mul, hpow6]
    calc (𝔭₃ * 𝔭₂) * (𝔭₃ ^ j * 𝔭₂ ^ (2 * j)) = (𝔭₃ * 𝔭₃ ^ j) * (𝔭₂ * 𝔭₂ ^ (2 * j)) := by ring
      _ = 𝔭₃ ^ (j + 1) * 𝔭₂ ^ (2 * j + 1) := by rw [← pow_succ', ← pow_succ']
  ext δ; rw [mem_idealPartitionSet, Set.mem_sep_iff]; refine and_congr_right fun hδpos ↦ ?_
  have hδ0 : δ ≠ 0 := ne_zero_of_mem_totallyPosIntegers hδpos
  have hmem_prod : ∀ m n : ℕ,
      δ ∈ 𝔭₃ ^ m * 𝔭₂ ^ n ↔ m ≤ padicOrderIdeal 𝔭₃ δ ∧ n ≤ padicOrderIdeal 𝔭₂ δ := fun m n ↦ by
    rw [Ideal.mul_eq_inf_of_isCoprime (isCoprime_span_three_span_sqrt2_pow m n), Submodule.mem_inf,
      ← le_padicOrderIdeal_iff isPrime_span_three_qsqrt2 span_three_qsqrt2_ne_bot hδ0 m,
      ← le_padicOrderIdeal_iff isPrime_span_sqrt2 span_sqrt2_ne_bot hδ0 n]
  let u : ℕ := padicOrderIdeal 𝔭₃ δ; let v : ℕ := padicOrderIdeal 𝔭₂ δ
  have hiff : (∀ j : ℕ, δ ∈ Ideal.span {mkIntSqrt2 0 3} * Ideal.span {(((6 : ℕ) : 𝓞 QSqrt2) ^ j)} →
      δ ∈ Ideal.span {(((6 : ℕ) : 𝓞 QSqrt2) ^ (j + 1))}) ↔
      ∀ j : ℕ, j + 1 ≤ u ∧ 2 * j + 1 ≤ v → j + 1 ≤ u ∧ 2 * (j + 1) ≤ v :=
    forall_congr' fun j ↦ by rw [hmul6, hpow6, hmem_prod, hmem_prod]
  rw [hiff]
  have hreal_iff : ((u : ℝ) < ((v : ℝ) + 1) / 2) ↔ u * 2 < v + 1 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast Iff.rfl
  change _ ↔ Even v ∨ (u : ℝ) < ((v : ℝ) + 1) / 2; rw [hreal_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Nat.even_or_odd v with heven | ⟨j, hv⟩
    · exact Or.inl heven
    · refine Or.inr ?_; by_contra hnot; have ⟨_, h2⟩ := h j ⟨by omega, by omega⟩; omega
  · rintro (⟨k, hv⟩ | hlt) j ⟨hju, hjv⟩ <;> exact ⟨hju, by omega⟩

/-! #### Computable Coordinate Enumeration and Concrete Partition Counts -/

private noncomputable def coordAddEquiv : 𝓞 QSqrt2 ≃+ ℤ × ℤ :=
  intSqrt2Equiv.toAddEquiv.trans
    { toFun := fun z ↦ (z.re, z.im), invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

private lemma coordAddEquiv_mkIntSqrt2 (a b : ℤ) : coordAddEquiv (mkIntSqrt2 a b) = (a, b) := by
  change ((intSqrt2Equiv (mkIntSqrt2 a b)).re, (intSqrt2Equiv (mkIntSqrt2 a b)).im) = (a, b)
  rw [intSqrt2Equiv_mkIntSqrt2]

private lemma coordAddEquiv_symm_apply (p : ℤ × ℤ) :
    coordAddEquiv.symm p = mkIntSqrt2 p.1 p.2 := rfl

private def isPosPair (p : ℤ × ℤ) : Bool := decide (0 < p.1 ∧ 2 * p.2 ^ 2 < p.1 ^ 2)

private lemma isPosPair_iff {p : ℤ × ℤ} :
    isPosPair p = true ↔ mkIntSqrt2 p.1 p.2 ∈ totallyPosIntegers QSqrt2 := by
  rw [isPosPair, decide_eq_true_iff, mkIntSqrt2_mem_totallyPosIntegers_iff]

private lemma isPosPair_coordAddEquiv_iff {x : 𝓞 QSqrt2} :
    isPosPair (coordAddEquiv x) = true ↔ x ∈ totallyPosIntegers QSqrt2 := by
  rw [isPosPair_iff, ← coordAddEquiv_symm_apply, coordAddEquiv.symm_apply_apply]

private lemma isPosPair_add {p q : ℤ × ℤ} (hp : isPosPair p = true) (hq : isPosPair q = true) :
    isPosPair (p + q) = true := by
  rw [isPosPair_iff] at hp hq ⊢
  change mkIntSqrt2 (p.1 + q.1) (p.2 + q.2) ∈ totallyPosIntegers QSqrt2
  rw [← mkIntSqrt2_add]; exact add_mem_totallyPosIntegers hp hq

private lemma list_sum_isPosPair {l : List (ℤ × ℤ)} (hl : l ≠ [])
    (hpos : ∀ p ∈ l, isPosPair p = true) : isPosPair l.sum = true := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons p l ih =>
    rw [List.sum_cons]
    rcases eq_or_ne l [] with rfl | hne
    · simpa using hpos p List.mem_cons_self
    · exact isPosPair_add (hpos p List.mem_cons_self)
        (ih hne fun q hq ↦ hpos q (List.mem_cons_of_mem p hq))

private lemma list_sum_fst_nonneg {l : List (ℤ × ℤ)} (hpos : ∀ p ∈ l, isPosPair p = true) :
    0 ≤ l.sum.1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons, Prod.fst_add]
    have hp := hpos p List.mem_cons_self; rw [isPosPair, decide_eq_true_iff] at hp
    have hl := ih fun q hq ↦ hpos q (List.mem_cons_of_mem p hq); omega

private def candCell (N i j : ℕ) (target : ℤ × ℤ) : Option (ℤ × ℤ) :=
  let p : ℤ × ℤ := (Int.ofNat i + 1, Int.ofNat j - Int.ofNat N)
  if isPosPair p && (decide (p = target) || isPosPair (target - p)) then some p else none

private def candRow (N i : ℕ) (target : ℤ × ℤ) : List (ℤ × ℤ) :=
  (List.range (2 * N + 1)).filterMap fun j ↦ candCell N i j target

private def candPartsFor (target : ℤ × ℤ) : List (ℤ × ℤ) :=
  (List.range target.1.natAbs).flatMap fun i ↦ candRow target.1.natAbs i target

private lemma nodup_candPartsFor (target : ℤ × ℤ) : (candPartsFor target).Nodup := by
  rw [candPartsFor, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
  · unfold candRow; refine List.Nodup.filterMap ?_ List.nodup_range
    intro j₁ j₂ p hp₁ hp₂
    rw [Option.mem_def, candCell] at hp₁ hp₂; split_ifs at hp₁ hp₂
    rw [Option.some.injEq] at hp₁ hp₂
    have h2 := congrArg Prod.snd (hp₁.trans hp₂.symm); simp only [Int.ofNat_eq_natCast] at h2; omega
  · intro i₁ _ i₂ _ hne p hp₁ hp₂
    unfold candRow at hp₁ hp₂; rw [List.mem_filterMap] at hp₁ hp₂
    obtain ⟨j₁, _, heq₁⟩ := hp₁; obtain ⟨j₂, _, heq₂⟩ := hp₂
    rw [candCell] at heq₁ heq₂; split_ifs at heq₁ heq₂; rw [Option.some.injEq] at heq₁ heq₂
    have h1 := congrArg Prod.fst (heq₁.trans heq₂.symm); simp only [Int.ofNat_eq_natCast] at h1
    omega

private lemma mem_candPartsFor_of_part {target q : ℤ × ℤ} {m : Multiset (ℤ × ℤ)}
    (hqm : q ∈ m) (hpos : ∀ r ∈ m, isPosPair r = true) (hsum : m.sum = target) :
    q ∈ candPartsFor target := by
  obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hqm
  obtain ⟨l', hl'⟩ := Quotient.exists_rep m'
  have hl'_coe : (l' : Multiset (ℤ × ℤ)) = m' := hl'
  have hl'_pos : ∀ r ∈ l', isPosPair r = true := fun r hr ↦
    hpos r (hm' ▸ Multiset.mem_cons_of_mem (hl'_coe ▸ Multiset.mem_coe.mpr hr))
  have hsum_eq : q + l'.sum = target := by
    rw [← Multiset.sum_coe, hl'_coe, ← Multiset.sum_cons, ← hm', hsum]
  have hq_pos := hpos q hqm
  have hq_pair : 0 < q.1 ∧ 2 * q.2 ^ 2 < q.1 ^ 2 := by rwa [isPosPair, decide_eq_true_iff] at hq_pos
  have hl'_fst : 0 ≤ l'.sum.1 := list_sum_fst_nonneg hl'_pos
  have hfst_eq := congrArg Prod.fst hsum_eq; dsimp only [Prod.fst_add] at hfst_eq
  let N : ℕ := target.1.natAbs
  have hN : (N : ℤ) = target.1 := Int.natAbs_of_nonneg (by omega)
  have hq2_abs : -q.1 < q.2 ∧ q.2 < q.1 := abs_lt.mp (by
    have hab := sq_lt_sq.mp (show q.2 ^ 2 < q.1 ^ 2 by nlinarith)
    rwa [abs_of_pos hq_pair.1] at hab)
  have hrem_cond : (decide (q = target) || isPosPair (target - q)) = true := by
    rcases eq_or_ne l' [] with rfl | hne
    · simp only [List.sum_nil, add_zero] at hsum_eq; simp [hsum_eq]
    · have hrem : target - q = l'.sum := by ext <;> simp [← hsum_eq]
      rw [hrem, list_sum_isPosPair hne hl'_pos, Bool.or_true]
  let i₀ : ℕ := (q.1 - 1).toNat
  have hi₀ : (i₀ : ℤ) = q.1 - 1 := Int.toNat_of_nonneg (by omega)
  let j₀ : ℕ := (q.2 + (N : ℤ)).toNat
  have hj₀ : (j₀ : ℤ) = q.2 + (N : ℤ) := Int.toNat_of_nonneg (by omega)
  rw [candPartsFor, List.mem_flatMap]; refine ⟨i₀, List.mem_range.mpr (by omega), ?_⟩
  unfold candRow; rw [List.mem_filterMap]; refine ⟨j₀, List.mem_range.mpr (by omega), ?_⟩
  rw [candCell]
  have hp_eq : (Int.ofNat i₀ + 1, Int.ofNat j₀ - Int.ofNat N) = q := Prod.ext
    (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
  rw [hp_eq]; simp [hq_pos, hrem_cond]

private def genBranch (target p : ℤ × ℤ) (rec : ℤ × ℤ → List (List (ℤ × ℤ))) (k : ℕ) :
    List (List (ℤ × ℤ)) :=
  let rem := target - k • p
  if rem = 0 then [List.replicate k p]
  else if isPosPair rem then (rec rem).map (List.replicate k p ++ ·) else []

private def genListPartitions : List (ℤ × ℤ) → ℕ → ℤ × ℤ → List (List (ℤ × ℤ))
  | [], _, target => if target = 0 then [[]] else []
  | p :: ps, fuel, target =>
      (List.range (fuel + 1)).flatMap (genBranch target p (genListPartitions ps fuel))

private lemma mem_of_mem_genListPartitions {ps : List (ℤ × ℤ)} {fuel : ℕ} {target : ℤ × ℤ}
    {l : List (ℤ × ℤ)} (hl : l ∈ genListPartitions ps fuel target) :
    (∀ q ∈ l, q ∈ ps) ∧ l.sum = target := by
  induction ps generalizing target l with
  | nil =>
    rw [genListPartitions] at hl; split_ifs at hl with h0
    · rw [List.mem_singleton] at hl; subst hl; simp [h0]
    · simp at hl
  | cons p ps ih =>
    rw [genListPartitions, List.mem_flatMap] at hl; obtain ⟨k, _, hk⟩ := hl; rw [genBranch] at hk
    split_ifs at hk with hrem0 hpos
    · rw [List.mem_singleton] at hk; subst hk
      exact ⟨fun q hq ↦ by rw [List.eq_of_mem_replicate hq]; exact List.mem_cons_self,
        by rw [List.sum_replicate]; exact (sub_eq_zero.mp hrem0).symm⟩
    · rw [List.mem_map] at hk; obtain ⟨l', hl', rfl⟩ := hk; obtain ⟨hsub, hsum'⟩ := ih hl'
      refine ⟨fun q hq ↦ ?_, by rw [List.sum_append, List.sum_replicate, hsum', add_sub_cancel]⟩
      rcases List.mem_append.mp hq with hrep | hl'q
      · rw [List.eq_of_mem_replicate hrep]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (hsub q hl'q)
    · simp at hk

private lemma exists_mem_genListPartitions {ps : List (ℤ × ℤ)} (hnodup : ps.Nodup) {fuel : ℕ}
    {target : ℤ × ℤ} {m : Multiset (ℤ × ℤ)}
    (hsub : ∀ q ∈ m, q ∈ ps) (hpos : ∀ q ∈ m, isPosPair q = true)
    (hcnt : ∀ q ∈ ps, Multiset.count q m ≤ fuel) (hsum : m.sum = target) :
    ∃ l ∈ genListPartitions ps fuel target, Multiset.ofList l = m := by
  induction ps generalizing target m with
  | nil =>
    have hm0 : m = 0 := Multiset.eq_zero_of_forall_notMem fun q hq ↦ List.not_mem_nil (hsub q hq)
    subst hm0; rw [Multiset.sum_zero] at hsum
    exact ⟨[], by simp [genListPartitions, hsum.symm], rfl⟩
  | cons p ps ih =>
    obtain ⟨hp_not_ps, hps_nodup⟩ := List.nodup_cons.mp hnodup
    let k : ℕ := Multiset.count p m
    let m' : Multiset (ℤ × ℤ) := m.filter (· ≠ p)
    have hm_split : m = Multiset.replicate k p + m' := by
      ext q; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hqp : q = p
      · subst hqp; simp [k]
      · simp [hqp, Ne.symm hqp]
    have hsum' : m'.sum = target - k • p := by
      have hs := congrArg Multiset.sum hm_split
      rw [hsum, Multiset.sum_add, Multiset.sum_replicate] at hs; exact eq_sub_of_add_eq' hs.symm
    have hm'_sub : ∀ q ∈ m', q ∈ ps := fun q hq ↦
      (List.mem_cons.mp (hsub q (Multiset.mem_of_mem_filter hq))).resolve_left
        (Multiset.mem_filter.mp hq).2
    have hm'_pos : ∀ q ∈ m', isPosPair q = true := fun q hq ↦
      hpos q (Multiset.mem_of_mem_filter hq)
    have hm'_cnt : ∀ q ∈ ps, Multiset.count q m' ≤ fuel := fun q hq ↦ by
      have hqp : q ≠ p := fun heq ↦ hp_not_ps (by rw [← heq]; exact hq)
      rw [Multiset.count_filter, ite_eq_left hqp]; exact hcnt q (List.mem_cons_of_mem p hq)
    have hk_le : k ≤ fuel := hcnt p List.mem_cons_self
    by_cases hm'0 : m' = 0
    · have hrem0 : target - k • p = 0 := by rw [← hsum', hm'0, Multiset.sum_zero]
      refine ⟨List.replicate k p, ?_,
        by rw [hm_split, hm'0, add_zero]; exact Multiset.coe_replicate k p⟩
      rw [genListPartitions, List.mem_flatMap]
      refine ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
      rw [genBranch, ite_eq_left hrem0]; exact List.mem_singleton.mpr rfl
    · obtain ⟨l₀, hl₀⟩ := Quotient.exists_rep m'
      have hl₀_coe : (l₀ : Multiset (ℤ × ℤ)) = m' := hl₀
      have hl₀_ne : l₀ ≠ [] := fun hnil ↦ hm'0 (by rw [← hl₀_coe, hnil, Multiset.coe_nil])
      have hrem_pos : isPosPair (target - k • p) = true := by
        rw [← hsum', ← hl₀_coe, Multiset.sum_coe]
        exact list_sum_isPosPair hl₀_ne fun q hq ↦ hm'_pos q (hl₀_coe ▸ Multiset.mem_coe.mpr hq)
      have hrem0 : target - k • p ≠ 0 := fun h0 ↦ by rw [h0] at hrem_pos; revert hrem_pos; decide
      obtain ⟨l', hl'_mem, hl'_eq⟩ := ih hps_nodup hm'_sub hm'_pos hm'_cnt hsum'
      refine ⟨List.replicate k p ++ l', ?_, ?_⟩
      · rw [genListPartitions, List.mem_flatMap]
        refine ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
        rw [genBranch, ite_eq_right hrem0, ite_eq_left hrem_pos]
        exact List.mem_map.mpr ⟨l', hl'_mem, rfl⟩
      · rw [← Multiset.coe_add, Multiset.coe_replicate, hm_split]; exact congrArg _ hl'_eq

private lemma nodup_map_coe_genListPartitions {ps : List (ℤ × ℤ)} (hnodup : ps.Nodup) (fuel : ℕ)
    (target : ℤ × ℤ) :
    ((genListPartitions ps fuel target).map Multiset.ofList).Nodup := by
  induction ps generalizing target with
  | nil => rw [genListPartitions]; split_ifs <;> simp
  | cons p ps ih =>
    obtain ⟨hp_not_ps, hps_nodup⟩ := List.nodup_cons.mp hnodup
    have hcount_branch : ∀ (k : ℕ) (l : List (ℤ × ℤ)),
        l ∈ genBranch target p (genListPartitions ps fuel) k →
        Multiset.count p (Multiset.ofList l) = k := fun k l hl ↦ by
      rw [genBranch] at hl; split_ifs at hl with h0 hpos
      · rw [List.mem_singleton] at hl; subst hl; simp
      · rw [List.mem_map] at hl; obtain ⟨l', hl', rfl⟩ := hl
        have hp_not : p ∉ (l' : Multiset (ℤ × ℤ)) := fun hmem ↦
          hp_not_ps ((mem_of_mem_genListPartitions hl').1 p (Multiset.mem_coe.mp hmem))
        change Multiset.count p ↑(List.replicate k p ++ l') = k
        rw [← Multiset.coe_add, Multiset.count_add, Multiset.coe_replicate,
          Multiset.count_replicate_self, Multiset.count_eq_zero.mpr hp_not, add_zero]
      · simp at hl
    rw [genListPartitions, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun k _ ↦ ?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
    · rw [genBranch]; split_ifs with h0 hpos
      · simp
      · rw [List.map_map]
        have hcomp : (Multiset.ofList ∘ (List.replicate k p ++ ·)) =
            (fun m : Multiset (ℤ × ℤ) ↦ Multiset.replicate k p + m) ∘ Multiset.ofList := by
          funext l
          change (↑(List.replicate k p ++ l) : Multiset (ℤ × ℤ)) = Multiset.replicate k p + ↑l
          rw [← Multiset.coe_add, Multiset.coe_replicate]
        rw [hcomp, ← List.map_map]
        exact (ih hps_nodup (target - k • p)).map (add_right_injective _)
      · simp
    · intro k₁ _ k₂ _ hne m hm₁ hm₂
      rw [List.mem_map] at hm₁ hm₂
      obtain ⟨l₁, hl₁, rfl⟩ := hm₁; obtain ⟨l₂, hl₂, heq⟩ := hm₂
      have hc1 := hcount_branch k₁ l₁ hl₁; have hc2 := hcount_branch k₂ l₂ hl₂
      rw [heq, hc1] at hc2; exact hne hc2

private def countQSqrt2PartitionsPred (a b : ℤ) (pred : ℤ × ℤ → Bool) : ℕ :=
  let target : ℤ × ℤ := (a, b)
  ((genListPartitions (candPartsFor target) a.natAbs target).filter fun l ↦ l.all pred).length

private lemma partCountSub_partsIn_mkIntSqrt2_eq {a b : ℤ} (ha : 0 < a) {H : Set (𝓞 QSqrt2)}
    {pred : ℤ × ℤ → Bool}
    (hpred : ∀ p : ℤ × ℤ, isPosPair p = true → (mkIntSqrt2 p.1 p.2 ∈ H ↔ pred p = true)) :
    partCountSub (partsIn H) (mkIntSqrt2 a b) = countQSqrt2PartitionsPred a b pred := by
  classical
  let target : ℤ × ℤ := (a, b)
  let base : List (List (ℤ × ℤ)) := genListPartitions (candPartsFor target) a.natAbs target
  let L : List (List (ℤ × ℤ)) := base.filter fun l ↦ l.all pred
  let M : List (Multiset (ℤ × ℤ)) := L.map Multiset.ofList
  have hsub_L : L.Sublist base := List.filter_sublist
  have hM_nodup : M.Nodup := (hsub_L.map Multiset.ofList).nodup
    (nodup_map_coe_genListPartitions (nodup_candPartsFor target) a.natAbs target)
  rw [partCountSub_eq_card_filter, countQSqrt2PartitionsPred]
  change ((partitionsOf QSqrt2 (mkIntSqrt2 a b)).filter (· ∈ partsIn H)).card = L.length
  have hlen : L.length = M.toFinset.card := by
    rw [List.toFinset_card_of_nodup hM_nodup, List.length_map]
  rw [hlen]
  refine Finset.card_bij (fun μ _ ↦ μ.parts.map coordAddEquiv) ?_
    (fun _ _ _ _ heq ↦ Partition.ext (Multiset.map_injective coordAddEquiv.injective heq)) ?_
  · intro μ hμ
    rw [Finset.mem_filter, mem_partitionsOf, mem_partsIn] at hμ
    obtain ⟨hsum_μ, hH_μ⟩ := hμ
    let m : Multiset (ℤ × ℤ) := μ.parts.map coordAddEquiv
    have hm_pos : ∀ q ∈ m, isPosPair q = true := fun q hq ↦ by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hq
      exact isPosPair_coordAddEquiv_iff.mpr (μ.parts_totallyPos x hx)
    have hm_sum : m.sum = target := by
      dsimp only [m]; rw [← map_multiset_sum, hsum_μ, coordAddEquiv_mkIntSqrt2]
    have hm_sub : ∀ q ∈ m, q ∈ candPartsFor target := fun q hq ↦
      mem_candPartsFor_of_part hq hm_pos hm_sum
    have ha_nat : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha.le
    have hm_cnt : ∀ q ∈ candPartsFor target, Multiset.count q m ≤ a.natAbs := fun q _ ↦ by
      by_cases hqm : q ∈ m
      · have hq1 : 1 ≤ q.1 := by
          have hp := hm_pos q hqm; rw [isPosPair, decide_eq_true_iff] at hp; omega
        let m_rest : Multiset (ℤ × ℤ) := m.filter (· ≠ q)
        have hsplit : m = Multiset.replicate (Multiset.count q m) q + m_rest := by
          ext r; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
          by_cases hrq : r = q
          · subst hrq; simp
          · simp [hrq, Ne.symm hrq]
        obtain ⟨l_rest, hl_rest⟩ := Quotient.exists_rep m_rest
        have hl_rest_coe : (l_rest : Multiset (ℤ × ℤ)) = m_rest := hl_rest
        have hrest_nonneg : 0 ≤ m_rest.sum.1 := by
          rw [← hl_rest_coe, Multiset.sum_coe]
          exact list_sum_fst_nonneg fun r hr ↦
            hm_pos r (Multiset.mem_of_mem_filter (hl_rest_coe ▸ Multiset.mem_coe.mpr hr))
        have hfst := congrArg (fun s : Multiset (ℤ × ℤ) ↦ s.sum.1) hsplit
        rw [hm_sum, Multiset.sum_add, Multiset.sum_replicate, Prod.fst_add] at hfst
        change a = (Multiset.count q m • q).1 + m_rest.sum.1 at hfst
        have hsmul1 : (Multiset.count q m • q).1 = (Multiset.count q m : ℤ) * q.1 := by simp
        rw [hsmul1, ← ha_nat] at hfst
        exact_mod_cast (show (Multiset.count q m : ℤ) ≤ (a.natAbs : ℤ) by nlinarith)
      · rw [Multiset.count_eq_zero.mpr hqm]; exact Nat.zero_le _
    obtain ⟨l, hl_gen, hl_coe⟩ :=
      exists_mem_genListPartitions (nodup_candPartsFor target) hm_sub hm_pos hm_cnt hm_sum
    have hl_pred : l.all pred = true := List.all_eq_true.mpr fun q hql ↦ by
      have hqm : q ∈ m := hl_coe ▸ Multiset.mem_coe.mpr hql
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hqm
      have hx_eq : mkIntSqrt2 (coordAddEquiv x).1 (coordAddEquiv x).2 = x := by
        rw [← coordAddEquiv_symm_apply, coordAddEquiv.symm_apply_apply]
      rw [← hpred _ (hm_pos _ hqm), hx_eq]; exact hH_μ x hx
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl_gen, hl_pred⟩, hl_coe⟩)
  · intro m hm
    rw [List.mem_toFinset, List.mem_map] at hm
    obtain ⟨l, hlL, rfl⟩ := hm; obtain ⟨hl_gen, hl_all⟩ := List.mem_filter.mp hlL
    obtain ⟨hsub_cand, hsum_l⟩ := mem_of_mem_genListPartitions hl_gen
    have hl_pos : ∀ q ∈ l, isPosPair q = true := fun q hql ↦ by
      have hc := hsub_cand q hql; rw [candPartsFor, List.mem_flatMap] at hc
      obtain ⟨i, _, hj⟩ := hc; unfold candRow at hj; rw [List.mem_filterMap] at hj
      obtain ⟨j, _, hif⟩ := hj; rw [candCell] at hif; split_ifs at hif with hcond
      rw [Option.some.injEq] at hif; subst hif; exact ((Bool.and_eq_true _ _).mp hcond).1
    let μ : Partition QSqrt2 :=
      { parts := (Multiset.ofList l).map coordAddEquiv.symm
        parts_totallyPos := fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
          rw [coordAddEquiv_symm_apply, ← isPosPair_iff]; exact hl_pos q (Multiset.mem_coe.mp hq) }
    refine ⟨μ, ?_, by dsimp only [μ]; rw [Multiset.map_map]; simp⟩
    rw [Finset.mem_filter, mem_partitionsOf, mem_partsIn]
    refine ⟨by dsimp only [μ]; rw [← map_multiset_sum, Multiset.sum_coe, hsum_l,
      coordAddEquiv_symm_apply], fun x hx ↦ ?_⟩
    dsimp only [μ] at hx
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
    have hql : q ∈ l := Multiset.mem_coe.mp hq
    rw [coordAddEquiv_symm_apply, hpred q (hl_pos q hql)]
    exact (List.all_eq_true.mp hl_all) q hql

/-- The element $6 + 2\sqrt{2} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2})}$ is totally positive. -/
theorem six_add_two_sqrt2_mem_totallyPosIntegers :
    mkIntSqrt2 6 2 ∈ totallyPosIntegers QSqrt2 := by
  rw [mkIntSqrt2_mem_totallyPosIntegers_iff]; omega

/-- Over $\mathbb{Q}(\sqrt{2})$, the total number of partitions of $6 + 2\sqrt{2}$ is
$p(6 + 2\sqrt{2}) = 12$. -/
theorem partCount_six_add_two_sqrt2 :
    partCount QSqrt2 (mkIntSqrt2 6 2) = 12 := by
  rw [← partCountSub_univ, ← partsIn_totallyPosIntegers_eq_univ,
    partCountSub_partsIn_mkIntSqrt2_eq (by omega : (0 : ℤ) < 6)
      (pred := fun _ ↦ true) (fun p hp ↦ by simp [isPosPair_iff.mp hp])]
  decide

/-- Over $\mathbb{Q}(\sqrt{2})$, the number of partitions of $6 + 2\sqrt{2}$ whose parts lie in
$\mathcal{O}_{\mathbb{Q}(\sqrt{2})}^+ \setminus (\sqrt{2})$ is $4$. -/
theorem partCountSub_sdiff_span_sqrt2_six_add_two_sqrt2 :
    partCountSub
      (partsIn (totallyPosIntegers QSqrt2 \ (Ideal.span {mkIntSqrt2 0 1} : Set (𝓞 QSqrt2))))
      (mkIntSqrt2 6 2) = 4 := by
  rw [partCountSub_partsIn_mkIntSqrt2_eq (by omega : (0 : ℤ) < 6)
    (pred := fun p ↦ decide (¬ (2 : ℤ) ∣ p.1)) (fun p hp ↦ by
      rw [Set.mem_sdiff, SetLike.mem_coe, mkIntSqrt2_mem_span_sqrt2_iff, decide_eq_true_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨isPosPair_iff.mp hp, h⟩⟩)]
  decide

/-- Over $\mathbb{Q}(\sqrt{2})$, the number of partitions of $6 + 2\sqrt{2}$ into distinct parts
from $S = \mathrm{idealPartitionSet}\,((\sqrt{2}))\,2$ is $4$. -/
theorem partCountSub_idealPartitionSet_span_sqrt2_six_add_two_sqrt2 :
    partCountSub (partsInCountLe (idealPartitionSet (Ideal.span {mkIntSqrt2 0 1}) 2) 1)
      (mkIntSqrt2 6 2) = 4 := by
  have h2mem : ((2 : ℕ) : 𝓞 QSqrt2) ∈ Ideal.span {mkIntSqrt2 0 1} := by
    rw [← mkIntSqrt2_natCast 2, mkIntSqrt2_mem_span_sqrt2_iff]; simp
  rw [← partCountSub_sdiff_ideal_eq_idealPartitionSet (Ideal.span {mkIntSqrt2 0 1})
    six_add_two_sqrt2_mem_totallyPosIntegers (by norm_num : 0 < 2) h2mem]
  exact partCountSub_sdiff_span_sqrt2_six_add_two_sqrt2

/-- The element $7 + 4\sqrt{2} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2})}$ is totally positive. -/
theorem seven_add_four_sqrt2_mem_totallyPosIntegers :
    mkIntSqrt2 7 4 ∈ totallyPosIntegers QSqrt2 := by
  rw [mkIntSqrt2_mem_totallyPosIntegers_iff]; omega

/-- Over $\mathbb{Q}(\sqrt{2})$, the total number of partitions of $7 + 4\sqrt{2}$ is
$p(7 + 4\sqrt{2}) = 6$. -/
theorem partCount_seven_add_four_sqrt2 :
    partCount QSqrt2 (mkIntSqrt2 7 4) = 6 := by
  rw [← partCountSub_univ, ← partsIn_totallyPosIntegers_eq_univ,
    partCountSub_partsIn_mkIntSqrt2_eq (by omega : (0 : ℤ) < 7)
      (pred := fun _ ↦ true) (fun p hp ↦ by simp [isPosPair_iff.mp hp])]
  decide

/-- Over $\mathbb{Q}(\sqrt{2})$, the number of partitions of $7 + 4\sqrt{2}$ into totally positive
algebraic integers not divisible by $2$ is $p(''\mathcal{O}_{K,2}^+'', 7 + 4\sqrt{2}) = 4$. -/
theorem partCountSub_totallyPosNotDvd_two_seven_add_four_sqrt2 :
    partCountSub (partsIn (totallyPosNotDvd QSqrt2 2)) (mkIntSqrt2 7 4) = 4 := by
  rw [partCountSub_partsIn_mkIntSqrt2_eq (by omega : (0 : ℤ) < 7)
    (pred := fun p ↦ decide (¬ ((2 : ℤ) ∣ p.1 ∧ (2 : ℤ) ∣ p.2))) (fun p hp ↦ by
      rw [mem_totallyPosNotDvd, mkIntSqrt2_dvd_two_iff, decide_eq_true_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨isPosPair_iff.mp hp, h⟩⟩)]
  decide

/-- Over $\mathbb{Q}(\sqrt{2})$, the number of partitions of $7 + 4\sqrt{2}$ into distinct totally
positive algebraic integers is $p(''\mathcal{O}_K^+''(\le 1), 7 + 4\sqrt{2}) = 4$. -/
theorem partCountSub_totallyPosIntegers_le_one_seven_add_four_sqrt2 :
    partCountSub (partsInCountLe (totallyPosIntegers QSqrt2) 1) (mkIntSqrt2 7 4) = 4 := by
  rw [← euler_totallyReal seven_add_four_sqrt2_mem_totallyPosIntegers]
  exact partCountSub_totallyPosNotDvd_two_seven_add_four_sqrt2

end Papers.arxiv_2311_18515
