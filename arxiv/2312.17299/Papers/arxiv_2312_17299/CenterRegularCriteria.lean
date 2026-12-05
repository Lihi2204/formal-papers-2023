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

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Papers.arxiv_2312_17299.CenterLocalization

/-!
# Center Minimal Prime Bounds and Regularity Criteria (`arXiv:2312.17299v1`)

Section 5 finiteness bounds and regularity criteria from V. V. Bavula, *The minimal primes of
localizations of rings* (`arXiv:2312.17299v1`, `main.tex:1612-1649`, `2818-2868`): semiprimeness
and finiteness of $\min(Z(R))$, the submonoid $\mathcal{C}_{Z(R)}$ of central
regular elements (`centerRegularImage`), the restricted map $\rho_{R, \min} : \min(R) \to
\min(Z(R))$ (`rhoMin`), and the 3-way and 4-way equivalences characterizing when $\rho_{R, \min}$
is well-defined and surjective.

## Main declarations

`instIsPrimeMinimalPrimeVal`, `isReduced_center_of_isSemiprimeRing`,
`isSemiprimeRing_center_of_isSemiprimeRing`, `iInf_restrictToCenter_minimalPrimes_eq_bot`,
`minimalPrimes_center_subset_image_restrictToCenter`, `minimalPrimes_center_finite`,
`ncard_minimalPrimes_center_le`, `minimalPrimes_center_inter_range_finite`,
`ncard_minimalPrimes_center_inter_range_le`, `centerRegularImage`, `centerRegularImage_def`,
`mem_centerRegularImage_iff`, `centerRegularImage_comm`, `instOreSetCenterRegularImage`, `rhoMin`,
`rhoMin_def`, `rhoMin_coe`, `radical_bot_center`, `mem_nonZeroDivisors_center_iff`,
`not_centerRegularImage_le_nonZeroDivisors_tfae`, `centerRegularImage_le_nonZeroDivisors_tfae`,
`rhoMin_surjective_tfae`.
-/

public noncomputable section
namespace Papers.arxiv_2312_17299
open scoped nonZeroDivisors
open OreLocalization

private instance instIsPrimeMinimalPrimeVal {A : Type*} [CommSemiring A] (q : minimalPrimes A) :
    q.1.IsPrime := q.2.isPrime

private lemma ideal_exists_mem_of_prod_mem {A ι : Type*} [CommSemiring A] {P : Ideal A}
    (hP : P.IsPrime) {s : Finset ι} {f : ι → A} (hmem : (∏ i ∈ s, f i) ∈ P) :
    ∃ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso; rw [Finset.prod_empty] at hmem
    exact hP.ne_top (P.eq_top_of_isUnit_mem hmem isUnit_one)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hmem
    rcases hP.mem_or_mem hmem with hfa | hprod
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · rcases ih hprod with ⟨i, hi, hfi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

section LemmaA25Sep23
variable {R : Type*} [Ring R] [IsSemiprimeRing R]

variable (R) in
/-- The center $Z(R)$ of any semiprime ring $R$ is reduced. -/
theorem isReduced_center_of_isSemiprimeRing : IsReduced (Subring.center R) := by
  have hsq : ∀ w : Subring.center R, w * w = 0 → w = 0 := fun w hw ↦ by
    apply Subtype.ext
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp ‹_› (w : R)) fun r ↦ ?_
    rw [← Subring.mem_center_iff.mp w.2 r, mul_assoc]
    have hwR : (w : R) * (w : R) = 0 := congr_arg Subtype.val hw
    rw [hwR, mul_zero]
  have hpow2 : ∀ (k : ℕ) (z : Subring.center R), z ^ (2 ^ k) = 0 → z = 0 := by
    intro k; induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz; rw [pow_succ, pow_mul] at hz
      exact ih z (hsq (z ^ (2 ^ k)) (by simpa [sq] using hz))
  exact ⟨fun z ⟨n, hn⟩ ↦ hpow2 n z (pow_eq_zero_of_le (Nat.lt_two_pow_self (n := n)).le hn)⟩

variable (R) in
/-- Lemma (1): the center $Z(R)$ of any semiprime ring $R$ is semiprime. -/
theorem isSemiprimeRing_center_of_isSemiprimeRing : IsSemiprimeRing (Subring.center R) := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]; intro z hz
  have hzz : z ^ 2 = 0 := by rw [sq, ← mul_one z]; simpa only [mul_one] using hz 1
  exact (isReduced_center_of_isSemiprimeRing R).eq_zero z ⟨2, hzz⟩

/-- In a semiprime ring $R$, $\bigcap_{\mathfrak{p} \in \min(R)} (\mathfrak{p} \cap Z(R)) = 0$. -/
theorem iInf_restrictToCenter_minimalPrimes_eq_bot :
    (⨅ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes, restrictToCenter P) = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [Ideal.mem_bot]; apply Subtype.ext
  have hmem : (z : R) ∈ sInf (⊥ : TwoSidedIdeal R).minimalPrimes := by
    rw [TwoSidedIdeal.mem_sInf]; intro P hP
    exact mem_restrictToCenter_iff.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hz P) hP)
  rwa [TwoSidedIdeal.sInf_minimalPrimes_bot_eq_bot, TwoSidedIdeal.mem_bot] at hmem

/-- Every minimal prime of $Z(R)$ is the restriction of a minimal prime of $R$ when
$|\min(R)| < \infty$. -/
theorem minimalPrimes_center_subset_image_restrictToCenter
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    minimalPrimes (Subring.center R) ⊆
      restrictToCenter '' (⊥ : TwoSidedIdeal R).minimalPrimes := by
  classical
  intro q hq
  have hqP : q.IsPrime := hq.isPrime
  have hex : ∃ P ∈ hFin.toFinset, restrictToCenter P ≤ q := by
    by_contra hnone; push Not at hnone
    have hchoose : ∀ P : hFin.toFinset, ∃ z : Subring.center R, z ∈ restrictToCenter P.1 ∧ z ∉ q :=
      fun P ↦ Set.not_subset.mp (hnone P.1 P.2)
    choose z hzP hzq using hchoose
    have hprod_mem : (∏ P ∈ hFin.toFinset.attach, z P) ∈
        ⨅ P₀ ∈ (⊥ : TwoSidedIdeal R).minimalPrimes, restrictToCenter P₀ := by
      rw [Ideal.mem_iInf]; intro P₀; rw [Ideal.mem_iInf]; intro hP₀
      let P₀' : hFin.toFinset := ⟨P₀, hFin.mem_toFinset.mpr hP₀⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem z (Finset.mem_attach _ P₀')
      rw [hc, mul_comm]; exact Ideal.mul_mem_left _ c (hzP P₀')
    rw [iInf_restrictToCenter_minimalPrimes_eq_bot, Ideal.mem_bot] at hprod_mem
    have hq_mem : (∏ P ∈ hFin.toFinset.attach, z P) ∈ q := hprod_mem ▸ q.zero_mem
    obtain ⟨P, _, hzPq⟩ := ideal_exists_mem_of_prod_mem hqP hq_mem
    exact hzq P hzPq
  rcases hex with ⟨P, hPs, hle⟩
  have hPmin : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes := hFin.mem_toFinset.mp hPs
  have hPprime : (restrictToCenter P).IsPrime :=
    restrictToCenter_isPrime (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hPmin)
  exact ⟨P, hPmin, le_antisymm hle (hq.2 ⟨hPprime, bot_le⟩ hle)⟩

/-- If $|\min(R)| < \infty$ in a semiprime ring $R$, then $|\min(Z(R))| < \infty$. -/
theorem minimalPrimes_center_finite (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    (minimalPrimes (Subring.center R)).Finite :=
  (hFin.image restrictToCenter).subset (minimalPrimes_center_subset_image_restrictToCenter hFin)

/-- Stronger unconditional bound $|\min(Z(R))| \le |\min(R)|$. -/
theorem ncard_minimalPrimes_center_le (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    (minimalPrimes (Subring.center R)).ncard ≤ ((⊥ : TwoSidedIdeal R).minimalPrimes).ncard :=
  (Set.ncard_le_ncard (minimalPrimes_center_subset_image_restrictToCenter hFin)
    (hFin.image restrictToCenter)).trans (Set.ncard_image_le hFin)

/-- Lemma (2) (literal form): $\min(Z(R)) \cap \mathrm{im}(\rho_R)$ is finite. -/
theorem minimalPrimes_center_inter_range_finite
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    (minimalPrimes (Subring.center R) ∩
      (PrimeSpectrum.asIdeal '' Set.range (centerRestrict R))).Finite :=
  (minimalPrimes_center_finite hFin).subset Set.inter_subset_left

/-- Lemma (2) (literal form): $|\min(Z(R)) \cap \mathrm{im}(\rho_R)| \le
|\min(R)|$. -/
theorem ncard_minimalPrimes_center_inter_range_le
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    (minimalPrimes (Subring.center R) ∩
      (PrimeSpectrum.asIdeal '' Set.range (centerRestrict R))).ncard ≤
      ((⊥ : TwoSidedIdeal R).minimalPrimes).ncard :=
  (Set.ncard_le_ncard Set.inter_subset_left (minimalPrimes_center_finite hFin)).trans
    (ncard_minimalPrimes_center_le hFin)
end LemmaA25Sep23

section PropositionsC25AndB25
section CenterRegularDefs
variable {R : Type*} [Ring R]

variable (R) in
/-- Multiplicative submonoid $\mathcal{C}_{Z(R)} \subseteq R$ of regular elements of $Z(R)$. -/
def centerRegularImage : Submonoid R :=
  (Subring.center R)⁰.map (Subring.center R).subtype

theorem centerRegularImage_def :
    centerRegularImage R = (Subring.center R)⁰.map (Subring.center R).subtype := by
  unfold centerRegularImage; rfl

@[simp, grind =] theorem mem_centerRegularImage_iff {x : R} :
    x ∈ centerRegularImage R ↔ ∃ z ∈ (Subring.center R)⁰, (z : R) = x := by
  simp [centerRegularImage_def]

theorem centerRegularImage_comm {s : R} (hs : s ∈ centerRegularImage R) (r : R) :
    r * s = s * r := by
  rcases mem_centerRegularImage_iff.mp hs with ⟨z, _, rfl⟩
  exact Subring.mem_center_iff.mp z.2 r

/-- Canonical `OreSet` instance on `centerRegularImage R`. -/
scoped instance instOreSetCenterRegularImage : OreSet (centerRegularImage R) :=
  oreSetOfCentral (fun _ hs ↦ centerRegularImage_comm hs)

/-- Restricted map $\rho_{R, \min} : \min(R) \to \min(Z(R))$ when well-defined. -/
def rhoMin (h : ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
    restrictToCenter P ∈ minimalPrimes (Subring.center R))
    (P : (⊥ : TwoSidedIdeal R).minimalPrimes) : minimalPrimes (Subring.center R) :=
  ⟨restrictToCenter P.1, h P.1 P.2⟩

theorem rhoMin_def (h : ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
    restrictToCenter P ∈ minimalPrimes (Subring.center R))
    (P : (⊥ : TwoSidedIdeal R).minimalPrimes) :
    rhoMin h P = ⟨restrictToCenter P.1, h P.1 P.2⟩ := by
  unfold rhoMin; rfl

@[simp] theorem rhoMin_coe (h : ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
    restrictToCenter P ∈ minimalPrimes (Subring.center R))
    (P : (⊥ : TwoSidedIdeal R).minimalPrimes) :
    (rhoMin h P : Ideal (Subring.center R)) = restrictToCenter P.1 := by
  rw [rhoMin_def]
end CenterRegularDefs

section SemiprimeCriteria
variable {R : Type*} [Ring R] [IsSemiprimeRing R]

/-- In a semiprime ring $R$, the nilradical of $Z(R)$ is $\bot$. -/
theorem radical_bot_center : (⊥ : Ideal (Subring.center R)).radical = ⊥ := by
  rw [eq_bot_iff]; rintro z ⟨n, hn⟩
  rw [Ideal.mem_bot] at hn ⊢
  exact (isReduced_center_of_isSemiprimeRing R).eq_zero z ⟨n, hn⟩

/-- In a semiprime ring $R$, $\mathcal{C}_{Z(R)} = Z(R) \setminus \bigcup_{\mathfrak{q} \in
\min(Z(R))} \mathfrak{q}$. -/
theorem mem_nonZeroDivisors_center_iff {z : Subring.center R} :
    z ∈ (Subring.center R)⁰ ↔ ∀ q ∈ minimalPrimes (Subring.center R), z ∉ q := by
  have hunion := Ideal.iUnion_minimalPrimes (I := (⊥ : Ideal (Subring.center R)))
  rw [radical_bot_center] at hunion
  have hmem := Set.ext_iff.mp hunion z
  simp only [Ideal.mem_bot, Set.mem_ofPred] at hmem
  rw [mem_nonZeroDivisors_iff_right]
  refine ⟨fun hz q hq hzq ↦ ?_, fun hnot y hyz ↦ by_contra fun hy0 ↦ ?_⟩
  · rcases hmem.mp (Set.mem_biUnion hq hzq) with ⟨y, hy0, hzy⟩
    exact hy0 (hz y (mul_comm z y ▸ hzy))
  · obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp (hmem.mpr ⟨y, hy0, mul_comm y z ▸ hyz⟩)
    exact hnot q hq hzq

/-- Proposition  (`main.tex:2829-2838`): 3-way equivalence characterizing when
$\rho_{R, \min}$ fails to be well-defined. -/
theorem not_centerRegularImage_le_nonZeroDivisors_tfae
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    [¬ centerRegularImage R ≤ R⁰,
     ∃ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
       ¬ Disjoint (P : Set R) (centerRegularImage R : Set R),
     ¬ ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
       restrictToCenter P ∈ minimalPrimes (Subring.center R)].TFAE := by
  tfae_have 1 → 2 := fun hnot ↦ by
    obtain ⟨c, hcC, hcR⟩ := Set.not_subset.mp hnot
    rcases mem_centerRegularImage_iff.mp hcC with ⟨z, hz, rfl⟩
    have hex : ∃ r : R, r ≠ 0 ∧ (z : R) * r = 0 := by
      rw [SetLike.mem_coe, mem_nonZeroDivisors_iff] at hcR; push Not at hcR
      by_cases h1 : ∃ x : R, (z : R) * x = 0 ∧ x ≠ 0
      · rcases h1 with ⟨r, hzr, hr0⟩; exact ⟨r, hr0, hzr⟩
      · push Not at h1; rcases hcR h1 with ⟨r, hrz, hr0⟩
        exact ⟨r, hr0, (Subring.mem_center_iff.mp z.2 r).symm.trans hrz⟩
    rcases hex with ⟨r, hr0, hzr⟩
    have hrsInf : r ∉ sInf (⊥ : TwoSidedIdeal R).minimalPrimes := by
      rw [TwoSidedIdeal.sInf_minimalPrimes_bot_eq_bot, TwoSidedIdeal.mem_bot]; exact hr0
    rw [TwoSidedIdeal.mem_sInf] at hrsInf; push Not at hrsInf
    rcases hrsInf with ⟨P, hP, hrP⟩
    have hzP : (z : R) ∈ P := by
      refine ((TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP).mem_or_mem_of_forall_mul_mul_mem
        fun x ↦ ?_).resolve_right hrP
      rw [← Subring.mem_center_iff.mp z.2 x, mul_assoc, hzr, mul_zero]; exact P.zero_mem
    exact ⟨P, hP, Set.not_disjoint_iff.mpr ⟨(z : R), hzP, hcC⟩⟩
  tfae_have 2 → 3 := fun ⟨P, hP, hndisj⟩ hall ↦ by
    rcases Set.not_disjoint_iff.mp hndisj with ⟨c, hcP, hcC⟩
    rcases mem_centerRegularImage_iff.mp hcC with ⟨z, hz, rfl⟩
    exact mem_nonZeroDivisors_center_iff.mp hz (restrictToCenter P) (hall P hP)
      (mem_restrictToCenter_iff.mpr hcP)
  tfae_have 3 → 2 := fun hnot ↦ by
    push Not at hnot; rcases hnot with ⟨P, hP, hnotMin⟩
    have hqP : (restrictToCenter P).IsPrime :=
      restrictToCenter_isPrime (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP)
    have hnotSub : ¬ ((restrictToCenter P : Set (Subring.center R)) ⊆
        ⋃ q ∈ minimalPrimes (Subring.center R), (q : Set (Subring.center R))) := fun hsub ↦ by
      have hex := (Ideal.subset_union_prime_finite (minimalPrimes_center_finite hFin)
        (f := id) (restrictToCenter P) (restrictToCenter P)
        (fun q hq _ _ ↦ hq.isPrime)).mp hsub
      rcases hex with ⟨q, hq, hPq⟩
      have hEq : restrictToCenter P = q := le_antisymm hPq (hq.2 ⟨hqP, bot_le⟩ hPq)
      exact hnotMin (hEq ▸ hq)
    obtain ⟨z, hzP, hnotU⟩ := Set.not_subset.mp hnotSub
    have hz0 : z ∈ (Subring.center R)⁰ := mem_nonZeroDivisors_center_iff.mpr fun q hq hzq ↦
      hnotU (Set.mem_biUnion hq hzq)
    exact ⟨P, hP, Set.not_disjoint_iff.mpr
      ⟨(z : R), mem_restrictToCenter_iff.mp hzP, mem_centerRegularImage_iff.mpr ⟨z, hz0, rfl⟩⟩⟩
  tfae_have 2 → 1 := fun ⟨P, hP, hndisj⟩ hle ↦ by
    rcases Set.not_disjoint_iff.mp hndisj with ⟨c, hcP, hcC⟩
    have hne : sInf ((⊥ : TwoSidedIdeal R).minimalPrimes \ {P}) ≠ ⊥ :=
      (TwoSidedIdeal.isIrredundant_iff.mp (IsSemiprimeRing.isIrredundant_minimalPrimes hFin)).2.2
        P hP
    have hex : ∃ r ∈ sInf ((⊥ : TwoSidedIdeal R).minimalPrimes \ {P}), r ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (eq_bot_iff.mpr fun r hr ↦ by rw [TwoSidedIdeal.mem_bot]; exact hall r hr)
    rcases hex with ⟨r, hr, hr0⟩
    have hcr : c * r ∈ sInf (⊥ : TwoSidedIdeal R).minimalPrimes := by
      rw [TwoSidedIdeal.mem_sInf]; intro Q hQ
      by_cases hQP : Q = P
      · subst hQP; exact Q.mul_mem_right c r hcP
      · rw [TwoSidedIdeal.mem_sInf] at hr
        exact Q.mul_mem_left c r (hr Q ⟨hQ, hQP⟩)
    rw [TwoSidedIdeal.sInf_minimalPrimes_bot_eq_bot, TwoSidedIdeal.mem_bot] at hcr
    exact hr0 ((mem_nonZeroDivisors_iff.mp (hle hcC)).1 r hcr)
  tfae_finish

/-- Proposition  (`main.tex:1615-1626`): positive 3-way equivalence for
$\rho_{R, \min}$ being well-defined. -/
theorem centerRegularImage_le_nonZeroDivisors_tfae
    (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    [centerRegularImage R ≤ R⁰,
     ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
       Disjoint (P : Set R) (centerRegularImage R : Set R),
     ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
       restrictToCenter P ∈ minimalPrimes (Subring.center R)].TFAE := by
  have hneg := not_centerRegularImage_le_nonZeroDivisors_tfae (R := R) hFin
  tfae_have 1 ↔ 2 := by
    have h12 := hneg.out 1 2
    exact ⟨fun h1 P hP ↦ by_contra fun hnd ↦ (h12.mpr ⟨P, hP, hnd⟩) h1,
      fun h2 ↦ by_contra fun hn1 ↦ by obtain ⟨P, hP, hnd⟩ := h12.mp hn1; exact hnd (h2 P hP)⟩
  tfae_have 1 ↔ 3 := by
    have h13 := hneg.out 1 3
    exact ⟨fun h1 ↦ by_contra fun hn3 ↦ (h13.mpr hn3) h1,
      fun h3 ↦ by_contra fun hn1 ↦ (h13.mp hn1) h3⟩
  tfae_finish

/-- Proposition  (`main.tex:1633-1646`, `2858-2868`): 4-way equivalence for
$\rho_{R, \min}$ being well-defined and surjective. -/
theorem rhoMin_surjective_tfae (hFin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) :
    [centerRegularImage R ≤ R⁰,
     ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
       Disjoint (P : Set R) (centerRegularImage R : Set R),
     ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
       restrictToCenter P ∈ minimalPrimes (Subring.center R),
     ∃ h : ∀ P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
       restrictToCenter P ∈ minimalPrimes (Subring.center R),
       Function.Surjective (rhoMin h)].TFAE := by
  have hpos := centerRegularImage_le_nonZeroDivisors_tfae (R := R) hFin
  tfae_have 1 ↔ 2 := hpos.out 1 2
  tfae_have 1 ↔ 3 := hpos.out 1 3
  tfae_have 3 → 4 := fun h3 ↦ ⟨h3, fun ⟨q, hq⟩ ↦ by
    rcases minimalPrimes_center_subset_image_restrictToCenter hFin hq with ⟨P, hP, rfl⟩
    exact ⟨⟨P, hP⟩, Subtype.ext (rhoMin_coe h3 ⟨P, hP⟩)⟩⟩
  tfae_have 4 → 3 := fun ⟨h3, _⟩ ↦ h3
  tfae_finish
end SemiprimeCriteria
end PropositionsC25AndB25

end Papers.arxiv_2312_17299
