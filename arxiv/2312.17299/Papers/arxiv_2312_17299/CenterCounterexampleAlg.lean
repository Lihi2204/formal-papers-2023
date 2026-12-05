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

public import Mathlib.Algebra.MvPolynomial.Variables
public import Papers.arxiv_2312_17299.CenterCounterexampleModel

/-!
# Minimal Prime Spectrum and Center of $A_n$ and $A_\infty$ (`arXiv:2312.17299v1`)

Semiprimeness, minimal prime classification, uncountability of $\min(A_\infty)$, and center /
restriction characterizations (, `main.tex:1603-1610`, `2784-2808`) from V. V.
Bavula, *The minimal primes of localizations of rings* (`arXiv:2312.17299v1`).

## Main declarations

`comap_bavulaGenIncludeRightHom_minimalPrime`, `bavulaGenMinimalPrime_le_iff`,
`bavulaGenMinimalPrime_injective`, `iInf_bavulaGenMinimalPrime_eq_bot`,
`instIsSemiprimeRingBavulaGenAlg`, `isSemiprimeRing_bavulaCenterCounterexampleAlg`,
`minimalPrimes_bavulaGenAlg`, `minimalPrimes_bavulaCenterCounterexampleAlg`,
`setEquivMinimalPrimesBavulaGenAlg`, `setEquivMinimalPrimesBavulaCenterCounterexampleAlg`,
`ncard_minimalPrimes_bavulaGenAlg_fin`, `ncard_minimalPrimes_bavulaCenterCounterexampleAlg_fin`,
`not_countable_minimalPrimes_bavulaCenterCounterexampleAlg_nat`, `countable_bavulaGenAlg`,
`countable_bavulaCenterCounterexampleAlg_nat`, `not_isDomain_bavulaCenterCounterexampleAlg`,
`center_bavulaGenAlg_eq_range`, `centerBavulaGenAlgEquivMvPolynomial`,
`center_bavulaCenterCounterexampleAlg_eq_range`,
`centerBavulaCenterCounterexampleAlgEquiv`, `restrictToCenter_bavulaMinimalPrime`,
`center_bavulaExtraVarAlg_eq_range`, `centerBavulaExtraVarAlgEquiv`,
`restrictToCenter_bavulaExtraVarMinimalPrime`,
`exists_minimalPrime_restrictToCenter_notMem_bavulaExtraVarAlg`,
`bavulaFiniteCenterWitness`, `bavulaFiniteCenterWitness_mem_center`,
`bavulaFiniteCenterWitness_notMem_range_includeRight`.

## Formalization notes

In (4, 5) (`main.tex:2794-2795`), for $1 \le m = n < \infty$,
$x_1 \prod_{j \neq 1} z_j \in Z(A_n) \setminus P_n$ (`bavulaFiniteCenterWitness`, disproved in
`ErrataDisproofs.lean`); Parts (4, 5) hold for `[Infinite ι]` ($n = \infty$) and for $m \ge n + 2$
(`bavulaExtraVarAlg`). See `Papers/arxiv_2312_17299/README.md`.
-/

public noncomputable section
namespace Papers.arxiv_2312_17299
open scoped MonoidAlgebra

section KillProjection
variable {K : Type*} [Field K] {α ι : Type*} {emb : ι → α}

variable (K ι) in
private def killPolyHom (I : Set ι) :
    MvPolynomial ι K →ₐ[K] MvPolynomial ι K := by
  classical exact MvPolynomial.aeval fun j ↦ if j ∈ I then MvPolynomial.X j else 0

private lemma mem_span_compl_of_killPolyHom_eq_zero {I : Set ι} {p : MvPolynomial ι K}
    (hp : killPolyHom K ι I p = 0) : p ∈ Ideal.span (MvPolynomial.X '' Iᶜ) := by
  classical
  let J := Ideal.span (MvPolynomial.X '' Iᶜ : Set (MvPolynomial ι K))
  let πJ := Ideal.Quotient.mkₐ K J
  have hπ : πJ.comp (killPolyHom K ι I) = πJ := by
    ext j; simp only [AlgHom.comp_apply, killPolyHom, MvPolynomial.aeval_X]
    by_cases hj : j ∈ I
    · simp [hj]
    · simp only [hj, ↓reduceIte, map_zero]; symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
  have h0 : Ideal.Quotient.mk J p = 0 := by
    rw [← Ideal.Quotient.mkₐ_eq_mk K J]
    simpa only [AlgHom.comp_apply, hp, map_zero] using (AlgHom.congr_fun hπ p).symm
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

variable (K α ι emb) in
private def killMonoidHom (I : Set ι) :
    (MvPolynomial ι K)[FreeMonoid α] →ₐ[K] (MvPolynomial ι K)[FreeMonoid α] := by
  classical
  exact MonoidAlgebra.liftNCAlgHom
    (((MonoidAlgebra.singleOneAlgHom :
      MvPolynomial ι K →ₐ[MvPolynomial ι K] (MvPolynomial ι K)[FreeMonoid α]).restrictScalars
      K).comp (killPolyHom K ι I))
    (FreeMonoid.lift fun a ↦ if a ∈ (emb '' I)ᶜ then
      MonoidAlgebra.of (MvPolynomial ι K) (FreeMonoid α) (.of a) else 0)
    (fun p y ↦ Algebra.commutes (killPolyHom K ι I p) _)

private lemma killMonoidHom_coeff_single (I : Set ι) (v w : FreeMonoid α) (p : MvPolynomial ι K)
    [DecidablePred (· ∈ (emb '' I)ᶜ)] [DecidableEq (FreeMonoid α)] :
    (killMonoidHom K α ι emb I (MonoidAlgebra.single v p)).coeff w =
      if (∀ a ∈ v.toList, a ∈ (emb '' I)ᶜ) ∧ v = w then killPolyHom K ι I p else 0 := by
  classical
  have hp1 : killMonoidHom K α ι emb I (MonoidAlgebra.single 1 p) =
      MonoidAlgebra.single 1 (killPolyHom K ι I p) := by
    change MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single 1 p) = _
    rw [MonoidAlgebra.liftNC_single, map_one, mul_one]; rfl
  have hv1 : ∀ l : List α, killMonoidHom K α ι emb I
      (MonoidAlgebra.single (FreeMonoid.ofList l) 1) =
      if ∀ a ∈ l, a ∈ (emb '' I)ᶜ then MonoidAlgebra.single (FreeMonoid.ofList l) 1 else 0 := by
    intro l; induction l with
    | nil =>
      change killMonoidHom K α ι emb I 1 = if ∀ a ∈ ([] : List α), _ then 1 else 0
      rw [map_one]; simp
    | cons a l ih =>
      have hmul : MonoidAlgebra.single (FreeMonoid.ofList (a :: l)) (1 : MvPolynomial ι K) =
          MonoidAlgebra.single (FreeMonoid.of a) 1 *
            MonoidAlgebra.single (FreeMonoid.ofList l) 1 := by
        change MonoidAlgebra.single (FreeMonoid.of a * FreeMonoid.ofList l) 1 = _
        rw [MonoidAlgebra.single_mul_single, mul_one]
      have ha1 : killMonoidHom K α ι emb I (MonoidAlgebra.single (FreeMonoid.of a) 1) =
          if a ∈ (emb '' I)ᶜ then MonoidAlgebra.single (FreeMonoid.of a) 1 else 0 := by
        change MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single (FreeMonoid.of a) 1) = _
        rw [MonoidAlgebra.liftNC_single, FreeMonoid.lift_eval_of]
        change MonoidAlgebra.single 1 (killPolyHom K ι I 1) * _ = _
        rw [map_one, ← MonoidAlgebra.one_def, one_mul]; simp [MonoidAlgebra.of_apply]
      rw [hmul, map_mul, ha1, ih]
      by_cases ha : a ∈ (emb '' I)ᶜ <;> by_cases hl : ∀ b ∈ l, b ∈ (emb '' I)ᶜ <;>
        simp only [ha, hl, ↓reduceIte, zero_mul, mul_zero]
      · split_ifs with hall
        · rw [← hmul]
        · exact absurd (List.forall_mem_cons.mpr ⟨ha, hl⟩) hall
      · split_ifs with hall
        · exact absurd (List.forall_mem_cons.mp hall).2 hl
        · rfl
      · split_ifs with hall
        · exact absurd (List.forall_mem_cons.mp hall).1 ha
        · rfl
      · split_ifs with hall
        · exact absurd (List.forall_mem_cons.mp hall).1 ha
        · rfl
  have hvp : MonoidAlgebra.single v p = MonoidAlgebra.single 1 p * MonoidAlgebra.single v 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have hv' := hv1 v.toList; rw [FreeMonoid.ofList_toList] at hv'
  rw [hvp, map_mul, hp1, hv']
  split_ifs with h₁ h₂ h₂
  · rw [MonoidAlgebra.single_mul_single, one_mul, mul_one, h₂.2, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  · rw [MonoidAlgebra.single_mul_single, one_mul, mul_one, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (fun h ↦ h₂ ⟨h₁, h.symm⟩)]
  · exfalso; exact h₁ h₂.1
  · rw [mul_zero, MonoidAlgebra.coeff_zero]; rfl

variable (K α ι emb) in
private def barKillHom (I : Set ι) :
    BavulaGenAlg K α ι emb →+* (MvPolynomial ι K)[FreeMonoid α] :=
  (quotientLiftRingHom (wordRelIdeal K α ι emb) (killMonoidHom K α ι emb I).toRingHom (fun b hb ↦ by
    classical
    rw [← MonoidAlgebra.sum_coeff_single b, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    ext w m
    change ((killMonoidHom K α ι emb I (MonoidAlgebra.single v (b.coeff v))).coeff w).coeff m = 0
    rw [killMonoidHom_coeff_single]
    split_ifs with hcond
    · have hkill : killPolyHom K ι I (b.coeff v) = 0 := by
        refine Submodule.span_induction (hx := mem_wordRelIdeal_iff.mp hb v) (fun _ hx ↦ ?_)
          (map_zero _) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
          (fun _ _ _ h₁ ↦ by rw [smul_eq_mul, map_mul, h₁, mul_zero])
        rcases hx with ⟨i, hi, rfl⟩
        have hnotI : i ∉ I := fun hiI ↦ hcond.1 (emb i) hi ⟨i, hiI, rfl⟩
        simp [killPolyHom, hnotI]
      simp [hkill]
    · simp)).comp (bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb).toRingHom

private lemma bavulaGenMinimalPrime_le_ker_barKillHom (I : Set ι) :
    bavulaGenMinimalPrime K α ι emb I ≤ TwoSidedIdeal.ker (barKillHom K α ι emb I) := by
  classical
  rw [bavulaGenMinimalPrime_def, TwoSidedIdeal.span_le]
  rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker] <;>
    ext w m
  · simp only [barKillHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      bavulaGenAlgEquivMonoidAlgebraQuot_X, quotientLiftRingHom_mk, AlgHom.toRingHom_eq_coe,
      MonoidAlgebra.coeff_zero]
    rw [killMonoidHom_coeff_single]
    split_ifs with hcond
    · exact absurd ⟨i, hi, rfl⟩ (hcond.1 (emb i) (by simp))
    · simp
  · rw [bavulaGenZ_def]
    simp only [barKillHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      bavulaGenAlgEquivMonoidAlgebraQuot_includeRight, quotientLiftRingHom_mk,
      AlgHom.toRingHom_eq_coe, MonoidAlgebra.coeff_zero]
    rw [killMonoidHom_coeff_single]
    have hz0 : killPolyHom K ι I (MvPolynomial.X j) = 0 := by
      rw [killPolyHom, MvPolynomial.aeval_X]; split_ifs with h
      · exact absurd h hj
      · rfl
    simp [hz0]

variable (K α ι emb) in
/-- Preimage of $\mathfrak{p}_I$ in $P_\iota$ is unconditionally $(z_j)_{j \in I^c}$. -/
theorem comap_bavulaGenIncludeRightHom_minimalPrime (I : Set ι) :
    (bavulaGenMinimalPrime K α ι emb I).asIdeal.comap (bavulaGenIncludeRightHom K α ι emb) =
      Ideal.span (MvPolynomial.X '' Iᶜ) := by
  classical
  refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
  · have hker := bavulaGenMinimalPrime_le_ker_barKillHom I
      (TwoSidedIdeal.mem_asIdeal.mp (Ideal.mem_comap.mp hp))
    rw [TwoSidedIdeal.mem_ker] at hker
    have hc := congr_arg (fun z ↦ z.coeff 1) hker
    simp only [barKillHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      bavulaGenAlgEquivMonoidAlgebraQuot_includeRight, quotientLiftRingHom_mk,
      AlgHom.toRingHom_eq_coe, MonoidAlgebra.coeff_zero] at hc
    rw [killMonoidHom_coeff_single] at hc
    have hc' : killPolyHom K ι I p = 0 := by
      split_ifs at hc with hcond
      · exact hc
      · exfalso; exact hcond ⟨by simp, rfl⟩
    exact mem_span_compl_of_killPolyHom_eq_zero hc'
  · rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal, ← bavulaGenZ_def,
      bavulaGenMinimalPrime_def]
    exact TwoSidedIdeal.subset_span (Or.inr ⟨j, hj, rfl⟩)

theorem bavulaGenMinimalPrime_le_iff (hemb : Function.Injective emb) {I J : Set ι} :
    bavulaGenMinimalPrime K α ι emb I ≤ bavulaGenMinimalPrime K α ι emb J ↔ I = J := by
  classical
  refine ⟨fun hle ↦ Set.Subset.antisymm (fun i hiI ↦ by_contra fun hiJ ↦ ?_)
      (fun j hjJ ↦ by_contra fun hjI ↦ ?_), fun h ↦ by rw [h]⟩
  · have hmemI : bavulaGenX K α ι emb (emb i) ∈ bavulaGenMinimalPrime K α ι emb I := by
      rw [bavulaGenMinimalPrime_def]; exact TwoSidedIdeal.subset_span (Or.inl ⟨i, hiI, rfl⟩)
    have hker := bavulaGenMinimalPrime_le_ker_barKillHom J (hle hmemI)
    rw [TwoSidedIdeal.mem_ker] at hker
    have hc := congr_arg (fun z ↦ z.coeff (FreeMonoid.of (emb i))) hker
    simp only [barKillHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      bavulaGenAlgEquivMonoidAlgebraQuot_X, quotientLiftRingHom_mk, AlgHom.toRingHom_eq_coe,
      MonoidAlgebra.coeff_zero] at hc
    rw [killMonoidHom_coeff_single] at hc
    split_ifs at hc with hcond
    · rw [map_one] at hc; exact one_ne_zero hc
    · refine hcond ⟨fun a ha ↦ ?_, rfl⟩
      rw [FreeMonoid.toList_of, List.mem_singleton] at ha; subst ha
      rintro ⟨i', hi', hEq⟩; exact hiJ (hemb hEq ▸ hi')
  · have hmemI : bavulaGenZ K α ι emb j ∈ bavulaGenMinimalPrime K α ι emb I := by
      rw [bavulaGenMinimalPrime_def]; exact TwoSidedIdeal.subset_span (Or.inr ⟨j, hjI, rfl⟩)
    have hz : MvPolynomial.X j ∈
        (bavulaGenMinimalPrime K α ι emb J).asIdeal.comap (bavulaGenIncludeRightHom K α ι emb) := by
      rw [Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal, ← bavulaGenZ_def]; exact hle hmemI
    rw [comap_bavulaGenIncludeRightHom_minimalPrime] at hz
    have hkill : MvPolynomial.aeval (fun k : ι ↦ if k = j then (1 : K) else 0)
        (MvPolynomial.X j : MvPolynomial ι K) = 0 := by
      refine Submodule.span_induction (hx := hz) (fun _ hp ↦ ?_) (map_zero _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
        (fun _ _ _ h₁ ↦ by rw [smul_eq_mul, map_mul, h₁, mul_zero])
      rcases hp with ⟨k, hkJ, rfl⟩
      have hkj : k ≠ j := fun hEq ↦ hkJ (hEq ▸ hjJ); simp [hkj]
    simp at hkill

theorem bavulaGenMinimalPrime_injective (hemb : Function.Injective emb) :
    Function.Injective (bavulaGenMinimalPrime K α ι emb) :=
  fun _ _ h ↦ (bavulaGenMinimalPrime_le_iff hemb).mp h.le

/-- The intersection $\bigcap_I \mathfrak{p}_I$ is zero, so `BavulaGenAlg` is semiprime. -/
theorem iInf_bavulaGenMinimalPrime_eq_bot :
    (⨅ I : Set ι, bavulaGenMinimalPrime K α ι emb I) = ⊥ := by
  classical
  rw [eq_bot_iff]; intro x hx; rw [TwoSidedIdeal.mem_bot]
  obtain ⟨m, hm⟩ := TwoSidedIdeal.Quotient.mk_surjective (wordRelIdeal K α ι emb)
    (bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb x)
  suffices hm_mem : m ∈ wordRelIdeal K α ι emb by
    apply (bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb).injective
    rw [← hm, map_zero, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hm_mem
  rw [mem_wordRelIdeal_iff]; intro w
  let I : Set ι := {j | emb j ∉ w.toList}
  have hzero : killMonoidHom K α ι emb I m = 0 := by
    have hxI := bavulaGenMinimalPrime_le_ker_barKillHom I ((TwoSidedIdeal.mem_iInf _).mp hx I)
    rw [TwoSidedIdeal.mem_ker] at hxI; simpa [barKillHom, ← hm] using hxI
  let coeffHom : (MvPolynomial ι K)[FreeMonoid α] →+ MvPolynomial ι K :=
    { toFun := fun z ↦ z.coeff w, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum : (killMonoidHom K α ι emb I m).coeff w = killPolyHom K ι I (m.coeff w) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single m, Finsupp.sum, map_sum]
    change coeffHom (∑ v ∈ m.coeff.support,
      killMonoidHom K α ι emb I (MonoidAlgebra.single v (m.coeff v))) = _
    rw [map_sum]
    change ∑ v ∈ m.coeff.support,
      (killMonoidHom K α ι emb I (MonoidAlgebra.single v (m.coeff v))).coeff w = _
    simp_rw [killMonoidHom_coeff_single]
    have hcongr : ∀ v ∈ m.coeff.support,
        (if (∀ a ∈ v.toList, a ∈ (emb '' I)ᶜ) ∧ v = w then killPolyHom K ι I (m.coeff v) else 0) =
        if v = w then killPolyHom K ι I (m.coeff v) else 0 := fun v _ ↦ by
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd h₁.2 h₂
      · subst h₂
        exfalso; refine h₁ ⟨fun a ha ↦ ?_, rfl⟩
        rintro ⟨j, hjI, rfl⟩; exact hjI ha
      · rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    by_cases hw_supp : w ∈ m.coeff.support
    · simp [hw_supp]
    · simp [hw_supp, Finsupp.notMem_support_iff.mp hw_supp]
  rw [hzero, MonoidAlgebra.coeff_zero] at hsum
  have hcompl : Iᶜ = {i : ι | emb i ∈ w.toList} := by ext j; simp [I]
  exact hcompl ▸ mem_span_compl_of_killPolyHom_eq_zero hsum.symm
end KillProjection

section SemiprimeAndSpectrum
variable {K : Type*} [Field K] {α ι : Type*} {emb : ι → α}

variable (K α ι emb) in
/-- `BavulaGenAlg K α ι emb` is always a semiprime ring. -/
scoped instance instIsSemiprimeRingBavulaGenAlg : IsSemiprimeRing (BavulaGenAlg K α ι emb) := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]; intro x hx
  have hmem : x ∈ ⨅ I : Set ι, bavulaGenMinimalPrime K α ι emb I :=
    (TwoSidedIdeal.mem_iInf _).mpr fun I ↦
      ((bavulaGenMinimalPrime_isPrime K α ι emb I).mem_or_mem_of_forall_mul_mul_mem fun r ↦ by
        rw [hx r]; exact (bavulaGenMinimalPrime K α ι emb I).zero_mem).elim id id
  rwa [iInf_bavulaGenMinimalPrime_eq_bot, TwoSidedIdeal.mem_bot] at hmem

variable (K ι) in
theorem isSemiprimeRing_bavulaCenterCounterexampleAlg :
    IsSemiprimeRing (bavulaCenterCounterexampleAlg K ι) := inferInstance

/-- Lemma (1): $\min(A) = \{\mathfrak{p}_I \mid I \subseteq \iota\}$. -/
theorem minimalPrimes_bavulaGenAlg (hemb : Function.Injective emb) :
    (⊥ : TwoSidedIdeal (BavulaGenAlg K α ι emb)).minimalPrimes =
      Set.range (bavulaGenMinimalPrime K α ι emb) := by
  have hsub : ∀ P ∈ (⊥ : TwoSidedIdeal (BavulaGenAlg K α ι emb)).minimalPrimes,
      P ∈ Set.range (bavulaGenMinimalPrime K α ι emb) := by
    intro P hP
    have hPrime := TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP
    let I : Set ι := {i | bavulaGenX K α ι emb (emb i) ∈ P}
    have hle : bavulaGenMinimalPrime K α ι emb I ≤ P := by
      rw [bavulaGenMinimalPrime_def, TwoSidedIdeal.span_le]
      rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · refine (hPrime.mem_or_mem_of_forall_mul_mul_mem fun r ↦ ?_).resolve_left hj
        have hcomm : r * bavulaGenZ K α ι emb j = bavulaGenZ K α ι emb j * r := by
          rw [bavulaGenZ_def]; exact (bavulaGenIncludeRightHom_comm (MvPolynomial.X j) r).symm
        rw [mul_assoc, hcomm, ← mul_assoc, bavulaGenX_mul_bavulaGenZ, zero_mul]
        exact P.zero_mem
    exact ⟨I, le_antisymm hle (hP.2 ⟨bavulaGenMinimalPrime_isPrime K α ι emb I, bot_le⟩ hle)⟩
  ext P; refine ⟨hsub P, ?_⟩
  rintro ⟨I, rfl⟩
  refine ⟨⟨bavulaGenMinimalPrime_isPrime K α ι emb I, bot_le⟩, fun Q hQ hle ↦ ?_⟩
  obtain ⟨P₀, hP₀, hP₀Q⟩ := TwoSidedIdeal.exists_mem_minimalPrimes_le hQ.1 bot_le
  obtain ⟨J, hJ⟩ := hsub P₀ hP₀; subst hJ
  exact ((bavulaGenMinimalPrime_le_iff hemb).mp (hP₀Q.trans hle)) ▸ hP₀Q

variable (K ι) in
/-- Lemma (1): $\min(A_\iota) = \{\mathfrak{p}_I \mid I \subseteq \iota\}$. -/
theorem minimalPrimes_bavulaCenterCounterexampleAlg :
    (⊥ : TwoSidedIdeal (bavulaCenterCounterexampleAlg K ι)).minimalPrimes =
      Set.range (bavulaMinimalPrime K (ι := ι)) :=
  minimalPrimes_bavulaGenAlg Function.injective_id

variable (K) in
/-- Explicit bijection $\mathcal{P}(\iota) \simeq \min(A)$ ((1)). -/
def setEquivMinimalPrimesBavulaGenAlg (hemb : Function.Injective emb) :
    Set ι ≃ (⊥ : TwoSidedIdeal (BavulaGenAlg K α ι emb)).minimalPrimes :=
  Equiv.ofBijective
    (fun I ↦ ⟨bavulaGenMinimalPrime K α ι emb I, by
      rw [minimalPrimes_bavulaGenAlg hemb]; exact ⟨I, rfl⟩⟩)
    ⟨fun _ _ h ↦ bavulaGenMinimalPrime_injective hemb (congr_arg Subtype.val h),
     fun ⟨P, hP⟩ ↦ by
       rw [minimalPrimes_bavulaGenAlg hemb] at hP; rcases hP with ⟨I, rfl⟩; exact ⟨I, rfl⟩⟩

variable (K ι) in
/-- Explicit bijection $\mathcal{P}(\iota) \simeq \min(A_\iota)$ ((1)). -/
def setEquivMinimalPrimesBavulaCenterCounterexampleAlg :
    Set ι ≃ (⊥ : TwoSidedIdeal (bavulaCenterCounterexampleAlg K ι)).minimalPrimes :=
  setEquivMinimalPrimesBavulaGenAlg K Function.injective_id

/-- For $\iota = \mathrm{Fin}\,n$, $|\min(A_n)| = 2^n$ ((1)). -/
theorem ncard_minimalPrimes_bavulaGenAlg_fin {n : ℕ} {emb' : Fin n → α}
    (hemb : Function.Injective emb') :
    ((⊥ : TwoSidedIdeal (BavulaGenAlg K α (Fin n) emb')).minimalPrimes).ncard = 2 ^ n := by
  rw [minimalPrimes_bavulaGenAlg hemb, ← Set.image_univ,
    Set.ncard_image_of_injective _ (bavulaGenMinimalPrime_injective hemb),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

variable (K) in
theorem ncard_minimalPrimes_bavulaCenterCounterexampleAlg_fin (n : ℕ) :
    ((⊥ : TwoSidedIdeal (bavulaCenterCounterexampleAlg K (Fin n))).minimalPrimes).ncard = 2 ^ n :=
  ncard_minimalPrimes_bavulaGenAlg_fin Function.injective_id

variable (K) in
/-- Lemma (3): $\min(A_\infty)$ is uncountable. -/
theorem not_countable_minimalPrimes_bavulaCenterCounterexampleAlg_nat :
    ¬ ((⊥ : TwoSidedIdeal (bavulaCenterCounterexampleAlg K ℕ)).minimalPrimes).Countable := by
  rw [Set.countable_iff_exists_surjective ⟨bavulaMinimalPrime K ∅, by
    rw [minimalPrimes_bavulaCenterCounterexampleAlg]; exact ⟨∅, rfl⟩⟩]
  rintro ⟨f, hf⟩
  let e := setEquivMinimalPrimesBavulaCenterCounterexampleAlg K ℕ
  let D : Set ℕ := {n | n ∉ e.symm (f n)}
  obtain ⟨n, hn⟩ := hf (e D)
  have hD : e.symm (f n) = D := by rw [hn, Equiv.symm_apply_apply]
  have hiff : n ∉ D ↔ n ∈ D := by
    conv_rhs => simp only [D, Set.mem_ofPred_eq]
    rw [hD]
  exact not_iff_self hiff

private lemma countable_finsupp {β M : Type*} [Zero M] [Countable β] [Countable M] :
    Countable (β →₀ M) := by
  classical
  refine Function.Injective.countable
    (f := fun f : β →₀ M ↦ f.support.toList.map fun i ↦ (i, f i)) fun f g hfg ↦ ?_
  dsimp only at hfg
  ext i
  by_cases hfi : f i = 0
  · by_cases hgi : g i = 0
    · exact hfi.trans hgi.symm
    · have hmem : (i, g i) ∈ f.support.toList.map fun j ↦ (j, f j) :=
        hfg ▸ List.mem_map_of_mem (Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hgi))
      rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
      injection hj with hj₁ hj₂
      subst hj₁; exact hj₂
  · have hmem : (i, f i) ∈ g.support.toList.map fun j ↦ (j, g j) :=
      hfg.symm ▸ List.mem_map_of_mem (Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hfi))
    rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
    injection hj with hj₁ hj₂
    subst hj₁; exact hj₂.symm

variable (K) in
/-- `BavulaGenAlg K α ι emb` is countable whenever `K`, `α`, and `ι` are countable. -/
theorem countable_bavulaGenAlg [Countable K] (α ι : Type*)
    [Countable α] [Countable ι] (emb : ι → α) : Countable (BavulaGenAlg K α ι emb) := by
  have : Countable (FreeMonoid α) := Function.Injective.countable (f := FreeMonoid.toList)
    fun u v h ↦ by simpa [FreeMonoid.ofList_toList] using congr_arg FreeMonoid.ofList h
  have : Countable (ι →₀ ℕ) := countable_finsupp
  have : Countable ((ι →₀ ℕ) →₀ K) := countable_finsupp
  have : Countable (MvPolynomial ι K) :=
    Function.Injective.countable
      (f := (AddMonoidAlgebra.coeff : MvPolynomial ι K → ((ι →₀ ℕ) →₀ K)))
      fun _ _ h ↦ congr_arg AddMonoidAlgebra.ofCoeff h
  have : Countable (FreeMonoid α →₀ MvPolynomial ι K) := countable_finsupp
  have : Countable ((MvPolynomial ι K)[FreeMonoid α]) :=
    Function.Injective.countable
      (f := (MonoidAlgebra.coeff :
        (MvPolynomial ι K)[FreeMonoid α] → (FreeMonoid α →₀ MvPolynomial ι K)))
      fun _ _ h ↦ congr_arg MonoidAlgebra.ofCoeff h
  exact Function.Surjective.countable
    (f := fun b : (MvPolynomial ι K)[FreeMonoid α] ↦
      (bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb).symm
        (TwoSidedIdeal.Quotient.mk (wordRelIdeal K α ι emb) b))
    ((bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb).symm.surjective.comp
      (TwoSidedIdeal.Quotient.mk_surjective (wordRelIdeal K α ι emb)))

variable (K) in
/-- The algebra $A_\infty$ over a countable field $K$ is countable (`main.tex:1609`). -/
theorem countable_bavulaCenterCounterexampleAlg_nat [Countable K] :
    Countable (bavulaCenterCounterexampleAlg K ℕ) :=
  countable_bavulaGenAlg K ℕ ℕ id

variable (K) in
/-- For nonempty $\iota$, $A_\iota$ is not a domain (`main.tex:1609`). -/
theorem not_isDomain_bavulaCenterCounterexampleAlg (ι : Type*)
    [Nonempty ι] : ¬ IsDomain (bavulaCenterCounterexampleAlg K ι) := by
  intro hdom
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases mul_eq_zero.mp (bavulaGenX_mul_bavulaGenZ (K := K) (α := ι) (ι := ι) (emb := id) i₀) with
    hx | hz
  · have hmem : MonoidAlgebra.single (FreeMonoid.of i₀) (1 : MvPolynomial ι K) ∈
        wordRelIdeal K ι ι id := by
      have hq := congr_arg (bavulaGenAlgEquivMonoidAlgebraQuot K ι ι id) hx
      rw [bavulaGenAlgEquivMonoidAlgebraQuot_X, map_zero,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hq
      exact hq
    have h1 := mem_wordRelIdeal_iff.mp hmem (FreeMonoid.of i₀)
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
    let ev : MvPolynomial ι K →ₐ[K] K := MvPolynomial.aeval fun _ : ι ↦ (0 : K)
    have hev0 : ev 1 = 0 := by
      refine Submodule.span_induction (hx := h1) (fun _ hp ↦ ?_) (map_zero ev)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
        (fun a _ _ h₁ ↦ by rw [Algebra.smul_def, map_mul, h₁, mul_zero])
      rcases hp with ⟨j, _, rfl⟩; simp [ev]
    exact one_ne_zero ((map_one ev).symm.trans hev0)
  · rw [bavulaGenZ_def] at hz
    exact MvPolynomial.X_ne_zero i₀
      (bavulaGenIncludeRightHom_injective K ι ι id (hz.trans (map_zero _).symm))
end SemiprimeAndSpectrum

section CenterAndRestriction
variable {K : Type*} [Field K] {α ι : Type*} {emb : ι → α}

/-- Unified center characterization: whenever any head letter $a_1 \in \alpha$ and finite set of
polynomial variables $s$ admit a generator $a \neq a_1$ avoiding $\mathrm{emb}(s)$, we have
$Z(A) = P_\iota$. -/
theorem center_bavulaGenAlg_eq_range
    (hFresh : ∀ (a₁ : α) (s : Finset ι), ∃ a : α, a ≠ a₁ ∧ ∀ i ∈ s, emb i ≠ a) :
    Subring.center (BavulaGenAlg K α ι emb) = (bavulaGenIncludeRightHom K α ι emb).range := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (by
    rintro _ ⟨p, rfl⟩; exact bavulaGenIncludeRightHom_mem_center p)
  obtain ⟨m, hm⟩ := TwoSidedIdeal.Quotient.mk_surjective (wordRelIdeal K α ι emb)
    (bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb x)
  have hnon1 : ∀ w : FreeMonoid α, w ≠ 1 →
      m.coeff w ∈ Ideal.span (MvPolynomial.X '' {i : ι | emb i ∈ w.toList}) := by
    intro w hw1
    cases hlist : w.toList with
    | nil => refine absurd ?_ hw1; rw [← FreeMonoid.ofList_toList w, hlist]; rfl
    | cons a₁ rest =>
      obtain ⟨a, ha_ne, ha_vars⟩ := hFresh a₁ (m.coeff w).vars
      have hcommQ := congr_arg (bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb)
        (Subring.mem_center_iff.mp hx (bavulaGenX K α ι emb a))
      rw [map_mul, map_mul, bavulaGenAlgEquivMonoidAlgebraQuot_X, ← hm, ← sub_eq_zero,
        ← TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, ← map_mul, ← map_sub,
        TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
        mem_wordRelIdeal_iff] at hcommQ
      have hc := hcommQ (w * FreeMonoid.of a)
      have hleft : (MonoidAlgebra.single (FreeMonoid.of a) (1 : MvPolynomial ι K) * m).coeff
          (w * FreeMonoid.of a) = 0 := by
        refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne 1 m fun d hd ↦ ?_
        have hl := congr_arg FreeMonoid.toList hd
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, hlist, FreeMonoid.toList_of] at hl
        simp only [List.cons_append, List.cons.injEq] at hl; exact ha_ne hl.1
      have hright : (m * MonoidAlgebra.single (FreeMonoid.of a) 1).coeff
          (w * FreeMonoid.of a) = m.coeff w := by
        rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul w
          (fun _ _ ↦ mul_left_inj (FreeMonoid.of a)), mul_one]
      have hsub_coeff : (MonoidAlgebra.single (FreeMonoid.of a) 1 * m -
          m * MonoidAlgebra.single (FreeMonoid.of a) 1).coeff (w * FreeMonoid.of a) =
          - m.coeff w := by
        change (MonoidAlgebra.single (FreeMonoid.of a) 1 * m).coeff _ -
          (m * MonoidAlgebra.single (FreeMonoid.of a) 1).coeff _ = _
        rw [hleft, hright, zero_sub]
      rw [hsub_coeff, Submodule.neg_mem_iff] at hc
      let U : Set ι := {i | emb i ≠ a}
      have hvars_sub : ((m.coeff w).vars : Set ι) ⊆ U := fun i hi ↦ ha_vars i hi
      rw [← MvPolynomial.aeval_ite_mem_eq_self (m.coeff w) hvars_sub]
      refine Submodule.span_induction (hx := hc) (fun _ hp ↦ ?_)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun _ _ _ h₁ ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h₁)
      rcases hp with ⟨i, hi, rfl⟩
      rw [Set.mem_ofPred_eq, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.mem_append,
        List.mem_singleton] at hi
      simp only [MvPolynomial.aeval_X]
      split_ifs with hU
      · rw [hlist] at hi
        exact Ideal.subset_span ⟨i, hi.resolve_right hU, rfl⟩
      · exact Submodule.zero_mem _
  have hm_diff : m - MonoidAlgebra.single 1 (m.coeff 1) ∈ wordRelIdeal K α ι emb := by
    rw [mem_wordRelIdeal_iff]; intro w
    change m.coeff w - (MonoidAlgebra.single 1 (m.coeff 1)).coeff w ∈ _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hw
    · subst hw; simp
    · rw [sub_zero]; exact hnon1 w (Ne.symm hw)
  refine ⟨m.coeff 1, (bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb).injective ?_⟩
  rw [bavulaGenAlgEquivMonoidAlgebraQuot_includeRight, ← hm, eq_comm, ← sub_eq_zero,
    ← TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_sub, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact hm_diff

variable (K) in
/-- Canonical ring isomorphism $P_\iota \simeq Z(A)$ under the freshness condition. -/
def centerBavulaGenAlgEquivMvPolynomial
    (hFresh : ∀ (a₁ : α) (s : Finset ι), ∃ a : α, a ≠ a₁ ∧ ∀ i ∈ s, emb i ≠ a) :
    MvPolynomial ι K ≃+* Subring.center (BavulaGenAlg K α ι emb) :=
  RingEquiv.ofBijective
    ((bavulaGenIncludeRightHom K α ι emb).codRestrict (Subring.center _)
      bavulaGenIncludeRightHom_mem_center)
    ⟨fun _ _ h ↦ bavulaGenIncludeRightHom_injective K α ι emb (congr_arg Subtype.val h),
     fun z ↦ by
       have hz : (z : BavulaGenAlg K α ι emb) ∈ (bavulaGenIncludeRightHom K α ι emb).range :=
         center_bavulaGenAlg_eq_range (K := K) hFresh ▸ z.2
       rcases hz with ⟨p, hp⟩; exact ⟨p, Subtype.ext hp⟩⟩

private lemma hFresh_of_infinite [Infinite ι] (a₁ : ι) (s : Finset ι) :
    ∃ a : ι, a ≠ a₁ ∧ ∀ i ∈ s, (id : ι → ι) i ≠ a := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert a₁ s)
  rw [Finset.mem_insert, not_or] at ha
  exact ⟨a, ha.1, fun i hi hEq ↦ ha.2 (hEq ▸ hi)⟩

private lemma hFresh_extraVar (a₁ : Fin 2 ⊕ ι) (s : Finset ι) :
    ∃ a : Fin 2 ⊕ ι, a ≠ a₁ ∧ ∀ i ∈ s, Sum.inr i ≠ a := by
  by_cases h0 : a₁ = Sum.inl 0
  · refine ⟨Sum.inl 1, ?_, fun _ _ h ↦ Sum.inr_ne_inl h⟩
    rw [h0]; rintro h; injection h with h'; exact absurd h' (by decide)
  · exact ⟨Sum.inl 0, Ne.symm h0, fun _ _ h ↦ Sum.inr_ne_inl h⟩

variable (K ι) in
/-- Lemma (4) (repaired, `[Infinite ι]`): $Z(A_\iota) = P_\iota$. -/
theorem center_bavulaCenterCounterexampleAlg_eq_range [Infinite ι] :
    Subring.center (bavulaCenterCounterexampleAlg K ι) = (bavulaIncludeRightHom K ι).range :=
  center_bavulaGenAlg_eq_range hFresh_of_infinite

variable (K ι) in
/-- Canonical ring isomorphism $P_\iota \simeq Z(A_\iota)$ for `[Infinite ι]`. -/
def centerBavulaCenterCounterexampleAlgEquiv [Infinite ι] :
    MvPolynomial ι K ≃+* Subring.center (bavulaCenterCounterexampleAlg K ι) :=
  centerBavulaGenAlgEquivMvPolynomial K hFresh_of_infinite

variable (K) in
/-- Lemma (5) (repaired, `[Infinite ι]`): under $P_\iota \simeq Z(A_\iota)$,
$\mathfrak{p}_I \cap Z(A_\iota) = (z_j)_{j \in I^c}$. -/
theorem restrictToCenter_bavulaMinimalPrime [Infinite ι] (I : Set ι) :
    (restrictToCenter (bavulaMinimalPrime K I)).comap
      (centerBavulaCenterCounterexampleAlgEquiv K ι).toRingHom =
      Ideal.span (MvPolynomial.X '' Iᶜ) := by
  ext p
  have hval : ((centerBavulaCenterCounterexampleAlgEquiv K ι p :
      Subring.center (bavulaCenterCounterexampleAlg K ι)) : bavulaCenterCounterexampleAlg K ι) =
      bavulaIncludeRightHom K ι p := rfl
  rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, mem_restrictToCenter_iff,
    hval, ← TwoSidedIdeal.mem_asIdeal, ← Ideal.mem_comap,
    comap_bavulaGenIncludeRightHom_minimalPrime]

variable (K ι) in
/-- Unconditional center equality $Z(A) = P_\iota$ on `bavulaExtraVarAlg K ι`. -/
theorem center_bavulaExtraVarAlg_eq_range :
    Subring.center (bavulaExtraVarAlg K ι) =
      (bavulaGenIncludeRightHom K (Fin 2 ⊕ ι) ι Sum.inr).range :=
  center_bavulaGenAlg_eq_range hFresh_extraVar

variable (K ι) in
/-- Canonical ring isomorphism $P_\iota \simeq Z(A)$ on `bavulaExtraVarAlg K ι`. -/
def centerBavulaExtraVarAlgEquiv :
    MvPolynomial ι K ≃+* Subring.center (bavulaExtraVarAlg K ι) :=
  centerBavulaGenAlgEquivMvPolynomial K hFresh_extraVar

variable (K) in
/-- On `bavulaExtraVarAlg K ι`, $\mathfrak{p}_I \cap Z(A) = (z_j)_{j \in I^c}$ for ALL $\iota$. -/
theorem restrictToCenter_bavulaExtraVarMinimalPrime (I : Set ι) :
    (restrictToCenter (bavulaGenMinimalPrime K (Fin 2 ⊕ ι) ι Sum.inr I)).comap
      (centerBavulaExtraVarAlgEquiv K ι).toRingHom =
      Ideal.span (MvPolynomial.X '' Iᶜ) := by
  ext p
  have hval : ((centerBavulaExtraVarAlgEquiv K ι p :
      Subring.center (bavulaExtraVarAlg K ι)) : bavulaExtraVarAlg K ι) =
      bavulaGenIncludeRightHom K (Fin 2 ⊕ ι) ι Sum.inr p := rfl
  rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, mem_restrictToCenter_iff,
    hval, ← TwoSidedIdeal.mem_asIdeal, ← Ideal.mem_comap,
    comap_bavulaGenIncludeRightHom_minimalPrime]

variable (K ι) in
/-- For nonempty $\iota$, $\rho_{R, \min}$ on `bavulaExtraVarAlg K ι` does NOT land in
$\min(Z(R))$ (`main.tex:1604-1607`, `2784-2785`). -/
theorem exists_minimalPrime_restrictToCenter_notMem_bavulaExtraVarAlg [Nonempty ι] :
    ∃ P ∈ (⊥ : TwoSidedIdeal (bavulaExtraVarAlg K ι)).minimalPrimes,
      restrictToCenter P ∉ minimalPrimes (Subring.center (bavulaExtraVarAlg K ι)) := by
  refine ⟨bavulaGenMinimalPrime K (Fin 2 ⊕ ι) ι Sum.inr ∅, ?_, fun hmin ↦ ?_⟩
  · rw [minimalPrimes_bavulaGenAlg Sum.inr_injective]; exact ⟨∅, rfl⟩
  · have hbotP : (⊥ : Ideal (Subring.center (bavulaExtraVarAlg K ι))).IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨fun htop ↦ (one_ne_zero (α := MvPolynomial ι K)) ?_, fun {a b} hab ↦ ?_⟩
      · have h1 : (1 : Subring.center (bavulaExtraVarAlg K ι)) ∈ (⊥ : Ideal _) :=
          htop ▸ Submodule.mem_top
        rw [Ideal.mem_bot] at h1
        have h1' := congr_arg (centerBavulaExtraVarAlgEquiv K ι).symm.toFun h1
        exact ((centerBavulaExtraVarAlgEquiv K ι).symm.toRingHom.map_one'.symm.trans h1').trans
          (centerBavulaExtraVarAlgEquiv K ι).symm.toRingHom.map_zero'
      · rw [Ideal.mem_bot] at hab ⊢; rw [Ideal.mem_bot]
        have hab' := congr_arg (centerBavulaExtraVarAlgEquiv K ι).symm.toFun hab
        have hmul : (centerBavulaExtraVarAlgEquiv K ι).symm.toFun a *
            (centerBavulaExtraVarAlgEquiv K ι).symm.toFun b = 0 :=
          ((centerBavulaExtraVarAlgEquiv K ι).symm.map_mul' a b).symm.trans
            (hab'.trans (centerBavulaExtraVarAlgEquiv K ι).symm.toRingHom.map_zero')
        refine (mul_eq_zero.mp hmul).imp (fun h ↦ ?_) (fun h ↦ ?_)
        · exact ((centerBavulaExtraVarAlgEquiv K ι).right_inv a).symm.trans
            ((congr_arg (centerBavulaExtraVarAlgEquiv K ι).toFun h).trans
              (centerBavulaExtraVarAlgEquiv K ι).toRingHom.map_zero')
        · exact ((centerBavulaExtraVarAlgEquiv K ι).right_inv b).symm.trans
            ((congr_arg (centerBavulaExtraVarAlgEquiv K ι).toFun h).trans
              (centerBavulaExtraVarAlgEquiv K ι).toRingHom.map_zero')
    have hbot : restrictToCenter (bavulaGenMinimalPrime K (Fin 2 ⊕ ι) ι Sum.inr ∅) = ⊥ :=
      le_bot_iff.mp (hmin.2 ⟨hbotP, bot_le⟩ bot_le)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let z₀ : Subring.center (bavulaExtraVarAlg K ι) :=
      ⟨bavulaGenZ K (Fin 2 ⊕ ι) ι Sum.inr i₀, bavulaGenZ_mem_center i₀⟩
    have hz₀ : z₀ ∈ restrictToCenter (bavulaGenMinimalPrime K (Fin 2 ⊕ ι) ι Sum.inr ∅) := by
      rw [mem_restrictToCenter_iff, bavulaGenMinimalPrime_def]
      exact TwoSidedIdeal.subset_span (Or.inr ⟨i₀, Set.notMem_empty i₀, rfl⟩)
    rw [hbot, Ideal.mem_bot] at hz₀
    have hzval : bavulaGenIncludeRightHom K (Fin 2 ⊕ ι) ι Sum.inr (MvPolynomial.X i₀) = 0 := by
      rw [← bavulaGenZ_def]; exact congr_arg Subtype.val hz₀
    exact MvPolynomial.X_ne_zero i₀
      (bavulaGenIncludeRightHom_injective K (Fin 2 ⊕ ι) ι Sum.inr
        (hzval.trans (bavulaGenIncludeRightHom K (Fin 2 ⊕ ι) ι Sum.inr).map_zero'.symm))
end CenterAndRestriction

section FiniteCenterWitness

/-- Explicit central element $u = x_0 \prod_{j \neq 0} z_j \in A_n \setminus P_n$ for finite
$n \ge 1$. -/
def bavulaFiniteCenterWitness (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    bavulaCenterCounterexampleAlg K (Fin n) :=
  bavulaGenX K (Fin n) (Fin n) id 0 *
    bavulaIncludeRightHom K (Fin n) (∏ j ∈ Finset.univ.erase (0 : Fin n), MvPolynomial.X j)

theorem bavulaFiniteCenterWitness_def (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    bavulaFiniteCenterWitness K n = bavulaGenX K (Fin n) (Fin n) id 0 *
      bavulaIncludeRightHom K (Fin n) (∏ j ∈ Finset.univ.erase (0 : Fin n), MvPolynomial.X j) := by
  unfold bavulaFiniteCenterWitness; rfl

/-- For every field $K$ and finite $n \ge 1$, `bavulaFiniteCenterWitness K n` is central in
$A_n$. -/
theorem bavulaFiniteCenterWitness_mem_center (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    bavulaFiniteCenterWitness K n ∈ Subring.center (bavulaCenterCounterexampleAlg K (Fin n)) := by
  let e := bavulaGenAlgEquivMonoidAlgebraQuot K (Fin n) (Fin n) id
  let P : MvPolynomial (Fin n) K := ∏ j ∈ Finset.univ.erase (0 : Fin n), MvPolynomial.X j
  let uM : (MvPolynomial (Fin n) K)[FreeMonoid (Fin n)] :=
    MonoidAlgebra.single (FreeMonoid.of (0 : Fin n)) P
  let W := wordRelIdeal K (Fin n) (Fin n) id
  have heu : e (bavulaFiniteCenterWitness K n) = TwoSidedIdeal.Quotient.mk W uM := by
    rw [bavulaFiniteCenterWitness_def, map_mul, bavulaGenAlgEquivMonoidAlgebraQuot_X,
      bavulaGenAlgEquivMonoidAlgebraQuot_includeRight, ← TwoSidedIdeal.Quotient.coe_mkRingHom,
      ← map_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul]
  refine Subring.mem_center_iff.mpr fun r ↦ e.injective ?_
  rw [map_mul, map_mul, heu]
  obtain ⟨b, hb⟩ := TwoSidedIdeal.Quotient.mk_surjective W (e r)
  rw [← hb, ← TwoSidedIdeal.Quotient.coe_mkRingHom W, ← map_mul, ← map_mul,
    ← MonoidAlgebra.sum_coeff_single b, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_comm (b.coeff w) P]
  by_cases hall0 : ∀ i ∈ w.toList, i = 0
  · have hlist : ∀ l : List (Fin n), (∀ i ∈ l, i = 0) → l ++ [0] = [0] ++ l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hl; rw [hl a List.mem_cons_self]; simp only [List.cons_append]
        exact congr_arg (0 :: ·) (ih fun i hi ↦ hl i (List.mem_cons_of_mem _ hi))
    have hof := congr_arg FreeMonoid.ofList (hlist w.toList hall0)
    have hw_comm : w * FreeMonoid.of (0 : Fin n) = FreeMonoid.of (0 : Fin n) * w := by
      simpa [FreeMonoid.ofList_append, FreeMonoid.ofList_toList] using hof
    rw [hw_comm]
  · push Not at hall0; rcases hall0 with ⟨i, hiw, hi0⟩
    obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (MvPolynomial.X (R := K))
      (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)
    have hmem_span : ∀ v : FreeMonoid (Fin n), i ∈ v.toList →
        MonoidAlgebra.single v (P * b.coeff w) ∈ W := fun v hiv ↦ by
      rw [mem_wordRelIdeal_iff]; intro z; classical
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hzv
      · subst hzv; dsimp only [P]; rw [hQ, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hiv, rfl⟩)
      · exact Submodule.zero_mem _
    have hL : TwoSidedIdeal.Quotient.mkRingHom W
        (MonoidAlgebra.single (w * FreeMonoid.of 0) (P * b.coeff w)) = 0 := by
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact hmem_span _ (by rw [FreeMonoid.toList_mul]; exact List.mem_append_left _ hiw)
    have hR : TwoSidedIdeal.Quotient.mkRingHom W
        (MonoidAlgebra.single (FreeMonoid.of 0 * w) (P * b.coeff w)) = 0 := by
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact hmem_span _ (by rw [FreeMonoid.toList_mul]; exact List.mem_append_right _ hiw)
    rw [hL, hR]

/-- For every field $K$ and finite $n \ge 1$, `bavulaFiniteCenterWitness K n` does not lie in
$P_n = \mathrm{im}(\mathrm{includeRight})$. -/
theorem bavulaFiniteCenterWitness_notMem_range_includeRight
    (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    bavulaFiniteCenterWitness K n ∉ (bavulaIncludeRightHom K (Fin n)).range := by
  classical
  rintro ⟨p, hp⟩
  let e := bavulaGenAlgEquivMonoidAlgebraQuot K (Fin n) (Fin n) id
  let P : MvPolynomial (Fin n) K := ∏ j ∈ Finset.univ.erase (0 : Fin n), MvPolynomial.X j
  have he := congr_arg e hp
  rw [bavulaFiniteCenterWitness_def, bavulaGenAlgEquivMonoidAlgebraQuot_includeRight, map_mul,
    bavulaGenAlgEquivMonoidAlgebraQuot_X, bavulaGenAlgEquivMonoidAlgebraQuot_includeRight,
    ← TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, MonoidAlgebra.single_mul_single, mul_one,
    one_mul, ← sub_eq_zero, ← map_sub, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_wordRelIdeal_iff] at he
  have hcoeff := he (FreeMonoid.of (0 : Fin n))
  have hsub_coeff : (MonoidAlgebra.single 1 p -
      MonoidAlgebra.single (FreeMonoid.of (0 : Fin n)) P).coeff (FreeMonoid.of (0 : Fin n)) =
      -P := by
    change (MonoidAlgebra.single 1 p).coeff (FreeMonoid.of (0 : Fin n)) -
      (MonoidAlgebra.single (FreeMonoid.of (0 : Fin n)) P).coeff (FreeMonoid.of (0 : Fin n)) = -P
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (FreeMonoid.of_ne_one (0 : Fin n)), zero_sub]
  rw [hsub_coeff, Submodule.neg_mem_iff] at hcoeff
  let ev : MvPolynomial (Fin n) K →ₐ[K] K :=
    MvPolynomial.aeval fun j : Fin n ↦ if j = 0 then 0 else 1
  have hev0 : ev P = 0 := by
    refine Submodule.span_induction (hx := hcoeff) (fun _ hx ↦ ?_) (map_zero ev)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [Algebra.smul_def, map_mul, hx, mul_zero])
    rcases hx with ⟨i, hi, rfl⟩
    change i ∈ (FreeMonoid.of (0 : Fin n)).toList at hi
    rw [FreeMonoid.toList_of, List.mem_singleton] at hi
    subst hi; simp only [ev, MvPolynomial.aeval_X, ↓reduceIte]
  have hev1 : ev P = 1 := by
    dsimp only [P]; rw [map_prod]
    exact Finset.prod_eq_one fun j hj ↦ by
      simp only [ev, MvPolynomial.aeval_X]; split_ifs with hj0
      · exact absurd hj0 (Finset.ne_of_mem_erase hj)
      · rfl
  exact one_ne_zero (hev1.symm.trans hev0)

end FiniteCenterWitness

end Papers.arxiv_2312_17299
