module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.BruhatChains
public import Papers.arxiv_2311_18099.ReducedCompatible

/-!
# Dual Schubert Polynomials and Bijective Cauchy Identity

This module formalizes dual Schubert polynomials `\mathfrak{D}_w` and proves
Postnikov and Stanley's theorem `\mathfrak{D}_w = \mathfrak{D}_{1,w}`
combinatorially via the Cauchy identity and iterated Monk bijections:

1. **Dual Schubert characterization and explicit basis formula**: `IsDualSchubert`,
   `IsDualSchubert.unique`, `dualSchubert`, `isDualSchubert_dualSchubert`.
2. **Iterated Monk insertion bijection**: `iteratedMonkBijection`,
   establishing `BoundedBiword n ≃ Σ w : {w : SymmInf // coxeterLength w = n}, RCSeq w.1 ×
   LabeledChain 1 w.1` for any family `M : ∀ k v, MonkBijection k v`, preserving both `xWeight`
   and `dWord`, together with the specialization `fiberIteratedMonkBijection`.
3. **Bijective Cauchy identity and main theorem**:
   `finite_support_skewDualSchubert_one`, `cauchyKernel_eq_cauchyProdSeries_of_monkBijection`,
   `cauchyKernel_eq_cauchyProdSeries_skewDualSchubert`,
   `isDualSchubert_skewDualSchubert_one_of_monkBijection`, `isDualSchubert_skewDualSchubert_one`,
   and `dualSchubert_eq_skewDualSchubert_one`.

## Main declarations

* `IsDualSchubert`, `IsDualSchubert.unique`, `dualSchubert`, `isDualSchubert_dualSchubert`,
  `dualSchubert_eq_of_isDualSchubert`.
* `iteratedMonkBijection`, `iteratedMonkBijection_weight`, `iteratedMonkBijection_labels`,
  `fiberIteratedMonkBijection`.
* `finite_support_skewDualSchubert_one`, `cauchyKernel_eq_cauchyProdSeries_of_monkBijection`,
  `cauchyKernel_eq_cauchyProdSeries_skewDualSchubert`, `isDualSchubert_skewDualSchubert_one`,
  `dualSchubert_eq_skewDualSchubert_one`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 1
  * Section 3 (bounded biwords, `Cauchy` identity expansion)
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert
open scoped MvPowerSeries.WithPiTopology

section DualSchubertDefinition

private lemma fischerBilin_monomial_left' {R : Type*} [CommSemiring R] (α : ℕ →₀ ℕ)
    (g : MvPolynomial ℕ R) :
    MvPolynomial.fischerBilin ℕ R (MvPolynomial.monomial α 1) g =
      (MvPolynomial.multiFactorial α : R) * g.coeff α := by
  classical
  rw [MvPolynomial.fischerBilin_def]
  have hsub : (MvPolynomial.monomial α (1 : R)).support ⊆ {α} :=
    MvPolynomial.support_monomial_subset
  rw [Finset.sum_subset hsub (fun β _ hβ ↦ by simp [MvPolynomial.notMem_support_iff.mp hβ])]
  simp

/-- Predicate characterizing the dual Schubert polynomial $\mathfrak{D}_w$ via
$\langle \mathfrak{S}_u, g \rangle = \delta_{u, w}$. -/
def IsDualSchubert (A : Type*) [CommRing A] (w : SymmInf) (g : MvPolynomial ℕ A) : Prop :=
  ∀ u : SymmInf, MvPolynomial.fischerBilin ℕ A (schubertPoly A u) g =
    @ite A (u = w) (Classical.propDecidable _) 1 0

/-- Definitional characterization of `IsDualSchubert`. -/
theorem isDualSchubert_iff (A : Type*) [CommRing A] (w : SymmInf) (g : MvPolynomial ℕ A)
    [∀ u, Decidable (u = w)] :
    IsDualSchubert A w g ↔
      ∀ u : SymmInf, MvPolynomial.fischerBilin ℕ A (schubertPoly A u) g =
        if u = w then 1 else 0 := by
  classical
  refine forall_congr' fun u ↦ ?_
  by_cases h : u = w <;> simp [h]

/-- Uniqueness of dual Schubert polynomials over any $\mathbb{Q}$-algebra. -/
theorem IsDualSchubert.unique {A : Type*} [CommRing A] [Algebra ℚ A] {w : SymmInf}
    {g₁ g₂ : MvPolynomial ℕ A} (h₁ : IsDualSchubert A w g₁) (h₂ : IsDualSchubert A w g₂) :
    g₁ = g₂ := by
  classical
  ext β
  have hmon : MvPolynomial.monomial β (1 : A) =
      ∑ u ∈ ((schubertPolyBasis A).repr (MvPolynomial.monomial β 1)).support,
        (schubertPolyBasis A).repr (MvPolynomial.monomial β 1) u • schubertPoly A u := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      ((schubertPolyBasis A).linearCombination_repr (MvPolynomial.monomial β 1)).symm
  have hpair : MvPolynomial.fischerBilin ℕ A (MvPolynomial.monomial β 1) g₁ =
      MvPolynomial.fischerBilin ℕ A (MvPolynomial.monomial β 1) g₂ := by
    conv_lhs => rw [hmon]
    conv_rhs => rw [hmon]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [(isDualSchubert_iff A w g₁).mp h₁ u, (isDualSchubert_iff A w g₂).mp h₂ u]
  rw [fischerBilin_monomial_left', fischerBilin_monomial_left'] at hpair
  have hunit : IsUnit (algebraMap ℚ A (MvPolynomial.multiFactorial β : ℚ)) :=
    (IsUnit.mk0 (MvPolynomial.multiFactorial β : ℚ)
      (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero β))).map (algebraMap ℚ A)
  rw [← map_natCast (algebraMap ℚ A)] at hpair
  exact hunit.mul_left_cancel hpair

/-- Explicit dual Schubert polynomial $\mathfrak{D}_w$ constructed directly from the Schubert
basis expansion of monomials. -/
noncomputable def dualSchubert (A : Type*) [CommRing A] [Algebra ℚ A] (w : SymmInf) :
    MvPolynomial ℕ A :=
  ∑ β ∈ (finite_support_schubertPolyBasis_repr_monomial (R := A) w).toFinset,
    MvPolynomial.monomial β
      (algebraMap ℚ A (1 / (MvPolynomial.multiFactorial β : ℚ)) *
        (schubertPolyBasis A).repr (MvPolynomial.monomial β 1) w)

/-- Definitional unfolding of `dualSchubert`. -/
lemma dualSchubert_def (A : Type*) [CommRing A] [Algebra ℚ A] (w : SymmInf) :
    dualSchubert A w =
      ∑ β ∈ (finite_support_schubertPolyBasis_repr_monomial (R := A) w).toFinset,
        MvPolynomial.monomial β
          (algebraMap ℚ A (1 / (MvPolynomial.multiFactorial β : ℚ)) *
            (schubertPolyBasis A).repr (MvPolynomial.monomial β 1) w) :=
  (rfl)

/-- Coefficient formula for `dualSchubert`. -/
theorem coeff_dualSchubert (A : Type*) [CommRing A] [Algebra ℚ A] (w : SymmInf)
    (β : ℕ →₀ ℕ) :
    (dualSchubert A w).coeff β =
      algebraMap ℚ A (1 / (MvPolynomial.multiFactorial β : ℚ)) *
        (schubertPolyBasis A).repr (MvPolynomial.monomial β 1) w := by
  classical
  rw [dualSchubert_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hmem : β ∈ (finite_support_schubertPolyBasis_repr_monomial (R := A) w).toFinset
  · rw [Finset.sum_eq_single β]
    · simp
    · intro γ _ hne; simp [hne]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right (fun (heq : γ = β) ↦ hmem (heq ▸ hγ))]
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hmem
    rw [hmem, mul_zero]

/-- `dualSchubert A w` satisfies the defining biorthogonality relation `\label{eq:SD}`. -/
theorem isDualSchubert_dualSchubert (A : Type*) [CommRing A] [Algebra ℚ A] (w : SymmInf) :
    IsDualSchubert A w (dualSchubert A w) := by
  classical
  rw [isDualSchubert_iff]
  intro u
  rw [MvPolynomial.fischerBilin_def]
  have hterm : ∀ β : ℕ →₀ ℕ,
      (MvPolynomial.multiFactorial β : A) * (schubertPoly A u).coeff β *
        (dualSchubert A w).coeff β =
      (schubertPoly A u).coeff β *
        (schubertPolyBasis A).repr (MvPolynomial.monomial β 1) w := fun β ↦ by
    rw [coeff_dualSchubert, mul_assoc, mul_left_comm ((schubertPoly A u).coeff β)]
    have hmul : (MvPolynomial.multiFactorial β : A) *
        algebraMap ℚ A (1 / (MvPolynomial.multiFactorial β : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero β)),
        map_one]
    rw [← mul_assoc, hmul, one_mul]
  simp_rw [hterm]
  have hu_exp : schubertPoly A u =
      ∑ β ∈ (schubertPoly A u).support,
        (schubertPoly A u).coeff β • MvPolynomial.monomial β (1 : A) := by
    conv_lhs => rw [(schubertPoly A u).as_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
  have hrepr := congrArg (fun p ↦ (schubertPolyBasis A).repr p w) hu_exp
  rw [map_sum, Finsupp.finsetSum_apply] at hrepr
  simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrepr
  rw [← hrepr, ← schubertPolyBasis_apply (R := A) u, (schubertPolyBasis A).repr_self]
  by_cases huw : u = w <;> simp [huw]

/-- Any polynomial satisfying `IsDualSchubert A w` equals `dualSchubert A w`. -/
theorem dualSchubert_eq_of_isDualSchubert {A : Type*} [CommRing A] [Algebra ℚ A] {w : SymmInf}
    {g : MvPolynomial ℕ A} (hg : IsDualSchubert A w g) :
    dualSchubert A w = g :=
  IsDualSchubert.unique (isDualSchubert_dualSchubert A w) hg

end DualSchubertDefinition

section IteratedMonkBijection

private def rcSeqOne : RCSeq 1 where
  word := []
  compat := []
  isReduced := (isReducedWord_nil 1).mpr rfl
  length_eq := rfl
  mono := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
  le_word := fun _ hk _ ↦ absurd hk (Nat.not_lt_zero _)
  strict_descent := fun _ hk _ _ ↦ absurd hk (Nat.not_lt_zero _)

private lemma rcSeq_one_eq (r : RCSeq 1) : r = rcSeqOne := by
  have hw0 : r.word.length = 0 := by rw [r.isReduced.2, coxeterLength_one]
  have hc0 : r.compat.length = 0 := by rw [r.length_eq, hw0]
  exact RCSeq.ext (List.length_eq_zero_iff.mp hw0) (List.length_eq_zero_iff.mp hc0)

private lemma labeledChain_one_eq_refl {w : SymmInf} (hw : coxeterLength w = 0)
    (C : LabeledChain 1 w) : w = 1 ∧ HEq C (LabeledChain.refl 1) := by
  obtain rfl : w = 1 := coxeterLength_eq_zero_iff.mp hw
  have h_eq_1 : ∀ C₀ : LabeledChain 1 1, C₀.vertices = [1] ∧ C₀.labels = [] := fun C₀ ↦ by
    have hl0 : C₀.labels = [] :=
      List.length_eq_zero_iff.mp (by rw [C₀.labels_length, Nat.sub_self])
    have hv1 : C₀.vertices.length = 1 := by rw [C₀.length_eq, hl0]; rfl
    have hvs : C₀.vertices = [1] := by
      rcases h : C₀.vertices with _ | ⟨x, _ | _⟩
      · simp [h] at hv1
      · have hh := C₀.head_eq
        simp only [h, List.head?_cons, Option.some.injEq] at hh
        subst hh
        rfl
      · simp [h] at hv1
    exact ⟨hvs, hl0⟩
  have hC := h_eq_1 C
  have hR := h_eq_1 (LabeledChain.refl 1)
  exact ⟨rfl, heq_of_eq (LabeledChain.ext (hC.1.trans hR.1.symm) (hC.2.trans hR.2.symm))⟩

private def boundedBiwordSuccEquiv (n : ℕ) :
    BoundedBiword (n + 1) ≃ (Σ d : ℕ, Fin (d + 1)) × BoundedBiword n where
  toFun b :=
    (⟨(b (Fin.last n)).1.2, ⟨(b (Fin.last n)).1.1, Nat.lt_succ_of_le (b (Fin.last n)).2⟩⟩,
      fun i ↦ b i.castSucc)
  invFun p := Fin.snoc p.2 ⟨(p.1.2.1, p.1.1), Nat.lt_succ_iff.mp p.1.2.2⟩
  left_inv b := by
    funext i
    induction i using Fin.lastCases with
    | last => apply Subtype.ext; simp
    | cast j => apply Subtype.ext; simp
  right_inv p := by
    rcases p with ⟨⟨d, j⟩, f⟩
    have hsnoc_last : Fin.snoc (α := fun _ ↦ {p : ℕ × ℕ // p.1 ≤ p.2}) f
        ⟨(j.1, d), Nat.lt_succ_iff.mp j.2⟩ (Fin.last n) =
        ⟨(j.1, d), Nat.lt_succ_iff.mp j.2⟩ :=
      Fin.snoc_last _ _
    have hsnoc_cast : ∀ i : Fin n, Fin.snoc (α := fun _ ↦ {p : ℕ × ℕ // p.1 ≤ p.2}) f
        ⟨(j.1, d), Nat.lt_succ_iff.mp j.2⟩ i.castSucc = f i :=
      fun i ↦ Fin.snoc_castSucc _ _ i
    have hsig : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {j₁ : Fin (d₁ + 1)} {j₂ : Fin (d₂ + 1)},
        j₁.1 = j₂.1 → (⟨d₁, j₁⟩ : Σ d : ℕ, Fin (d + 1)) = ⟨d₂, j₂⟩ := by
      rintro d₁ _ rfl j₁ j₂ h; exact congrArg (Sigma.mk d₁) (Fin.ext h)
    refine Prod.ext (hsig (congrArg (fun q ↦ q.1.2) hsnoc_last)
        (congrArg (fun q ↦ q.1.1) hsnoc_last)) (funext hsnoc_cast)

private lemma boundedBiwordSuccEquiv_symm_xWeight {n : ℕ}
    (p : (Σ d : ℕ, Fin (d + 1)) × BoundedBiword n) :
    ((boundedBiwordSuccEquiv n).symm p).xWeight =
      p.2.xWeight + Finsupp.single p.1.2.1 1 := by
  have hsnoc_last : (boundedBiwordSuccEquiv n).symm p (Fin.last n) =
      ⟨(p.1.2.1, p.1.1), Nat.lt_succ_iff.mp p.1.2.2⟩ :=
    Fin.snoc_last (α := fun _ ↦ {p : ℕ × ℕ // p.1 ≤ p.2}) _ _
  have hsnoc_cast : ∀ i : Fin n, (boundedBiwordSuccEquiv n).symm p i.castSucc = p.2 i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ {p : ℕ × ℕ // p.1 ≤ p.2}) _ _ i
  rw [BoundedBiword.xWeight_def, BoundedBiword.xWeight_def, Fin.sum_univ_castSucc]
  simp only [hsnoc_cast, hsnoc_last]

private lemma boundedBiwordSuccEquiv_symm_dWord {n : ℕ}
    (p : (Σ d : ℕ, Fin (d + 1)) × BoundedBiword n) :
    ((boundedBiwordSuccEquiv n).symm p).dWord = p.2.dWord ++ [p.1.1] := by
  have hsnoc_last : (boundedBiwordSuccEquiv n).symm p (Fin.last n) =
      ⟨(p.1.2.1, p.1.1), Nat.lt_succ_iff.mp p.1.2.2⟩ :=
    Fin.snoc_last (α := fun _ ↦ {p : ℕ × ℕ // p.1 ≤ p.2}) _ _
  have hsnoc_cast : ∀ i : Fin n, (boundedBiwordSuccEquiv n).symm p i.castSucc = p.2 i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ {p : ℕ × ℕ // p.1 ≤ p.2}) _ _ i
  rw [BoundedBiword.dWord_def, BoundedBiword.dWord_def, List.ofFn_succ']
  simp only [hsnoc_cast, hsnoc_last, List.concat_eq_append]

private def snocChain {u v w : SymmInf} (C : LabeledChain u v) {d : ℕ}
    (hvw : KBruhatCover d v w) : LabeledChain u w where
  vertices := C.vertices ++ [w]
  labels := C.labels ++ [d]
  head_eq := by
    rcases hvs : C.vertices with _ | ⟨a, l⟩
    · have hh := C.head_eq; simp [hvs] at hh
    · simpa [hvs] using C.head_eq
  last_eq := by simp
  length_eq := by simp [C.length_eq]
  isCover := fun i hi ↦ by
    have hcl := C.length_eq
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < C.labels.length
    · have hi1 : i + 1 < C.vertices.length := by omega
      have hi_v : i < C.vertices.length := by omega
      simp only [List.getElem_append_left hilt, List.getElem_append_left hi_v,
        List.getElem_append_left hi1]
      exact C.isCover i hilt
    · have hieq : i = C.labels.length := by omega
      subst hieq
      have hlen_lt : C.labels.length < C.vertices.length := by omega
      have hv_last : C.vertices[C.labels.length]'hlen_lt = v := by
        rcases List.getLast?_eq_some_iff.mp C.last_eq with ⟨pref, hpref⟩
        have hplen : pref.length = C.labels.length := by
          have := congrArg List.length hpref
          simp [hcl] at this
          omega
        simp [hpref, hplen]
      have hlen_le : C.vertices.length ≤ C.labels.length + 1 := by omega
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
        List.getElem_append_left hlen_lt, List.getElem_append_right hlen_le,
        show C.labels.length + 1 - C.vertices.length = 0 by omega, hv_last]
      exact hvw

private noncomputable def labeledChainSnocEquiv (n : ℕ) :
    (Σ d : ℕ, Σ w : {w : SymmInf // coxeterLength w = n},
      (Σ w' : kBruhatCovers d w.1, RCSeq w'.1) × LabeledChain 1 w.1) ≃
      Σ w' : {w' : SymmInf // coxeterLength w' = n + 1}, RCSeq w'.1 × LabeledChain 1 w'.1 where
  toFun := fun ⟨d, w, ⟨w', r'⟩, C⟩ ↦
    have hcov : KBruhatCover d w.1 w'.1 := mem_kBruhatCovers_iff.mp w'.2
    have hlen' : coxeterLength w'.1 = n + 1 := by
      rw [hcov.bruhatCover.length_eq, w.2]
    ⟨⟨w'.1, hlen'⟩, r', snocChain C hcov⟩
  invFun := fun ⟨⟨w', hlen'⟩, r', C'⟩ ↦
    have hl_len : C'.labels.length = n + 1 := by
      rw [C'.labels_length, hlen', coxeterLength_one, Nat.sub_zero]
    have hv_len : C'.vertices.length = n + 2 := by rw [C'.length_eq, hl_len]
    let d : ℕ := C'.labels[n]'(by omega)
    let w : SymmInf := C'.vertices[n]'(by omega)
    have hlast_eq : C'.vertices[n + 1]'(by omega) = w' := by
      have hgl := C'.last_eq
      rw [List.getLast?_eq_getElem?] at hgl
      have hsub : C'.vertices.length - 1 = n + 1 := by omega
      rw [hsub, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hgl
      exact hgl
    have hcov : KBruhatCover d w w' := by
      have h := C'.isCover n (by omega)
      rwa [hlast_eq] at h
    have hw_len : coxeterLength w = n := by
      have hl := hcov.bruhatCover.length_eq
      omega
    have hw'_mem : w' ∈ kBruhatCovers d w := mem_kBruhatCovers_iff.mpr hcov
    let C : LabeledChain 1 w :=
      { vertices := C'.vertices.take (n + 1)
        labels := C'.labels.take n
        head_eq := by
          have hhd := C'.head_eq
          rcases hvs : C'.vertices with _ | ⟨x, _⟩
          · simp [hvs] at hv_len
          · simp only [hvs, List.head?_cons, Option.some.injEq] at hhd
            simp [hhd]
        last_eq := by
          rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega), Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by rw [List.length_take_of_le (by omega)]; omega),
            List.getElem_take]
        length_eq := by
          rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
        isCover := fun i hi ↦ by
          rw [List.length_take_of_le (by omega)] at hi
          simp only [List.getElem_take]
          exact C'.isCover i (by omega) }
    ⟨d, ⟨w, hw_len⟩, ⟨⟨w', hw'_mem⟩, r'⟩, C⟩
  left_inv := fun ⟨d, ⟨w, hw_len⟩, ⟨⟨w', hw'⟩, r'⟩, C⟩ ↦ by
    have hcov : KBruhatCover d w w' := mem_kBruhatCovers_iff.mp hw'
    have hCl_len : C.labels.length = n := by
      rw [C.labels_length, hw_len, coxeterLength_one, Nat.sub_zero]
    have hCv_len : C.vertices.length = n + 1 := by rw [C.length_eq, hCl_len]
    have hd_eq : (snocChain C hcov).labels[n]'(by simp [snocChain, hCl_len]) = d := by
      simp only [snocChain, List.getElem_append_right (by omega : C.labels.length ≤ n),
        hCl_len, Nat.sub_self, List.getElem_singleton]
    have hw_eq : (snocChain C hcov).vertices[n]'(by
        rw [show (snocChain C hcov).vertices = C.vertices ++ [w'] by rfl,
          List.length_append, List.length_singleton, hCv_len]; omega) = w := by
      simp only [snocChain]
      rw [List.getElem_append_left (by omega : n < C.vertices.length)]
      have hgl := C.last_eq
      rw [List.getLast?_eq_getElem?, show C.vertices.length - 1 = n by omega,
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at hgl
      exact hgl
    have hC_vert : (snocChain C hcov).vertices.take (n + 1) = C.vertices := by
      simp only [snocChain]
      rw [List.take_left' hCv_len]
    have hC_lab : (snocChain C hcov).labels.take n = C.labels := by
      simp only [snocChain]
      rw [List.take_left' hCl_len]
    have hpack : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {w₁ w₂ : {w : SymmInf // coxeterLength w = n}}
        (hw : w₁ = w₂)
        {q₁ : (Σ w' : kBruhatCovers d₁ w₁.1, RCSeq w'.1) × LabeledChain 1 w₁.1}
        {q₂ : (Σ w' : kBruhatCovers d₂ w₂.1, RCSeq w'.1) × LabeledChain 1 w₂.1},
        q₁.1.1.1 = q₂.1.1.1 → HEq q₁.1.2 q₂.1.2 → HEq q₁.2 q₂.2 →
        (⟨d₁, w₁, q₁⟩ : Σ d : ℕ, Σ w : {w : SymmInf // coxeterLength w = n},
          (Σ w' : kBruhatCovers d w.1, RCSeq w'.1) × LabeledChain 1 w.1) = ⟨d₂, w₂, q₂⟩ := by
      rintro d₁ d₂ rfl w₁ w₂ rfl ⟨⟨⟨a₁, ha₁⟩, b₁⟩, C₁⟩ ⟨⟨⟨a₂, ha₂⟩, b₂⟩, C₂⟩ rfl hb hC
      cases hb; cases hC; rfl
    have hC_heq : ∀ {u v₁ v₂ : SymmInf} (hv : v₁ = v₂)
        {C₁ : LabeledChain u v₁} {C₂ : LabeledChain u v₂},
        C₁.vertices = C₂.vertices → C₁.labels = C₂.labels → HEq C₁ C₂ := by
      rintro u v₁ v₂ rfl ⟨v₁', l₁', h1, l1, len1, cov1⟩ ⟨v₂', l₂', h2, l2, len2, cov2⟩ hv hl
      cases hv; cases hl; rfl
    exact hpack hd_eq (Subtype.ext hw_eq) rfl HEq.rfl (hC_heq hw_eq hC_vert hC_lab)
  right_inv := fun ⟨⟨w', hlen'⟩, r', C'⟩ ↦ by
    have hl_len : C'.labels.length = n + 1 := by
      rw [C'.labels_length, hlen', coxeterLength_one, Nat.sub_zero]
    have hv_len : C'.vertices.length = n + 2 := by rw [C'.length_eq, hl_len]
    have hlast_eq : C'.vertices[n + 1]'(by omega) = w' := by
      have hgl := C'.last_eq
      rw [List.getLast?_eq_getElem?, show C'.vertices.length - 1 = n + 1 by omega,
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at hgl
      exact hgl
    have hv_eq : C'.vertices.take (n + 1) ++ [w'] = C'.vertices := by
      refine List.ext_getElem (by simp [hv_len]) fun i hi _ ↦ ?_
      by_cases hil : i < n + 1
      · rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; exact hil),
          List.getElem_take]
      · have hie : i = n + 1 := by omega
        have htk : (C'.vertices.take (n + 1)).length = n + 1 :=
          List.length_take_of_le (by omega)
        simp [hie, htk, hlast_eq]
    have hl_eq : C'.labels.take n ++ [C'.labels[n]'(by omega)] = C'.labels := by
      refine List.ext_getElem (by simp [hl_len]) fun i hi _ ↦ ?_
      by_cases hil : i < n
      · rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; exact hil),
          List.getElem_take]
      · have hie : i = n := by omega
        have htk : (C'.labels.take n).length = n := List.length_take_of_le (by omega)
        simp [hie]
    dsimp only
    exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Prod.ext rfl (LabeledChain.ext hv_eq hl_eq)))

/-- Iterated Monk bijection: repeated application of any weight-preserving
Monk bijection `M : ∀ k v, MonkBijection k v` yields a bijection from `BoundedBiword n` to
triples `(w, R, C)` with `ℓ(w) = n`, `R : RCSeq w`, and `C : LabeledChain 1 w`. -/
noncomputable def iteratedMonkBijection (M : ∀ k v, MonkBijection k v) :
    ∀ n : ℕ, BoundedBiword n ≃
      Σ w : {w : SymmInf // coxeterLength w = n}, RCSeq w.1 × LabeledChain 1 w.1
  | 0 =>
    { toFun := fun _ ↦ ⟨⟨1, coxeterLength_one⟩, rcSeqOne, LabeledChain.refl 1⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun b ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun ⟨⟨w, hw⟩, r, C⟩ ↦ by
        obtain ⟨rfl, hC⟩ := labeledChain_one_eq_refl hw C
        have hr : r = rcSeqOne := rcSeq_one_eq r
        subst hr
        cases hC
        rfl }
  | n + 1 =>
    let assoc :
        ((Σ d : ℕ, Fin (d + 1)) ×
          Σ w : {w : SymmInf // coxeterLength w = n}, RCSeq w.1 × LabeledChain 1 w.1) ≃
          (Σ d : ℕ, Σ w : {w : SymmInf // coxeterLength w = n},
            (Fin (d + 1) × RCSeq w.1) × LabeledChain 1 w.1) :=
      { toFun := fun ⟨⟨d, j⟩, ⟨w, r, C⟩⟩ ↦ ⟨d, w, (j, r), C⟩
        invFun := fun ⟨d, w, jr, C⟩ ↦ ⟨⟨d, jr.1⟩, ⟨w, jr.2, C⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, _, ⟨_, _⟩, _⟩ ↦ rfl }
    (boundedBiwordSuccEquiv n).trans <|
      ((Equiv.prodCongr (Equiv.refl _) (iteratedMonkBijection M n)).trans assoc).trans <|
        (Equiv.sigmaCongrRight fun (d : ℕ) ↦
          Equiv.sigmaCongrRight fun (w : {w : SymmInf // coxeterLength w = n}) ↦
            Equiv.prodCongr (M d w.1).toEquiv (Equiv.refl _)).trans <|
              labeledChainSnocEquiv n

/-- `iteratedMonkBijection` sends the `x`-weight of `b` to `R.weight`. -/
theorem iteratedMonkBijection_weight (M : ∀ k v, MonkBijection k v) :
    ∀ (n : ℕ) (b : BoundedBiword n),
      (iteratedMonkBijection M n b).2.1.weight = b.xWeight
  | 0, b => by
    ext i
    rw [RCSeq.weight_def, show (iteratedMonkBijection M 0 b).2.1.compat = [] from rfl]
    simp [BoundedBiword.xWeight_def]
  | n + 1, b => by
    have hb_eq : b = (boundedBiwordSuccEquiv n).symm (boundedBiwordSuccEquiv n b) :=
      ((boundedBiwordSuccEquiv n).left_inv b).symm
    conv_rhs => rw [hb_eq]
    rw [boundedBiwordSuccEquiv_symm_xWeight]
    rcases hp : boundedBiwordSuccEquiv n b with ⟨⟨d, j⟩, b'⟩
    rcases hr : iteratedMonkBijection M n b' with ⟨⟨w, hw⟩, r, C⟩
    rcases hm_eq : (M d w).toEquiv (j, r) with ⟨w', r'⟩
    have ih : r.weight = b'.xWeight := by
      have h0 := iteratedMonkBijection_weight M n b'
      rwa [hr] at h0
    have hm : r'.weight = Finsupp.single j.1 1 + r.weight := by
      have h0 := (M d w).weight_eq j r
      rwa [hm_eq] at h0
    have hstep_eq : iteratedMonkBijection M (n + 1) b =
        labeledChainSnocEquiv n ⟨d, ⟨w, hw⟩, (⟨w', r'⟩, C)⟩ := by
      rw [iteratedMonkBijection]
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        Equiv.sigmaCongrRight_apply, hp, hr, Equiv.coe_fn_mk]
      rw [hm_eq]
    have hstep : (iteratedMonkBijection M (n + 1) b).2.1.weight = r'.weight := by
      rw [hstep_eq]
      rfl
    rw [hstep, hm, ih, add_comm]

/-- `iteratedMonkBijection` sends the `d`-word of `b` to `C.labels`. -/
theorem iteratedMonkBijection_labels (M : ∀ k v, MonkBijection k v) :
    ∀ (n : ℕ) (b : BoundedBiword n),
      (iteratedMonkBijection M n b).2.2.labels = b.dWord
  | 0, b => by
    have h0 : (iteratedMonkBijection M 0 b).2.2.labels = [] :=
      List.length_eq_zero_iff.mp (by
        rw [(iteratedMonkBijection M 0 b).2.2.labels_length,
          (iteratedMonkBijection M 0 b).1.2, coxeterLength_one, Nat.sub_self])
    have hb0 : b.dWord = [] :=
      List.length_eq_zero_iff.mp (by rw [BoundedBiword.dWord_def, List.length_ofFn])
    exact h0.trans hb0.symm
  | n + 1, b => by
    have hb_eq : b = (boundedBiwordSuccEquiv n).symm (boundedBiwordSuccEquiv n b) :=
      ((boundedBiwordSuccEquiv n).left_inv b).symm
    conv_rhs => rw [hb_eq]
    rw [boundedBiwordSuccEquiv_symm_dWord]
    rcases hp : boundedBiwordSuccEquiv n b with ⟨⟨d, j⟩, b'⟩
    rcases hr : iteratedMonkBijection M n b' with ⟨⟨w, hw⟩, r, C⟩
    rcases hm_eq : (M d w).toEquiv (j, r) with ⟨w', r'⟩
    have ih : C.labels = b'.dWord := by
      have h0 := iteratedMonkBijection_labels M n b'
      rwa [hr] at h0
    have hstep_eq : iteratedMonkBijection M (n + 1) b =
        labeledChainSnocEquiv n ⟨d, ⟨w, hw⟩, (⟨w', r'⟩, C)⟩ := by
      rw [iteratedMonkBijection]
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        Equiv.sigmaCongrRight_apply, hp, hr, Equiv.coe_fn_mk]
      rw [hm_eq]
    have hstep : (iteratedMonkBijection M (n + 1) b).2.2.labels = C.labels ++ [d] := by
      rw [hstep_eq]
      rfl
    rw [hstep, ih]

/-- Specialization of `iteratedMonkBijection` to `fiberMonkBijection`. -/
noncomputable def fiberIteratedMonkBijection (n : ℕ) :
    BoundedBiword n ≃
      Σ w : {w : SymmInf // coxeterLength w = n}, RCSeq w.1 × LabeledChain 1 w.1 :=
  iteratedMonkBijection fiberMonkBijection n

end IteratedMonkBijection

section CauchyProofOfDualDef

private lemma coeff_truncProj_of_lt {A : Type*} [CommRing A] {N : ℕ} (p : MvPolynomial ℕ A)
    {β : ℕ →₀ ℕ} (hβ : ∀ i ∈ β.support, i < N) :
    (truncProj A N p).coeff β = p.coeff β := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [truncProj_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    by_cases hm : ∀ i ∈ m.support, i < N
    · have hprod : (m.prod fun i e ↦ (if i < N then MvPolynomial.X i else (0 : MvPolynomial ℕ A))
          ^ e) = MvPolynomial.monomial m 1 := by
        rw [Finsupp.prod]
        have hcongr : (∏ i ∈ m.support,
            (if i < N then MvPolynomial.X i else (0 : MvPolynomial ℕ A)) ^ m i) =
            ∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial ℕ A) ^ m i :=
          Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left (hm i hi)]
        rw [hcongr]
        symm
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      rw [hprod, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    · push Not at hm
      obtain ⟨i₀, hi₀, hi₀N⟩ := hm
      have h0 : (m.prod fun i e ↦ (if i < N then MvPolynomial.X i else (0 : MvPolynomial ℕ A))
          ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hi₀ ?_
        rw [ite_eq_right (Nat.not_lt.mpr hi₀N), zero_pow (Finsupp.mem_support_iff.mp hi₀)]
      rw [h0, show (0 : MvPolynomial ℕ A).coeff β = 0 from rfl, mul_zero]
      have hmne : m ≠ β := fun heq ↦ Nat.not_lt.mpr hi₀N (hβ i₀ (heq ▸ hi₀))
      rw [ite_eq_right hmne]
  | add p q hp hq =>
    have hadd : ∀ x y : MvPolynomial ℕ A, (x + y).coeff β = x.coeff β + y.coeff β :=
      fun x y ↦ show AddMonoidAlgebra.coeff (x + y) β =
          AddMonoidAlgebra.coeff x β + AddMonoidAlgebra.coeff y β by
        rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [map_add, hadd, hadd, hp, hq]

private lemma mem_symmSubgroup_of_coeff_skewDualSchubert_one_ne_zero {A : Type*} [CommRing A]
    [Algebra ℚ A] {N : ℕ} {β : ℕ →₀ ℕ} (hβ : ∀ i ∈ β.support, i < N) {w : SymmInf}
    (hw : (skewDualSchubert A 1 w).coeff β ≠ 0) :
    w ∈ symmSubgroup (N + β.degree) ∧ coxeterLength w = β.degree := by
  classical
  set n : ℕ := β.degree
  have hdeg : coxeterLength w = n := by
    by_contra hne
    have hhom := skewDualSchubert_isHomogeneous A 1 w
    rw [coxeterLength_one, Nat.sub_zero] at hhom
    exact hw (hhom.coeff_eq_zero (by simpa [n] using Ne.symm hne))
  refine ⟨?_, hdeg⟩
  rw [← coeff_truncProj_of_lt (skewDualSchubert A 1 w) hβ,
    skewDualSchubert_eq_labeledChain_sum, map_smul, map_sum] at hw
  have hne0 : (∑ C : LabeledChain 1 w,
      truncProj A N (C.labels.map (xDiff A)).prod) ≠ 0 := fun h0 ↦ by
    simp [h0] at hw
  obtain ⟨C, -, hCne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hbd : ∀ r ∈ C.labels, r < N := fun r hr ↦ by
    by_contra hnot
    have hNr : N ≤ r := Nat.le_of_not_lt hnot
    rw [map_list_prod] at hCne
    apply hCne
    exact List.prod_eq_zero (List.mem_map.mpr ⟨xDiff A r,
      List.mem_map.mpr ⟨r, hr, rfl⟩, truncProj_xDiff_of_ge A hNr⟩)
  have hcnt : labeledChainCount C.labels 1 w ≠ 0 := by
    rw [← card_labeledChain_eq_labeledChainCount C.labels 1 w]
    exact Nat.ne_of_gt (@Fintype.card_pos _ _ ⟨⟨C, rfl⟩⟩)
  have hlen : C.labels.length = n := by
    rw [C.labels_length, coxeterLength_one, Nat.sub_zero, hdeg]
  rw [← hlen]
  exact mem_symmSubgroup_of_labeledChainCount_ne_zero (one_mem (symmSubgroup N)) hbd hcnt

/-- Finite support of `skewDualSchubert A 1 w` in each monomial coefficient `β`. -/
theorem finite_support_skewDualSchubert_one (A : Type*) [CommRing A] [Algebra ℚ A]
    (β : ℕ →₀ ℕ) :
    {w : SymmInf | (skewDualSchubert A 1 w).coeff β ≠ 0}.Finite := by
  classical
  set N : ℕ := β.support.sup id + 1
  have hβ : ∀ i ∈ β.support, i < N := fun i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hfin : {w : SymmInf | w ∈ symmSubgroup (N + β.degree)}.Finite := by
    have : Finite (symmSubgroup (N + β.degree)) :=
      Finite.of_equiv _ (symmSubgroupEquivPermFin (N + β.degree)).symm.toEquiv
    exact (Set.finite_range (fun x : symmSubgroup (N + β.degree) ↦ (x : SymmInf))).subset
      fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩
  exact hfin.subset fun w hw ↦
    (mem_symmSubgroup_of_coeff_skewDualSchubert_one_ne_zero hβ hw).1

private lemma coeff_headPoly_pow_eq_cauchyKernel {A : Type*} [CommRing A] [Algebra ℚ A]
    (N : ℕ) (α β : ℕ →₀ ℕ) (hα : ∀ i ∈ α.support, i < N)
    (hdeg : α.degree = β.degree) :
    algebraMap ℚ A (1 / ((α.degree).factorial : ℚ)) *
        ((∑ i ∈ Finset.range N,
          (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) :
            MvPolynomial (ℕ ⊕ ℕ) A)) ^ α.degree).coeff (splitFinsupp α β) =
      MvPowerSeries.coeff (splitFinsupp α β) (cauchyKernel A) := by
  classical
  set n := α.degree
  set headPoly : MvPolynomial (ℕ ⊕ ℕ) A :=
    ∑ i ∈ Finset.range N, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)
  set head : MvPowerSeries (ℕ ⊕ ℕ) A := (headPoly : MvPowerSeries (ℕ ⊕ ℕ) A)
  set tail : MvPowerSeries (ℕ ⊕ ℕ) A := cauchyExponent A - head
  have htail_supp : ∀ γ : (ℕ ⊕ ℕ) →₀ ℕ, MvPowerSeries.coeff γ tail ≠ 0 →
      ∃ j ≥ N, γ = Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 := by
    intro γ hγ
    change MvPowerSeries.coeff γ (cauchyExponent A - head) ≠ 0 at hγ
    rw [map_sub, coeff_cauchyExponent] at hγ
    have hhead : MvPowerSeries.coeff γ head =
        if ∃ i : ℕ, i < N ∧
          γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 then 1 else 0 := by
      dsimp only [head, headPoly]
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
      have hterm : ∀ i : ℕ, (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) :
          MvPolynomial (ℕ ⊕ ℕ) A).coeff γ =
          if γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 then 1 else 0 :=
        fun i ↦ by
          simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
            MvPolynomial.coeff_monomial, eq_comm]
      simp_rw [hterm]
      by_cases hex : ∃ i : ℕ, i < N ∧
          γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
      · obtain ⟨i₀, hi₀, rfl⟩ := hex
        have hex0 : ∃ i : ℕ, i < N ∧
            Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr i₀) 1 =
              Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 := ⟨i₀, hi₀, rfl⟩
        simp only [hex0, ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi
          have hne : Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr i₀) 1 ≠
              Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 := fun h ↦ by
            have h1 := DFunLike.congr_fun h (Sum.inl i)
            have hne' : i₀ ≠ i := Ne.symm hi
            simp [hne'] at h1
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hi₀) hnot
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : γ ≠ Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 :=
          fun h ↦ hex ⟨i, Finset.mem_range.mp hi, h⟩
        simp [hne]
    rw [hhead] at hγ
    by_cases hex1 : ∃ i : ℕ, i < N ∧
        γ = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
    · obtain ⟨i, hiN, rfl⟩ := hex1
      have hex1' : ∃ j < N, Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 =
          Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 := ⟨i, hiN, rfl⟩
      have hex2 : ∃ j, Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 =
          Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1 := ⟨i, rfl⟩
      simp only [hex1', hex2, ↓reduceIte, sub_self] at hγ
      exact absurd rfl hγ
    · by_cases hex2 : ∃ j, γ = Finsupp.single (Sum.inl j) 1 + Finsupp.single (Sum.inr j) 1
      · obtain ⟨j, hj⟩ := hex2
        have hjN : N ≤ j := by
          by_contra hlt
          exact hex1 ⟨j, Nat.lt_of_not_ge hlt, hj⟩
        exact ⟨j, hjN, hj⟩
      · simp [hex1, hex2] at hγ
  have htail_pow : ∀ k : ℕ, 1 ≤ k → ∀ γ : (ℕ ⊕ ℕ) →₀ ℕ,
      MvPowerSeries.coeff γ (tail ^ k) ≠ 0 → ∃ j ≥ N, γ (Sum.inl j) ≠ 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro γ hγ
      rw [pow_one] at hγ
      obtain ⟨j, hjN, rfl⟩ := htail_supp γ hγ
      exact ⟨j, hjN, by simp⟩
    | succ k hk ih =>
      intro γ hγ
      rw [pow_succ, MvPowerSeries.coeff_mul] at hγ
      obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
      rw [Finset.mem_antidiagonal] at hp
      have hp1 : MvPowerSeries.coeff p.1 (tail ^ k) ≠ 0 := fun h ↦ by simp [h] at hpne
      obtain ⟨j, hjN, hj⟩ := ih p.1 hp1
      refine ⟨j, hjN, ?_⟩
      have h1 := DFunLike.congr_fun hp (Sum.inl j)
      rw [Finsupp.add_apply] at h1
      omega
  have hc_head : MvPowerSeries.constantCoeff head = 0 := by
    simp [head, headPoly]
  have hc_tail : MvPowerSeries.constantCoeff tail = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    by_contra h0
    obtain ⟨j, _, hj⟩ := htail_supp 0 h0
    have hc := DFunLike.congr_fun hj (Sum.inl j)
    simp at hc
  have hsplit : cauchyExponent A = head + tail := (add_sub_cancel head (cauchyExponent A)).symm
  have hker : MvPowerSeries.coeff (splitFinsupp α β) (cauchyKernel A) =
      MvPowerSeries.coeff (splitFinsupp α β) (MvPowerSeries.formalExp head) := by
    rw [cauchyKernel_def, hsplit, MvPowerSeries.formalExp_add hc_head hc_tail,
      MvPowerSeries.coeff_mul, Finset.sum_eq_single (splitFinsupp α β, 0)]
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.constantCoeff_formalExp hc_tail, mul_one]
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      have hp2_ne : p.2 ≠ 0 := fun h0 ↦ hpne (Prod.ext (by simpa [h0] using hp) h0)
      have htail0 : MvPowerSeries.coeff p.2 (MvPowerSeries.formalExp tail) = 0 := by
        rw [MvPowerSeries.formalExp_def,
          PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hc_tail)]
        refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
        cases k with
        | zero => simp [MvPowerSeries.coeff_one, hp2_ne]
        | succ k =>
          by_cases hc : MvPowerSeries.coeff p.2 (tail ^ (k + 1)) = 0
          · simp [hc]
          · exfalso
            obtain ⟨j, hjN, hj⟩ := htail_pow (k + 1) (Nat.succ_pos k) p.2 hc
            have hsum := DFunLike.congr_fun hp (Sum.inl j)
            rw [Finsupp.add_apply, splitFinsupp_apply_inl] at hsum
            have hαj : α j = 0 := Finsupp.notMem_support_iff.mp fun h ↦
              Nat.not_le.mpr (hα j h) hjN
            omega
      rw [htail0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero _)) hnot
  have hhead_hom : headPoly.IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
      (MvPolynomial.isHomogeneous_X A (Sum.inl i)).mul
        (MvPolynomial.isHomogeneous_X A (Sum.inr i))
  have hsplit_deg : (splitFinsupp α β).degree = 2 * n := by
    rw [splitFinsupp_def, map_add, Finsupp.degree_mapDomain,
      Finsupp.degree_mapDomain, ← hdeg]
    change α.degree + α.degree = 2 * n
    omega
  rw [hker, MvPowerSeries.formalExp_def,
    PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hc_head)]
  rw [finsum_eq_single _ n]
  · simp [PowerSeries.coeff_exp, head, ← MvPolynomial.coe_pow]
  · intro k hkn
    have hpow_hom : (headPoly ^ k).IsHomogeneous (2 * k) := by
      simpa [smul_eq_mul] using hhead_hom.pow k
    have hc0 : (headPoly ^ k).coeff (splitFinsupp α β) = 0 :=
      hpow_hom.coeff_eq_zero (by rw [hsplit_deg]; omega)
    have hc_ps : MvPowerSeries.coeff (splitFinsupp α β) (head ^ k) = 0 := by
      rw [show head ^ k = ((headPoly ^ k : MvPolynomial (ℕ ⊕ ℕ) A) : MvPowerSeries (ℕ ⊕ ℕ) A)
        from (MvPolynomial.coe_pow (φ := headPoly) k).symm, MvPolynomial.coeff_coe]
      exact hc0
    rw [hc_ps, smul_zero]

private def pairFinset (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun p ↦ p.1 ≤ p.2

private lemma mem_pairFinset_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ pairFinset N ↔ p.1 ≤ p.2 ∧ p.2 < N := by
  simp only [pairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma headPoly_eq_sum_pairs {A : Type*} [CommRing A] (N : ℕ) :
    (∑ i ∈ Finset.range N,
      (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) : MvPolynomial (ℕ ⊕ ℕ) A)) =
      ∑ p : ↥(pairFinset N),
        MvPolynomial.rename Sum.inl (MvPolynomial.X p.1.1 : MvPolynomial ℕ A) *
          MvPolynomial.rename Sum.inr (truncProj A N (xDiff A p.1.2)) := by
  classical
  have hstep : ∀ i ∈ Finset.range N,
      (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) : MvPolynomial (ℕ ⊕ ℕ) A) =
      ∑ d ∈ Finset.Ico i N,
        MvPolynomial.rename Sum.inl (MvPolynomial.X i : MvPolynomial ℕ A) *
          MvPolynomial.rename Sum.inr (truncProj A N (xDiff A d)) := fun i hi ↦ by
    calc (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) : MvPolynomial (ℕ ⊕ ℕ) A)
        = MvPolynomial.rename Sum.inl (MvPolynomial.X i) *
            MvPolynomial.rename Sum.inr (MvPolynomial.X i) := by
          rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
      _ = MvPolynomial.rename Sum.inl (MvPolynomial.X i) *
            MvPolynomial.rename Sum.inr (∑ d ∈ Finset.Ico i N, truncProj A N (xDiff A d)) := by
          rw [sum_Ico_truncProj_xDiff A (Finset.mem_range.mp hi)]
      _ = ∑ d ∈ Finset.Ico i N,
            MvPolynomial.rename Sum.inl (MvPolynomial.X i) *
              MvPolynomial.rename Sum.inr (truncProj A N (xDiff A d)) := by
          rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep, Finset.sum_sigma',
    Finset.sum_coe_sort (pairFinset N) (fun p ↦
      MvPolynomial.rename Sum.inl (MvPolynomial.X p.1 : MvPolynomial ℕ A) *
        MvPolynomial.rename Sum.inr (truncProj A N (xDiff A p.2)))]
  refine Finset.sum_bij (fun p _ ↦ (p.1, p.2))
    (fun p hp ↦ by
      have hp' := Finset.mem_sigma.mp hp
      exact mem_pairFinset_iff.mpr ⟨(Finset.mem_Ico.mp hp'.2).1, (Finset.mem_Ico.mp hp'.2).2⟩)
    (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
    (fun ⟨i, d⟩ hid ↦ by
      obtain ⟨h1, h2⟩ := mem_pairFinset_iff.mp hid
      exact ⟨⟨i, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt h1 h2),
        Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma truncProj_skewDualSchubert_sum_eq {A : Type*} [CommRing A] (N : ℕ) (w : SymmInf) :
    (∑ C : {C : LabeledChain 1 w // ∀ d ∈ C.labels, d < N},
        truncProj A N (C.1.labels.map (xDiff A)).prod) =
      truncProj A N (∑ C : LabeledChain 1 w, (C.labels.map (xDiff A)).prod) := by
  classical
  let P : LabeledChain 1 w → Prop := fun C ↦ ∀ d ∈ C.labels, d < N
  have hpart := Fintype.sum_subtype_add_sum_subtype P
    (fun C ↦ truncProj A N (C.labels.map (xDiff A)).prod)
  have hzero : (∑ C : {C : LabeledChain 1 w // ¬ P C},
      truncProj A N (C.1.labels.map (xDiff A)).prod) = 0 := by
    refine Fintype.sum_eq_zero _ fun ⟨C, hC⟩ ↦ ?_
    simp only [P, not_forall, not_lt] at hC
    obtain ⟨d, hd, hNd⟩ := hC
    rw [map_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨xDiff A d,
      List.mem_map.mpr ⟨d, hd, rfl⟩, truncProj_xDiff_of_ge A hNd⟩)
  rw [map_sum, ← hpart, hzero, add_zero]

private noncomputable def boundedWindow (N n : ℕ) : Finset SymmInf := by
  classical
  have hfin : {w : SymmInf | w ∈ symmSubgroup (N + n)}.Finite := by
    have : Finite (symmSubgroup (N + n)) :=
      Finite.of_equiv _ (symmSubgroupEquivPermFin (N + n)).symm.toEquiv
    exact (Set.finite_range (fun x : symmSubgroup (N + n) ↦ (x : SymmInf))).subset
      fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩
  exact hfin.toFinset.filter (coxeterLength · = n)

private lemma mem_boundedWindow_iff {N n : ℕ} {w : SymmInf} :
    w ∈ boundedWindow N n ↔ w ∈ symmSubgroup (N + n) ∧ coxeterLength w = n := by
  classical
  simp only [boundedWindow, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private def pairFinEquivBoundedBiword (N n : ℕ) :
    (Fin n → ↥(pairFinset N)) ≃ {b : BoundedBiword n // ∀ m : Fin n, (b m).1.2 < N} where
  toFun f := ⟨fun m ↦ ⟨(f m).1, (mem_pairFinset_iff.mp (f m).2).1⟩,
    fun m ↦ (mem_pairFinset_iff.mp (f m).2).2⟩
  invFun b m := ⟨(b.1 m).1, mem_pairFinset_iff.mpr ⟨(b.1 m).2, b.2 m⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def iteratedMonkWindowEquiv (M : ∀ k v, MonkBijection k v) (N n : ℕ) :
    {b : BoundedBiword n // ∀ m : Fin n, (b m).1.2 < N} ≃
      Σ w : ↥(boundedWindow N n),
        RCSeq w.1 × {C : LabeledChain 1 w.1 // ∀ d ∈ C.labels, d < N} where
  toFun b :=
    let res := iteratedMonkBijection M n b.1
    have hC_lt : ∀ d ∈ res.2.2.labels, d < N := fun d hd ↦ by
      rw [iteratedMonkBijection_labels M n b.1, BoundedBiword.dWord_def, List.mem_ofFn] at hd
      obtain ⟨m, rfl⟩ := hd
      exact b.2 m
    have hcnt : labeledChainCount res.2.2.labels 1 res.1.1 ≠ 0 := by
      rw [← card_labeledChain_eq_labeledChainCount res.2.2.labels 1 res.1.1]
      exact Nat.ne_of_gt (@Fintype.card_pos _ _ ⟨⟨res.2.2, rfl⟩⟩)
    have hlen : res.2.2.labels.length = n := by
      rw [res.2.2.labels_length, res.1.2, coxeterLength_one, Nat.sub_zero]
    have hw_mem : res.1.1 ∈ symmSubgroup (N + n) := by
      have h0 := mem_symmSubgroup_of_labeledChainCount_ne_zero
        (one_mem (symmSubgroup N)) hC_lt hcnt
      rwa [hlen] at h0
    ⟨⟨res.1.1, mem_boundedWindow_iff.mpr ⟨hw_mem, res.1.2⟩⟩, res.2.1, ⟨res.2.2, hC_lt⟩⟩
  invFun := fun ⟨w, r, C⟩ ↦
    have hw_len : coxeterLength w.1 = n := (mem_boundedWindow_iff.mp w.2).2
    ⟨(iteratedMonkBijection M n).symm ⟨⟨w.1, hw_len⟩, r, C.1⟩, fun m ↦ by
      have hd := congrArg (fun p :
          Σ v : {v : SymmInf // coxeterLength v = n}, RCSeq v.1 × LabeledChain 1 v.1 ↦
          p.2.2.labels)
        ((iteratedMonkBijection M n).apply_symm_apply ⟨⟨w.1, hw_len⟩, r, C.1⟩)
      rw [iteratedMonkBijection_labels M n _, BoundedBiword.dWord_def] at hd
      have hm : (((iteratedMonkBijection M n).symm
          ⟨⟨w.1, hw_len⟩, r, C.1⟩ m).1.2) ∈ C.1.labels := by
        rw [← hd, List.mem_ofFn]
        exact ⟨m, rfl⟩
      exact C.2 _ hm⟩
  left_inv b := Subtype.ext ((iteratedMonkBijection M n).left_inv b.1)
  right_inv := fun ⟨⟨w₀, hw₀⟩, r, ⟨C₀, _⟩⟩ ↦ by
    have hw₀_len : coxeterLength w₀ = n := (mem_boundedWindow_iff.mp hw₀).2
    have hfn : ∀ (x y : Σ w : ↥(boundedWindow N n),
        RCSeq w.1 × {C : LabeledChain 1 w.1 // ∀ d ∈ C.labels, d < N}),
        x.1.1 = y.1.1 → HEq x.2.1 y.2.1 → HEq x.2.2.1 y.2.2.1 → x = y := by
      rintro ⟨⟨w₁, h₁⟩, r₁, ⟨C₁, hc₁⟩⟩ ⟨⟨w₂, h₂⟩, r₂, ⟨C₂, hc₂⟩⟩ rfl hr hC
      cases hr; cases hC; rfl
    have hheq : ∀ {a b : Σ v : {v : SymmInf // coxeterLength v = n},
        RCSeq v.1 × LabeledChain 1 v.1},
        a = b → a.1.1 = b.1.1 ∧ HEq a.2.1 b.2.1 ∧ HEq a.2.2 b.2.2 := by
      rintro a _ rfl; exact ⟨rfl, HEq.rfl, HEq.rfl⟩
    have he := hheq ((iteratedMonkBijection M n).apply_symm_apply
      ⟨⟨w₀, hw₀_len⟩, r, C₀⟩)
    exact hfn _ _ he.1 he.2.1 he.2.2

private lemma prod_X_eq_monomial_xWeight {A : Type*} [CommRing A] {n N : ℕ}
    (f : Fin n → ↥(pairFinset N)) :
    (∏ i : Fin n, (MvPolynomial.X (f i).1.1 : MvPolynomial ℕ A)) =
      MvPolynomial.monomial ((pairFinEquivBoundedBiword N n f).1.xWeight) 1 := by
  rw [BoundedBiword.xWeight_def]
  have hf : ∀ i : Fin n, (f i).1.1 = ((pairFinEquivBoundedBiword N n f).1 i).1.1 :=
    fun _ ↦ rfl
  simp_rw [hf]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      ← pow_one (MvPolynomial.X _ : MvPolynomial ℕ A), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma headPoly_pow_eq_sum_window {A : Type*} [CommRing A]
    (M : ∀ k v, MonkBijection k v) (N n : ℕ) :
    (∑ p : ↥(pairFinset N),
        MvPolynomial.rename Sum.inl (MvPolynomial.X p.1.1 : MvPolynomial ℕ A) *
          MvPolynomial.rename Sum.inr (truncProj A N (xDiff A p.1.2))) ^ n =
      ∑ w : ↥(boundedWindow N n),
        MvPolynomial.rename Sum.inl (schubertPoly A w.1) *
          MvPolynomial.rename Sum.inr
            (truncProj A N (∑ C : LabeledChain 1 w.1, (C.labels.map (xDiff A)).prod)) := by
  classical
  let e : (Fin n → ↥(pairFinset N)) ≃
      Σ w : ↥(boundedWindow N n),
        RCSeq w.1 × {C : LabeledChain 1 w.1 // ∀ d ∈ C.labels, d < N} :=
    (pairFinEquivBoundedBiword N n).trans (iteratedMonkWindowEquiv M N n)
  rw [Fintype.sum_pow]
  rw [Fintype.sum_equiv e _
    (fun q : Σ w : ↥(boundedWindow N n),
        RCSeq w.1 × {C : LabeledChain 1 w.1 // ∀ d ∈ C.labels, d < N} ↦
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial q.2.1.weight 1) *
        MvPolynomial.rename Sum.inr (truncProj A N (q.2.2.1.labels.map (xDiff A)).prod)) ?_]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hfact : (∑ r : RCSeq w.1, ∑ C : {C : LabeledChain 1 w.1 // ∀ d ∈ C.labels, d < N},
          MvPolynomial.rename Sum.inl (MvPolynomial.monomial r.weight 1) *
            MvPolynomial.rename Sum.inr (truncProj A N (C.1.labels.map (xDiff A)).prod)) =
        MvPolynomial.rename Sum.inl (∑ r : RCSeq w.1, MvPolynomial.monomial r.weight 1) *
          MvPolynomial.rename Sum.inr
            (∑ C : {C : LabeledChain 1 w.1 // ∀ d ∈ C.labels, d < N},
              truncProj A N (C.1.labels.map (xDiff A)).prod) := by
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfact, truncProj_skewDualSchubert_sum_eq]
    refine congrArg₂ (· * ·) (congrArg (MvPolynomial.rename Sum.inl) ?_) rfl
    rw [bjs_formula, bjsPoly_def]
    exact Finset.sum_congr rfl fun r _ ↦ (r.prod_X_eq_monomial A).symm
  · intro f
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod]
    have hwt : (e f).2.1.weight = (pairFinEquivBoundedBiword N n f).1.xWeight :=
      iteratedMonkBijection_weight M n (pairFinEquivBoundedBiword N n f).1
    have hl : (e f).2.2.1.labels = (pairFinEquivBoundedBiword N n f).1.dWord :=
      iteratedMonkBijection_labels M n (pairFinEquivBoundedBiword N n f).1
    have hL : (∏ i : Fin n, (MvPolynomial.X (f i).1.1 : MvPolynomial ℕ A)) =
        MvPolynomial.monomial (e f).2.1.weight 1 := by
      rw [hwt]
      exact prod_X_eq_monomial_xWeight f
    have hR : (∏ i : Fin n, truncProj A N (xDiff A (f i).1.2)) =
        truncProj A N ((e f).2.2.1.labels.map (xDiff A)).prod := by
      rw [hl, BoundedBiword.dWord_def, List.map_ofFn, List.prod_ofFn, map_prod]
      rfl
    exact congrArg₂ (· * ·) (congrArg (MvPolynomial.rename Sum.inl) hL)
      (congrArg (MvPolynomial.rename Sum.inr) hR)

private lemma cauchyKernel_eq_cauchyProdSeries_aux {A : Type*} [CommRing A] [Algebra ℚ A]
    (M : ∀ k v, MonkBijection k v) (α β : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (splitFinsupp α β) (cauchyKernel A) =
      MvPowerSeries.coeff (splitFinsupp α β)
        (cauchyProdSeries (schubertPoly A) (skewDualSchubert A 1)) := by
  classical
  rw [coeff_cauchyProdSeries]
  by_cases hdeg : α.degree = β.degree
  · set n := α.degree
    set N : ℕ := (α.support ∪ β.support).sup id + 1
    have hα : ∀ i ∈ α.support, i < N := fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hi))
    have hβ : ∀ i ∈ β.support, i < N := fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right _ hi))
    rw [← coeff_headPoly_pow_eq_cauchyKernel N α β hα hdeg, headPoly_eq_sum_pairs,
      headPoly_pow_eq_sum_window M N n, MvPolynomial.coeff_sum, Finset.mul_sum]
    have hterm : ∀ w : ↥(boundedWindow N n),
        algebraMap ℚ A (1 / (n.factorial : ℚ)) *
          (MvPolynomial.rename Sum.inl (schubertPoly A w.1) *
            MvPolynomial.rename Sum.inr
              (truncProj A N (∑ C : LabeledChain 1 w.1,
                (C.labels.map (xDiff A)).prod))).coeff (splitFinsupp α β) =
        (schubertPoly A w.1).coeff α * (skewDualSchubert A 1 w.1).coeff β := fun w ↦ by
      have hpoly : ∀ p q : MvPolynomial ℕ A,
          (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q).coeff (splitFinsupp α β) =
            p.coeff α * q.coeff β := fun p q ↦ by
        change MvPowerSeries.coeff (splitFinsupp α β)
            (((MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q :
              MvPolynomial (ℕ ⊕ ℕ) A) : MvPowerSeries (ℕ ⊕ ℕ) A)) = _
        rw [MvPolynomial.coe_mul, ← inX_def, ← inY_def, coeff_inX_mul_inY]
      rw [hpoly, mul_left_comm, skewDualSchubert_eq_labeledChain_sum,
        coxeterLength_one, Nat.sub_zero, (mem_boundedWindow_iff.mp w.2).2,
        MvPolynomial.coeff_smul, smul_eq_mul, coeff_truncProj_of_lt _ hβ]
    have hsum_w : (∑ w : ↥(boundedWindow N n), algebraMap ℚ A (1 / ((α.degree).factorial : ℚ)) *
          (MvPolynomial.rename Sum.inl (schubertPoly A w.1) *
            MvPolynomial.rename Sum.inr
              (truncProj A N (∑ C : LabeledChain 1 w.1,
                (C.labels.map (xDiff A)).prod))).coeff (splitFinsupp α β)) =
        ∑ w : ↥(boundedWindow N n),
          (schubertPoly A w.1).coeff α * (skewDualSchubert A 1 w.1).coeff β :=
      Finset.sum_congr rfl fun w _ ↦ hterm w
    rw [hsum_w]
    have hfin_supp : (Function.support fun w : SymmInf ↦
        (schubertPoly A w).coeff α * (skewDualSchubert A 1 w).coeff β).Finite :=
      (finite_support_skewDualSchubert_one A β).subset fun w hw h0 ↦ hw (by simp [h0])
    rw [finsum_eq_sum _ hfin_supp]
    let S : Finset ↥(boundedWindow N n) :=
      Finset.univ.filter fun w : ↥(boundedWindow N n) ↦ w.1 ∈ hfin_supp.toFinset
    have hsub : (∑ w ∈ hfin_supp.toFinset,
          (schubertPoly A w).coeff α * (skewDualSchubert A 1 w).coeff β) =
        ∑ w ∈ S, (schubertPoly A w.1).coeff α * (skewDualSchubert A 1 w.1).coeff β := by
      refine Finset.sum_bij (fun w hw ↦
          have hmem : w ∈ boundedWindow N n := by
            rw [Set.Finite.mem_toFinset, Function.mem_support] at hw
            have hw_sk : (skewDualSchubert A 1 w).coeff β ≠ 0 := fun h ↦ hw (by simp [h])
            have hres := mem_symmSubgroup_of_coeff_skewDualSchubert_one_ne_zero hβ hw_sk
            exact mem_boundedWindow_iff.mpr ⟨hdeg ▸ hres.1, hres.2.trans hdeg.symm⟩
          ⟨w, hmem⟩)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w hw ↦ ⟨w.1, (Finset.mem_filter.mp hw).2, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw_not ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      Function.mem_support, not_not] at hw_not
    exact hw_not
  · rw [coeff_cauchyKernel, ite_eq_right (fun heq ↦ hdeg (by rw [heq]))]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
    by_cases hw : coxeterLength w = α.degree
    · have hsk0 : (skewDualSchubert A 1 w).coeff β = 0 := by
        have hhom := skewDualSchubert_isHomogeneous A 1 w
        rw [coxeterLength_one, Nat.sub_zero] at hhom
        exact hhom.coeff_eq_zero (by rw [← hw] at hdeg; exact Ne.symm hdeg)
      rw [hsk0, mul_zero]
    · have hsc0 : (schubertPoly A w).coeff α = 0 :=
        (schubertPoly_isHomogeneous w).coeff_eq_zero (Ne.symm hw)
      rw [hsc0, zero_mul]

/-- Bijective Cauchy identity proved via any family
of weight-preserving Monk bijections `M : ∀ k v, MonkBijection k v`:
$e^{\sum_i x_i y_i} = \sum_{w \in S_\infty} \mathfrak{S}_w(x) \mathfrak{D}_{1,w}(y)$. -/
theorem cauchyKernel_eq_cauchyProdSeries_of_monkBijection (A : Type*) [CommRing A] [Algebra ℚ A]
    (M : ∀ k v, MonkBijection k v) :
    cauchyKernel A = cauchyProdSeries (schubertPoly A) (skewDualSchubert A 1) := by
  ext γ
  rw [eq_splitFinsupp γ]
  exact cauchyKernel_eq_cauchyProdSeries_aux M _ _

/-- Cauchy identity for ordinary Schubert polynomials and skew dual Schubert polynomials
$\mathfrak{D}_{1,w}$, proved using `fiberMonkBijection`. -/
theorem cauchyKernel_eq_cauchyProdSeries_skewDualSchubert (A : Type*) [CommRing A] [Algebra ℚ A] :
    cauchyKernel A = cauchyProdSeries (schubertPoly A) (skewDualSchubert A 1) :=
  cauchyKernel_eq_cauchyProdSeries_of_monkBijection A fiberMonkBijection

/-- Topological `HasSum` form of the Cauchy identity:
$\sum_{w \in S_\infty} \mathfrak{S}_w(x) \mathfrak{D}_{1,w}(y) = e^{\sum_i x_i y_i}$ in
`MvPowerSeries (ℕ ⊕ ℕ) A`. -/
theorem hasSum_cauchyKernel_skewDualSchubert (A : Type*) [CommRing A] [Algebra ℚ A]
    [TopologicalSpace A] :
    HasSum (fun w : SymmInf ↦ inX (schubertPoly A w) * inY (skewDualSchubert A 1 w))
      (cauchyKernel A) := by
  rw [cauchyKernel_eq_cauchyProdSeries_skewDualSchubert A]
  exact hasSum_cauchyProdSeries (schubertPoly A) (skewDualSchubert A 1) fun _ β ↦
    (finite_support_skewDualSchubert_one A β).subset fun _ hw h0 ↦ hw (by simp [h0])

/-- Biorthogonality $\langle \mathfrak{S}_u, \mathfrak{D}_{1,w} \rangle = \delta_{u,w}$ derived from
the bijective Cauchy identity for any Monk bijection family `M`. -/
theorem isDualSchubert_skewDualSchubert_one_of_monkBijection (A : Type*) [CommRing A]
    [Algebra ℚ A] (M : ∀ k v, MonkBijection k v) (w : SymmInf) :
    IsDualSchubert A w (skewDualSchubert A 1 w) := by
  classical
  have hser : cauchyProdSeries (schubertPoly A) (skewDualSchubert A 1) =
      cauchyProdSeries (schubertPolyBasis A) (skewDualSchubert A 1) := by
    ext γ
    rw [eq_splitFinsupp γ, coeff_cauchyProdSeries, coeff_cauchyProdSeries]
    simp_rw [schubertPolyBasis_apply]
  have hcauchy : cauchyKernel A =
      cauchyProdSeries (schubertPolyBasis A) (skewDualSchubert A 1) :=
    (cauchyKernel_eq_cauchyProdSeries_of_monkBijection A M).trans hser
  have hdual := (cauchy_identity_iff (schubertPolyBasis A) (skewDualSchubert A 1)
    (finite_support_skewDualSchubert_one A)).mpr hcauchy
  intro u
  have h := hdual u w
  rw [schubertPolyBasis_apply] at h
  by_cases huw : u = w
  · rw [ite_eq_left huw] at h ⊢; exact h
  · rw [ite_eq_right huw] at h ⊢; exact h

/-- Biorthogonality $\langle \mathfrak{S}_u, \mathfrak{D}_{1,w} \rangle = \delta_{u,w}$. -/
theorem isDualSchubert_skewDualSchubert_one (A : Type*) [CommRing A] [Algebra ℚ A]
    (w : SymmInf) :
    IsDualSchubert A w (skewDualSchubert A 1 w) :=
  isDualSchubert_skewDualSchubert_one_of_monkBijection A fiberMonkBijection w

/-- Postnikov–Stanley theorem: $\mathfrak{D}_w = \mathfrak{D}_{1,w}$,
proved combinatorially from any Monk bijection family `M`. -/
theorem dualSchubert_eq_skewDualSchubert_one_of_monkBijection (A : Type*) [CommRing A]
    [Algebra ℚ A] (M : ∀ k v, MonkBijection k v) (w : SymmInf) :
    dualSchubert A w = skewDualSchubert A 1 w :=
  dualSchubert_eq_of_isDualSchubert (isDualSchubert_skewDualSchubert_one_of_monkBijection A M w)

/-- **Main theorem** (`\label{t:dual-def}`, Postnikov–Stanley): for every $w \in S_\infty$,
$\mathfrak{D}_w = \mathfrak{D}_{1,w}$. -/
theorem dualSchubert_eq_skewDualSchubert_one (A : Type*) [CommRing A] [Algebra ℚ A]
    (w : SymmInf) :
    dualSchubert A w = skewDualSchubert A 1 w :=
  dualSchubert_eq_skewDualSchubert_one_of_monkBijection A fiberMonkBijection w

end CauchyProofOfDualDef

end Papers.arxiv_2311_18099
