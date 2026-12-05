module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.FiniteFieldPointCount

public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Prime Reduction and Stratum Characteristic Polynomials

Formalization of the induced adjoint prime-reduction step of Lemma 5.2 and
Theorem 2.1 of Hang Cai, Houshan Fu, and Suijie Wang,
*"One-element Extensions of Hyperplane Arrangements"* (`arXiv:2308.09885`):

- **Rational induced adjoint & Lemma 5.2**:
  - `inducedAdjointRat`, `inducedAdjointArr_real_orderIso_rat`, and
    `exists_nat_bound_modPrime_congr`: for any integer arrangement `B` in `ℝ^d` and
    `(α, a) : (Fin d → ℤ) × ℤ`, sufficiently large primes `p` induce order isomorphisms on
    `AffineFlat A`, `AffineFlat (inducedAdjointArr A)`, and `AffineFlat (extendArr A ...)`.
- **Theorem 2.1 & `stratumCharPoly`**:
  - `affineFlatOrderIso_extendArr_of_mem_arrStratum`, `stratumCharPoly`, and
    `stratumCharPoly_eq_charPolyExt_extendArr`: for an essential arrangement `A`,
    `charPolyExt (extendArr A α a)` is constant on each stratum
    `arrStratum (inducedAdjointArr A) X`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module Polynomial

/-! ### 1. Rational induced adjoint and Lemma 5.2 -/

section PrimeReduction

lemma normalVec_inducedAdjointArr_inl {F : Type*} [Field F] {d m : ℕ}
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (v : zeroFlats A) :
    normalVec (inducedAdjointArr A) (Sum.inl v) = Fin.snoc v.1 (-1) := by
  ext k
  rw [normalVec_apply_eq, inducedAdjointArr_inl, inducedAdjointZero_apply, hypPair_def]
  simp [dotForm_apply, Pi.single_apply]

lemma normalVec_inducedAdjointArr_inr {F : Type*} [Field F] {d m : ℕ}
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (L : oneFlats A) :
    normalVec (inducedAdjointArr A) (Sum.inr L) = Fin.snoc (oneFlatGen A L) 0 := by
  ext k
  rw [normalVec_apply_eq, inducedAdjointArr_inr, inducedAdjointOne_apply, hypPair_def]
  simp [dotForm_apply, Pi.single_apply]

/-- Rational realization of the induced adjoint arrangement `inducedAdjointArr (intHypArr ℝ B)`. -/
@[expose] noncomputable def inducedAdjointRat {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ) :
    (zeroFlats (intHypArr ℝ B) ⊕ oneFlats (intHypArr ℝ B)) → (Fin (d + 1) → ℤ) × ℤ :=
  Sum.elim (fun v ↦ (zeroFlatRatWitness B v, 0))
    (fun L ↦ (Fin.snoc (oneFlatRatWitness B L) 0, 0))

@[simp]
lemma inducedAdjointRat_inl {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (v : zeroFlats (intHypArr ℝ B)) :
    inducedAdjointRat B (Sum.inl v) = (zeroFlatRatWitness B v, 0) := rfl

@[simp]
lemma inducedAdjointRat_inr {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (L : oneFlats (intHypArr ℝ B)) :
    inducedAdjointRat B (Sum.inr L) = (Fin.snoc (oneFlatRatWitness B L) 0, 0) := rfl

lemma scale_hypPair_zero_eq {F : Type*} [Field F] {n : ℕ} (u : Fin n → F) {c : F}
    (hc : c ≠ 0) :
    affineHyperplaneSet (hypPair (c • u) 0) = affineHyperplaneSet (hypPair u 0) := by
  ext x; simp only [mem_affineHyperplaneSet_hypPair, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, c * u i * x i = c * ∑ i : Fin n, u i * x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc, fun h ↦ by rw [h, mul_zero]⟩

lemma affineHyperplaneSet_intHypArr_inducedAdjointRat {d m : ℕ}
    (B : Fin m → (Fin d → ℤ) × ℤ)
    (k : zeroFlats (intHypArr ℝ B) ⊕ oneFlats (intHypArr ℝ B)) :
    affineHyperplaneSet (intHypArr ℝ (inducedAdjointRat B) k) =
      affineHyperplaneSet (inducedAdjointArr (intHypArr ℝ B) k) := by
  let A := intHypArr ℝ B
  rcases k with v | L
  · obtain ⟨c, hc, hceq⟩ := (exists_zeroFlatRatWitness B v).choose_spec
    have h2 : intHypArr ℝ (inducedAdjointRat B) (Sum.inl v) =
        hypPair (c • Fin.snoc v.1 (-1)) 0 := by
      rw [intHypArr_apply, inducedAdjointRat_inl, zeroFlatRatWitness_def, ← hceq]; simp
    rw [h2, inducedAdjointArr_inl, inducedAdjointZero_apply]; exact scale_hypPair_zero_eq _ hc
  · obtain ⟨c, hc, hceq⟩ := (exists_oneFlatRatWitness B L).choose_spec
    have hsnoc : (fun t : Fin (d + 1) ↦
        ((Fin.snoc (oneFlatRatWitness B L) 0 : Fin (d + 1) → ℤ) t : ℝ)) =
        c • Fin.snoc (oneFlatGen A L) 0 := by
      ext t; refine Fin.lastCases (by simp) (fun j ↦ ?_) t
      simp [oneFlatRatWitness_def, congrFun hceq j, A]
    have h2 : intHypArr ℝ (inducedAdjointRat B) (Sum.inr L) =
        hypPair (c • Fin.snoc (oneFlatGen A L) 0) 0 := by
      rw [intHypArr_apply, inducedAdjointRat_inr, ← hsnoc]; simp
    rw [h2, inducedAdjointArr_inr, inducedAdjointOne_apply]; exact scale_hypPair_zero_eq _ hc

/-- Canonical order isomorphism identifying `AffineFlat (inducedAdjointArr (intHypArr ℝ B))`
with `AffineFlat (intHypArr ℝ (inducedAdjointRat B))` on the same underlying flat sets. -/
noncomputable def inducedAdjointArr_real_orderIso_rat {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ) :
    AffineFlat (inducedAdjointArr (intHypArr ℝ B)) ≃o
      AffineFlat (intHypArr ℝ (inducedAdjointRat B)) := by
  classical
  let A := intHypArr ℝ B
  have h_nz : ∀ k : zeroFlats A ⊕ oneFlats A,
      (inducedAdjointArr A k).1 ≠ 0 ∧ (intHypArr ℝ (inducedAdjointRat B) k).1 ≠ 0 := by
    rintro (v | L)
    · obtain ⟨c, hc, hceq⟩ := (exists_zeroFlatRatWitness B v).choose_spec
      refine ⟨?_, ?_⟩
      · rw [inducedAdjointArr_inl, inducedAdjointZero_apply, hypPair_def, ne_eq,
          dotForm_eq_zero_iff]
        intro h0; simpa using congrFun h0 (Fin.last d)
      · rw [intHypArr_apply, inducedAdjointRat_inl, hypPair_def, ne_eq, dotForm_eq_zero_iff]
        intro h0
        have hlast : ((zeroFlatRatWitness B v (Fin.last d) : ℤ) : ℝ) = c * (-1) := by
          simpa [zeroFlatRatWitness_def] using congrFun hceq (Fin.last d)
        have h0d := congrFun h0 (Fin.last d)
        simp only [Pi.zero_apply, Int.cast_eq_zero] at h0d
        rw [h0d, Int.cast_zero] at hlast
        simp [hc] at hlast
    · obtain ⟨c, hc, hceq⟩ := (exists_oneFlatRatWitness B L).choose_spec
      refine ⟨?_, ?_⟩
      · rw [inducedAdjointArr_inr, inducedAdjointOne_apply, hypPair_def, ne_eq,
          dotForm_eq_zero_iff]
        intro h0; apply oneFlatGen_ne_zero A L; ext j; simpa using congrFun h0 (Fin.castSucc j)
      · rw [intHypArr_apply, inducedAdjointRat_inr, hypPair_def, ne_eq, dotForm_eq_zero_iff]
        intro h0; apply oneFlatGen_ne_zero A L; ext j
        have h0j := congrFun h0 (Fin.castSucc j)
        simp only [Fin.snoc_castSucc, Pi.zero_apply, Int.cast_eq_zero] at h0j
        have hj : ((oneFlatRatWitness B L j : ℤ) : ℝ) = c * oneFlatGen A L j := by
          simpa [oneFlatRatWitness_def] using congrFun hceq j
        rw [h0j, Int.cast_zero] at hj
        exact (mul_eq_zero.mp hj.symm).resolve_left hc
  exact affineFlatOrderIsoOfSameHyperplanes _ _
    (fun k _ ↦ ⟨k, (h_nz k).2, affineHyperplaneSet_intHypArr_inducedAdjointRat B k⟩)
    (fun k _ ↦ ⟨k, (h_nz k).1, (affineHyperplaneSet_intHypArr_inducedAdjointRat B k).symm⟩)

/-- **Lemma 5.2**: for any integer hyperplane arrangement `B` in `ℝ^d` and any
integer hyperplane `(α, a) : (Fin d → ℤ) × ℤ`, there exists `N : ℕ` such that for all primes
`p > N`, `A`, `inducedAdjointArr A`, and `extendArr A α a` are all order-isomorphic to their
mod-`p` reductions. -/
theorem exists_nat_bound_modPrime_congr {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (α : Fin d → ℤ) (a : ℤ) :
    ∃ N : ℕ, ∀ p : ℕ, [Fact (Nat.Prime p)] → N < p →
      Nonempty (AffineFlat (intHypArr ℝ B) ≃o AffineFlat (modPrimeArr B p)) ∧
      Nonempty (AffineFlat (inducedAdjointArr (intHypArr ℝ B)) ≃o
        AffineFlat (modPrimeArr (inducedAdjointRat B) p)) ∧
      Nonempty (AffineFlat (extendArr (intHypArr ℝ B) (fun j ↦ (α j : ℝ)) (a : ℝ)) ≃o
        AffineFlat (extendArr (modPrimeArr B p) (fun j ↦ (α j : ZMod p)) (a : ZMod p))) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_bound_affineFlatOrderIso_modPrime B
  obtain ⟨N₂, hN₂⟩ := exists_nat_bound_affineFlatOrderIso_modPrime (inducedAdjointRat B)
  let B' : Fin (m + 1) → (Fin d → ℤ) × ℤ := Fin.snoc B (α, a)
  obtain ⟨N₃, hN₃⟩ := exists_nat_bound_affineFlatOrderIso_modPrime B'
  let e_adj := inducedAdjointArr_real_orderIso_rat B
  refine ⟨max N₁ (max N₂ N₃), fun p hp hNp ↦ ?_⟩
  obtain ⟨e₁⟩ := hN₁ p (lt_of_le_of_lt (le_max_left _ _) hNp)
  obtain ⟨e₂⟩ := hN₂ p (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hNp)
  obtain ⟨e₃⟩ := hN₃ p (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hNp)
  have hextR : extendArr (intHypArr ℝ B) (fun j ↦ (α j : ℝ)) (a : ℝ) = intHypArr ℝ B' := by
    ext i : 1; refine Fin.lastCases ?_ ?_ i
    · rw [extendArr_last, intHypArr_apply]; simp [B']
    · intro j; rw [extendArr_castSucc, intHypArr_apply, intHypArr_apply]; simp [B']
  have hextP : extendArr (modPrimeArr B p) (fun j ↦ (α j : ZMod p)) (a : ZMod p) =
      modPrimeArr B' p := by
    ext i : 1; refine Fin.lastCases ?_ ?_ i
    · rw [extendArr_last, modPrimeArr_apply]; simp [B']
    · intro j; rw [extendArr_castSucc, modPrimeArr_apply, modPrimeArr_apply]; simp [B']
  refine ⟨⟨e₁⟩, ⟨e_adj.trans e₂⟩, ?_⟩
  rw [hextR, hextP]; exact ⟨e₃⟩

end PrimeReduction

/-! ### 2. Theorem 2.1: Stratum invariance of one-element extensions -/

section Theorem21

lemma finrank_ker_add_one_of_ne_zero {F : Type*} [Field F] {d : ℕ}
    {φ : (Fin d → F) →ₗ[F] F} (hφ : φ ≠ 0) :
    finrank F ↥(LinearMap.ker φ) + 1 = d := by
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hpos : 0 < finrank F ↥(LinearMap.range φ) := by
    rw [finrank_pos_iff, nontrivial_iff]
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hφ
    exact ⟨⟨φ x, x, rfl⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩
  have hr1 : finrank F ↥(LinearMap.range φ) = 1 :=
    Nat.le_antisymm (by simpa using Submodule.finrank_le (LinearMap.range φ)) hpos
  have hfin : finrank F (Fin d → F) = d := by simp
  omega

private lemma finrank_inf_ker_eq {F : Type*} [Field F] {d : ℕ}
    (W : Submodule F (Fin d → F)) {φ : (Fin d → F) →ₗ[F] F} (hnot : ¬ W ≤ LinearMap.ker φ) :
    finrank F ↥(W ⊓ LinearMap.ker φ) + 1 = finrank F W := by
  have hφ : φ ≠ 0 := fun h0 ↦ hnot (by simp [h0])
  have hlt : LinearMap.ker φ < W ⊔ LinearMap.ker φ :=
    lt_of_le_of_ne le_sup_right fun h ↦ hnot (le_trans le_sup_left (le_of_eq h.symm))
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : finrank F ↥(W ⊔ LinearMap.ker φ) ≤ d := by
    simpa using Submodule.finrank_le (W ⊔ LinearMap.ker φ)
  have h3 := finrank_ker_add_one_of_ne_zero hφ
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker φ)
  omega

private lemma iInf_ker_eq_bot_of_isEssentialArr {F : Type*} [Field F] {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A) :
    (⨅ j : Fin m, LinearMap.ker (A j).1) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; ext k
  have hk : (Pi.single k (1 : F) : Fin d → F) ∈ Submodule.span F (Set.range (normalVec A)) := by
    rw [(isEssentialArr_def A).mp hA]; trivial
  have h0 : ∀ v ∈ Submodule.span F (Set.range (normalVec A)), dotForm v x = 0 := by
    intro v hv; induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; rw [dotForm_normalVec]
                 exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx j)
    | zero => simp
    | add u w _ _ hu hw =>
      have : dotForm (u + w) x = dotForm u x + dotForm w x := by
        simp only [dotForm_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [this, hu, hw, add_zero]
    | smul c u _ hu =>
      have : dotForm (c • u) x = c * dotForm u x := by
        simp only [dotForm_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      rw [this, hu, mul_zero]
  simpa [dotForm_apply, Pi.single_apply] using h0 _ hk

private lemma exists_oneFlat_not_le_ker {F : Type*} [Field F] {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {S : Finset (Fin m)} {φ : (Fin d → F) →ₗ[F] F}
    (hnot : ¬ (⨅ j ∈ S, LinearMap.ker (A j).1) ≤ LinearMap.ker φ) :
    ∃ L : oneFlats A,
      L.1 ≤ (⨅ j ∈ S, LinearMap.ker (A j).1) ∧ oneFlatGen A L ∉ LinearMap.ker φ := by
  classical
  have hbot := iInf_ker_eq_bot_of_isEssentialArr hA
  suffices h : ∀ (n : ℕ) (T : Finset (Fin m)),
      finrank F ↥(⨅ j ∈ T, LinearMap.ker (A j).1) = n →
      ¬ (⨅ j ∈ T, LinearMap.ker (A j).1) ≤ LinearMap.ker φ →
      ∃ L : oneFlats A,
        L.1 ≤ (⨅ j ∈ T, LinearMap.ker (A j).1) ∧ oneFlatGen A L ∉ LinearMap.ker φ from
    h _ S rfl hnot
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hT
    set W : Submodule F (Fin d → F) := ⨅ j ∈ T, LinearMap.ker (A j).1
    have hn_pos : 0 < n := by
      by_contra h0; push Not at h0; interval_cases n
      exact hT ((Submodule.finrank_eq_zero.mp hn) ▸ bot_le)
    by_cases hn1 : n = 1
    · let T' := T.filter fun j ↦ (A j).1 ≠ 0
      have hW_eq : (⋂ j ∈ T', affineHyperplaneSet (linearizeArr A j)) = (W : Set (Fin d → F)) := by
        ext x; simp only [Set.mem_iInter, Finset.mem_filter, T', linearizeArr_apply,
          mem_affineHyperplaneSet_iff, SetLike.mem_coe, W, Submodule.mem_iInf, LinearMap.mem_ker]
        exact ⟨fun h j hj ↦ if hj0 : (A j).1 = 0 then by simp [hj0] else h j ⟨hj, hj0⟩,
          fun h j hj ↦ h j hj.1⟩
      let X0 : AffineFlat (linearizeArr A) := ⟨OrderDual.toDual (W : Set (Fin d → F)),
        mem_affineFlatFinset_iff.mpr ⟨⟨0, by simp [W]⟩, T',
          fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2], hW_eq⟩⟩
      have hX0_span : vectorSpan F X0.set = W := by
        change vectorSpan F (W : Set (Fin d → F)) = W
        refine le_antisymm
          (by rw [vectorSpan_def, Submodule.span_le]
              rintro _ ⟨u, hu, v, hv, rfl⟩; exact W.sub_mem hu hv)
          (fun w hw ↦ by simpa [vsub_eq_sub] using vsub_mem_vectorSpan F hw W.zero_mem)
      let L : oneFlats A := ⟨W, mem_oneFlats_iff.mpr ⟨hn1 ▸ hn, X0, hX0_span⟩⟩
      refine ⟨L, le_rfl, fun hmem ↦ hT ?_⟩
      change L.1 ≤ LinearMap.ker φ
      rw [← span_oneFlatGen_eq A L, Submodule.span_singleton_le_iff_mem]; exact hmem
    · have hinf_eq := finrank_inf_ker_eq W hT
      have hinf_pos : 0 < finrank F ↥(W ⊓ LinearMap.ker φ) := by omega
      have hex_j : ∃ j₀ : Fin m, ¬ (W ⊓ LinearMap.ker φ) ≤ LinearMap.ker (A j₀).1 := by
        by_contra hall; push Not at hall
        have hle : W ⊓ LinearMap.ker φ ≤ ⊥ := hbot ▸ le_iInf hall
        rw [eq_bot_iff.mpr hle, finrank_bot] at hinf_pos; omega
      obtain ⟨j₀, hj₀⟩ := hex_j
      set W' : Submodule F (Fin d → F) := ⨅ j ∈ insert j₀ T, LinearMap.ker (A j).1
      have hW'_eq : W' = W ⊓ LinearMap.ker (A j₀).1 := by ext x; simp [W', W, and_comm]
      have hW'_lt : W' < W := by
        rw [hW'_eq]; refine lt_of_le_of_ne inf_le_left fun h ↦ hj₀ ?_
        exact le_trans inf_le_left (le_trans (le_of_eq h.symm) inf_le_right)
      have hW'_not : ¬ W' ≤ LinearMap.ker φ := by
        intro hle
        have hW'le : W' ≤ W ⊓ LinearMap.ker φ :=
          le_inf (by change W' ≤ W; rw [hW'_eq]; exact inf_le_left) hle
        have hW'fr : finrank F ↥W' + 1 = finrank F W := by
          have := finrank_inf_ker_eq W (fun hWle ↦ hj₀ (le_trans inf_le_left hWle))
          rwa [← hW'_eq] at this
        have hW'eq_inf : W' = W ⊓ LinearMap.ker φ :=
          Submodule.eq_of_le_of_finrank_eq hW'le (by omega)
        apply hj₀; rw [← hW'eq_inf]; change W' ≤ LinearMap.ker (A j₀).1
        rw [hW'_eq]; exact inf_le_right
      obtain ⟨L, hLW', hLφ⟩ :=
        ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hW'_lt) (insert j₀ T) rfl hW'_not
      refine ⟨L, le_trans hLW' ?_, hLφ⟩; change W' ≤ W; rw [hW'_eq]; exact inf_le_left

private lemma exists_zeroFlat_mem_of_isEssentialArr {F : Type*} [Field F] {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {S : Finset (Fin m)} (hne : (⋂ j ∈ S, affineHyperplaneSet (A j)).Nonempty) :
    ∃ v : zeroFlats A, v.1 ∈ ⋂ j ∈ S, affineHyperplaneSet (A j) := by
  classical
  have hbot := iInf_ker_eq_bot_of_isEssentialArr hA
  suffices h : ∀ (n : ℕ) (T : Finset (Fin m)),
      (⋂ j ∈ T, affineHyperplaneSet (A j)).Nonempty →
      finrank F (vectorSpan F (⋂ j ∈ T, affineHyperplaneSet (A j))) = n →
      ∃ v : zeroFlats A, v.1 ∈ ⋂ j ∈ T, affineHyperplaneSet (A j) from h _ S hne rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hneT hn
    set Z := ⋂ j ∈ T, affineHyperplaneSet (A j)
    by_cases hn0 : n = 0
    · obtain ⟨x₀, hx₀⟩ := hneT
      have hvs0 : vectorSpan F Z = ⊥ := Submodule.finrank_eq_zero.mp (hn0 ▸ hn)
      have hZ_eq : Z = {x₀} := by
        ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (Set.mem_singleton_iff.mp hx).symm ▸ hx₀⟩
        have hmem := vsub_mem_vectorSpan F hx hx₀
        rw [hvs0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
        exact Set.mem_singleton_iff.mpr hmem
      let T' := T.filter fun j ↦ (A j).1 ≠ 0
      have hT'_eq : (⋂ j ∈ T', affineHyperplaneSet (A j)) = {x₀} := by
        rw [← hZ_eq]; ext x; simp only [Set.mem_iInter, Finset.mem_filter, T', Z]
        refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ h j hj.1⟩
        by_cases hj0 : (A j).1 = 0
        · have hx₀j := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ j hj)
          rw [mem_affineHyperplaneSet_iff, hj0, LinearMap.zero_apply] at *; exact hx₀j
        · exact h j ⟨hj, hj0⟩
      exact ⟨⟨x₀, mem_zeroFlats_iff.mpr (mem_affineFlatFinset_iff.mpr
        ⟨⟨x₀, rfl⟩, T', fun j hj ↦ (Finset.mem_filter.mp hj).2, hT'_eq⟩)⟩, hx₀⟩
    · have hvs_eq : vectorSpan F Z = ⨅ j ∈ T, LinearMap.ker (A j).1 :=
        vectorSpan_affineFlat_eq_iInf_ker hneT rfl
      have hex_j : ∃ j₀ : Fin m, ¬ vectorSpan F Z ≤ LinearMap.ker (A j₀).1 := by
        by_contra hall; push Not at hall
        have hle : vectorSpan F Z ≤ ⊥ := hbot ▸ le_iInf hall
        have h0 : finrank F (vectorSpan F Z) = 0 := by rw [eq_bot_iff.mpr hle, finrank_bot]
        omega
      obtain ⟨j₀, hj₀⟩ := hex_j
      obtain ⟨w, hwZ, hwj₀⟩ := IsConcreteLE.not_le_iff_exists.mp hj₀
      obtain ⟨x₀, hx₀⟩ := hneT
      let c : F := ((A j₀).2 - (A j₀).1 x₀) * ((A j₀).1 w)⁻¹
      have hx₁ : x₀ + c • w ∈ ⋂ j ∈ insert j₀ T, affineHyperplaneSet (A j) := by
        rw [Set.mem_iInter₂]; intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · rw [mem_affineHyperplaneSet_iff, map_add, map_smul, smul_eq_mul]
          have hne0 : (A j).1 w ≠ 0 := fun h ↦ hwj₀ (LinearMap.mem_ker.mpr h)
          dsimp only [c]; field_simp [hne0]; ring
        · rw [mem_affineHyperplaneSet_iff, map_add, map_smul, smul_eq_mul]
          have hw0 : (A j).1 w = 0 := LinearMap.mem_ker.mp
            ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (hvs_eq ▸ hwZ) j) hjT)
          rw [hw0, mul_zero, add_zero]
          exact mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ j hjT)
      set Z' := ⋂ j ∈ insert j₀ T, affineHyperplaneSet (A j)
      have hvs'_eq : vectorSpan F Z' = vectorSpan F Z ⊓ LinearMap.ker (A j₀).1 := by
        rw [vectorSpan_affineFlat_eq_iInf_ker ⟨_, hx₁⟩ rfl, hvs_eq]; ext x; simp [and_comm]
      have hvs'_lt : vectorSpan F Z' < vectorSpan F Z := by
        rw [hvs'_eq]; exact lt_of_le_of_ne inf_le_left
          (fun h ↦ hwj₀ (le_trans (le_of_eq h.symm) inf_le_right hwZ))
      obtain ⟨v, hv⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hvs'_lt) (insert j₀ T)
        ⟨_, hx₁⟩ rfl
      exact ⟨v, Set.mem_iInter₂.mpr fun j hj ↦
        Set.mem_iInter₂.mp hv j (Finset.mem_insert_of_mem hj)⟩

/-- **Theorem 2.1**: for an essential arrangement `A` and
`X : AffineFlat (inducedAdjointArr A)`, any two hyperplanes `(α, a)` and `(α', a')` in the same
stratum `arrStratum (inducedAdjointArr A) X` yield order-isomorphic one-element extensions
`AffineFlat (extendArr A α a) ≃o AffineFlat (extendArr A α' a')`. -/
noncomputable def affineFlatOrderIso_extendArr_of_mem_arrStratum {F : Type*} [Field F] {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {X : AffineFlat (inducedAdjointArr A)} {α α' : Fin d → F} {a a' : F}
    (hp : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X)
    (hp' : Fin.snoc α' a' ∈ arrStratum (inducedAdjointArr A) X) :
    AffineFlat (extendArr A α a) ≃o AffineFlat (extendArr A α' a') := by
  classical
  have hstratum_iff : ∀ k : zeroFlats A ⊕ oneFlats A,
      (Fin.snoc α a ∈ affineHyperplaneSet (inducedAdjointArr A k)) ↔
        (Fin.snoc α' a' ∈ affineHyperplaneSet (inducedAdjointArr A k)) := by
    have hside : ∀ {β : Fin d → F} {b : F},
        Fin.snoc β b ∈ arrStratum (inducedAdjointArr A) X → ∀ k,
          X.set ⊆ affineHyperplaneSet (inducedAdjointArr A k) ↔
            Fin.snoc β b ∈ affineHyperplaneSet (inducedAdjointArr A k) := fun hpb k ↦
      ⟨fun hsub ↦ hsub (mem_arrStratum_iff.mp hpb).1, fun hmem ↦ by
        by_contra hnot; exact (mem_arrStratum_iff.mp hpb).2 k hnot hmem⟩
    intro k; exact (hside hp k).symm.trans (hside hp' k)
  have hzero_iff : ∀ v : zeroFlats A,
      (∑ j : Fin d, v.1 j * α j = a) ↔ (∑ j : Fin d, v.1 j * α' j = a') := fun v ↦ by
    have h1 := hstratum_iff (Sum.inl v)
    rwa [inducedAdjointArr_inl,
      mem_affineHyperplaneSet_inducedAdjointZero (α := α) (a := a),
      mem_affineHyperplaneSet_inducedAdjointZero (α := α') (a := a')] at h1
  have hone_iff : ∀ L : oneFlats A,
      (∑ j : Fin d, oneFlatGen A L j * α j = 0) ↔ (∑ j : Fin d, oneFlatGen A L j * α' j = 0) :=
    fun L ↦ by
      have h1 := hstratum_iff (Sum.inr L)
      rwa [inducedAdjointArr_inr,
        mem_affineHyperplaneSet_inducedAdjointOne (α := α) (a := a),
        mem_affineHyperplaneSet_inducedAdjointOne (α := α') (a := a')] at h1
  have hker_le_iff : ∀ S₀ : Finset (Fin m),
      (⨅ j ∈ S₀, LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm α) ↔
        (⨅ j ∈ S₀, LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm α') := by
    have hdir : ∀ {β₁ β₂ : Fin d → F},
        (∀ L : oneFlats A, ∑ j, oneFlatGen A L j * β₁ j = 0 → ∑ j, oneFlatGen A L j * β₂ j = 0) →
        ∀ S₀ : Finset (Fin m),
          (⨅ j ∈ S₀, LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm β₁) →
          (⨅ j ∈ S₀, LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm β₂) := by
      intro β₁ β₂ hLimp S₀ hle; by_contra hnot
      obtain ⟨L, hLW, hL2⟩ := exists_oneFlat_not_le_ker hA hnot
      apply hL2; rw [LinearMap.mem_ker, dotForm_apply]
      have hcomm : ∀ β : Fin d → F,
          ∑ j, β j * oneFlatGen A L j = ∑ j, oneFlatGen A L j * β j := fun β ↦
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm β₂]; refine hLimp L ((hcomm β₁).symm.trans ?_)
      rw [← dotForm_apply]; exact LinearMap.mem_ker.mp (hle (hLW (oneFlatGen_mem A L)))
    intro S₀; exact ⟨hdir (fun L ↦ (hone_iff L).mp) S₀, hdir (fun L ↦ (hone_iff L).mpr) S₀⟩
  have h_coeff : ∀ S : Finset (Fin (m + 1)),
      (coeffMat (extendArr A α a) S).rank = (coeffMat (extendArr A α' a') S).rank := by
    intro S
    have hker_dim : ∀ β b, (coeffMat (extendArr A β b) S).rank +
        finrank F ↥(⨅ i ∈ S, LinearMap.ker (extendArr A β b i).1) = d := by
      intro β b
      have hrn := LinearMap.finrank_range_add_finrank_ker (coeffMat (extendArr A β b) S).mulVecLin
      rw [ker_coeffMat_eq] at hrn; simpa [Matrix.rank] using hrn
    suffices hfr : finrank F ↥(⨅ i ∈ S, LinearMap.ker (extendArr A α a i).1) =
        finrank F ↥(⨅ i ∈ S, LinearMap.ker (extendArr A α' a' i).1) by
      have h1 := hker_dim α a; have h2 := hker_dim α' a'; omega
    let S₀ : Finset (Fin m) := S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    by_cases hlast : Fin.last m ∈ S
    · have hsplit : ∀ β b, (⨅ i ∈ S, LinearMap.ker (extendArr A β b i).1) =
          (⨅ j ∈ S₀, LinearMap.ker (A j).1) ⊓ LinearMap.ker (dotForm β) := by
        intro β b; ext x; simp only [Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker, S₀,
          Finset.mem_preimage]
        refine ⟨fun h ↦ ⟨fun j hj ↦ by simpa using h j.castSucc hj,
          by simpa [hypPair_def] using h (Fin.last m) hlast⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
        refine Fin.lastCases (fun _ ↦ by simpa [hypPair_def] using h2)
          (fun j hj ↦ by simpa using h1 j hj) i hi
      rw [hsplit α a, hsplit α' a']
      set W := ⨅ j ∈ S₀, LinearMap.ker (A j).1
      by_cases hWα : W ≤ LinearMap.ker (dotForm α)
      · rw [inf_eq_left.mpr hWα, inf_eq_left.mpr ((hker_le_iff S₀).mp hWα)]
      · have hWα' : ¬ W ≤ LinearMap.ker (dotForm α') := fun h ↦ hWα ((hker_le_iff S₀).mpr h)
        have h1 := finrank_inf_ker_eq W hWα; have h2 := finrank_inf_ker_eq W hWα'; omega
    · have hsame : ∀ β b, (⨅ i ∈ S, LinearMap.ker (extendArr A β b i).1) =
          ⨅ j ∈ S₀, LinearMap.ker (A j).1 := by
        intro β b; ext x; simp only [Submodule.mem_iInf, LinearMap.mem_ker, S₀, Finset.mem_preimage]
        refine ⟨fun h j hj ↦ by simpa using h j.castSucc hj, fun h i hi ↦ ?_⟩
        refine Fin.lastCases (fun h' ↦ absurd h' hlast) (fun j hj ↦ by simpa using h j hj) i hi
      rw [hsame α a, hsame α' a']
  refine affineFlatOrderIsoOfRankEq (extendArr A α a) (extendArr A α' a') ?_ h_coeff ?_
  · intro i; refine Fin.lastCases ?_ ?_ i
    · rw [extendArr_last, extendArr_last, hypPair_def, hypPair_def, ne_eq, ne_eq,
        dotForm_eq_zero_iff, dotForm_eq_zero_iff]
      have hnz : ∀ {β₁ β₂ : Fin d → F},
          ((⨅ j ∈ (∅ : Finset (Fin m)), LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm β₁) ↔
            (⨅ j ∈ (∅ : Finset (Fin m)), LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm β₂)) →
          β₁ ≠ 0 → β₂ ≠ 0 := by
        intro β₁ β₂ hiff h1 h2
        have hle : (⨅ j ∈ (∅ : Finset (Fin m)), LinearMap.ker (A j).1) ≤
            LinearMap.ker (dotForm β₁) := hiff.mpr (by simp [h2])
        apply h1; ext k
        simpa [dotForm_apply, Pi.single_apply] using
          LinearMap.mem_ker.mp (hle (by simp : Pi.single k (1 : F) ∈ _))
      exact ⟨hnz (hker_le_iff ∅), hnz (hker_le_iff ∅).symm⟩
    · intro j; rw [extendArr_castSucc, extendArr_castSucc]
  · intro S
    have haug_bound : ∀ (B : Fin (m + 1) → ((Fin d → F) →ₗ[F] F) × F),
        (coeffMat B S).rank ≤ (augMat B S).rank ∧
          (augMat B S).rank ≤ (coeffMat B S).rank + 1 := by
      intro B
      have hcol : coeffMat B S = (augMat B S).submatrix id Fin.castSucc := by
        ext i j; simp [coeffMat_apply, augMat_apply]
      refine ⟨hcol ▸ Matrix.rank_submatrix_le _ _ _, ?_⟩
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (coeffMat B S).mulVecLin)
        (Submodule.span F ({fun i : S ↦ (B i.1).2} : Set (S → F)))
      have h1 : finrank F ↥(Submodule.span F ({fun i : S ↦ (B i.1).2} : Set (S → F))) ≤ 1 := by
        simpa using finrank_span_le_card ({fun i : S ↦ (B i.1).2} : Set (S → F))
      rw [Matrix.rank, Matrix.rank, range_augMat_eq]; omega
    have hne_iff : (⋂ i ∈ S, affineHyperplaneSet (extendArr A α a i)).Nonempty ↔
        (⋂ i ∈ S, affineHyperplaneSet (extendArr A α' a' i)).Nonempty := by
      let S₀ : Finset (Fin m) := S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      by_cases hlast : Fin.last m ∈ S
      · have hdecomp : ∀ β b, (⋂ i ∈ S, affineHyperplaneSet (extendArr A β b i)) =
            (⋂ j ∈ S₀, affineHyperplaneSet (A j)) ∩ affineHyperplaneSet (hypPair β b) := by
          intro β b; ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, S₀, Finset.mem_preimage]
          refine ⟨fun h ↦ ⟨fun j hj ↦ by simpa using h j.castSucc hj,
            by simpa using h (Fin.last m) hlast⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
          refine Fin.lastCases (fun _ ↦ by simpa using h2)
            (fun j hj ↦ by simpa using h1 j hj) i hi
        rw [hdecomp α a, hdecomp α' a']
        by_cases hne0 : (⋂ j ∈ S₀, affineHyperplaneSet (A j)).Nonempty
        · set Z := ⋂ j ∈ S₀, affineHyperplaneSet (A j)
          have hvsZ : vectorSpan F Z = ⨅ j ∈ S₀, LinearMap.ker (A j).1 :=
            vectorSpan_affineFlat_eq_iInf_ker hne0 rfl
          by_cases hWα : (⨅ j ∈ S₀, LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm α)
          · have hWα' := (hker_le_iff S₀).mp hWα
            obtain ⟨v₀, hv₀⟩ := exists_zeroFlat_mem_of_isEssentialArr hA hne0
            have hconst : ∀ β b, (⨅ j ∈ S₀, LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm β) →
                ((Z ∩ affineHyperplaneSet (hypPair β b)).Nonempty ↔
                  ∑ j : Fin d, v₀.1 j * β j = b) := by
              intro β b hle; refine ⟨fun ⟨x, hxZ, hxβ⟩ ↦ ?_, fun heq ↦ ⟨v₀.1, hv₀, ?_⟩⟩
              · have hd0 := LinearMap.mem_ker.mp (hle (hvsZ ▸ vsub_mem_vectorSpan F hxZ hv₀))
                rw [vsub_eq_sub, map_sub, sub_eq_zero, dotForm_apply, dotForm_apply] at hd0
                calc ∑ j, v₀.1 j * β j = ∑ j, β j * v₀.1 j :=
                      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
                  _ = ∑ j, β j * x j := hd0.symm
                  _ = b := mem_affineHyperplaneSet_hypPair.mp hxβ
              · rw [mem_affineHyperplaneSet_hypPair]
                exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans heq
            rw [hconst α a hWα, hconst α' a' hWα', hzero_iff v₀]
          · have hWα' : ¬ (⨅ j ∈ S₀, LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm α') :=
              fun h ↦ hWα ((hker_le_iff S₀).mpr h)
            have hhit : ∀ β b, ¬ (⨅ j ∈ S₀, LinearMap.ker (A j).1) ≤ LinearMap.ker (dotForm β) →
                (Z ∩ affineHyperplaneSet (hypPair β b)).Nonempty := by
              intro β b hnotβ
              obtain ⟨w, hwW, hwβ⟩ := IsConcreteLE.not_le_iff_exists.mp hnotβ
              obtain ⟨x₀, hx₀⟩ := hne0
              have hw_ne : ∑ j : Fin d, β j * w j ≠ 0 := by
                rw [← dotForm_apply]; exact fun h ↦ hwβ (LinearMap.mem_ker.mpr h)
              let c : F := (b - ∑ j : Fin d, β j * x₀ j) * (∑ j : Fin d, β j * w j)⁻¹
              refine ⟨x₀ + c • w, Set.mem_iInter₂.mpr fun j hj ↦ ?_,
                mem_affineHyperplaneSet_hypPair.mpr ?_⟩
              · rw [mem_affineHyperplaneSet_iff, map_add, map_smul, smul_eq_mul]
                have hw0 : (A j).1 w = 0 := LinearMap.mem_ker.mp
                  ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hwW j) hj)
                rw [hw0, mul_zero, add_zero]
                exact mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp hx₀ j hj)
              · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                  Finset.sum_add_distrib]
                have hsmul : ∑ j : Fin d, β j * (c * w j) = c * ∑ j : Fin d, β j * w j := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
                rw [hsmul]; dsimp only [c]; field_simp [hw_ne]; ring
            exact ⟨fun _ ↦ hhit α' a' hWα', fun _ ↦ hhit α a hWα⟩
        · exact ⟨fun ⟨x, hx, _⟩ ↦ (hne0 ⟨x, hx⟩).elim, fun ⟨x, hx, _⟩ ↦ (hne0 ⟨x, hx⟩).elim⟩
      · have hsame : ∀ β b, (⋂ i ∈ S, affineHyperplaneSet (extendArr A β b i)) =
            ⋂ j ∈ S₀, affineHyperplaneSet (A j) := by
          intro β b; ext x; simp only [Set.mem_iInter, S₀, Finset.mem_preimage]
          refine ⟨fun h j hj ↦ by simpa using h j.castSucc hj, fun h i hi ↦ ?_⟩
          refine Fin.lastCases (fun h' ↦ absurd h' hlast) (fun j hj ↦ by simpa using h j hj) i hi
        rw [hsame α a, hsame α' a']
    have h1 := haug_bound (extendArr A α a)
    have h2 := haug_bound (extendArr A α' a')
    have hc := h_coeff S
    by_cases hne : (⋂ i ∈ S, affineHyperplaneSet (extendArr A α a i)).Nonempty
    · have hne' := hne_iff.mp hne; rw [nonempty_iInter_iff_rank_eq] at hne hne'; omega
    · have hne' : ¬ (⋂ i ∈ S, affineHyperplaneSet (extendArr A α' a' i)).Nonempty :=
        fun h ↦ hne (hne_iff.mpr h)
      rw [nonempty_iInter_iff_rank_eq] at hne hne'; omega

private lemma charPolyExt_extendArr_eq_of_mem_arrStratum_aux {F : Type*} [Field F] {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    (hA_amb : ¬ hasAmbientHyperplane A)
    {X : AffineFlat (inducedAdjointArr A)} {α α' : Fin d → F} {a a' : F}
    (hp : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X)
    (hp' : Fin.snoc α' a' ∈ arrStratum (inducedAdjointArr A) X) :
    charPolyExt (extendArr A α a) = charPolyExt (extendArr A α' a') := by
  have hside : ∀ {β : Fin d → F} {b : F}, Fin.snoc β b ∈ arrStratum (inducedAdjointArr A) X → ∀ k,
      X.set ⊆ affineHyperplaneSet (inducedAdjointArr A k) ↔
        Fin.snoc β b ∈ affineHyperplaneSet (inducedAdjointArr A k) := fun hpb k ↦
    ⟨fun hsub ↦ hsub (mem_arrStratum_iff.mp hpb).1, fun hmem ↦ by
      by_contra hnot; exact (mem_arrStratum_iff.mp hpb).2 k hnot hmem⟩
  obtain ⟨v₀, _⟩ := exists_zeroFlat_mem_of_isEssentialArr hA
    (by simp : (⋂ j ∈ (∅ : Finset (Fin m)), affineHyperplaneSet (A j)).Nonempty)
  have hv₀_iff : (∑ j : Fin d, v₀.1 j * α j = a) ↔ (∑ j : Fin d, v₀.1 j * α' j = a') := by
    have h1 := (hside hp (Sum.inl v₀)).symm.trans (hside hp' (Sum.inl v₀))
    rw [inducedAdjointArr_inl,
      mem_affineHyperplaneSet_inducedAdjointZero (α := α) (a := a),
      mem_affineHyperplaneSet_inducedAdjointZero (α := α') (a := a')] at h1
    exact h1
  have hone_iff : ∀ L : oneFlats A,
      (∑ j : Fin d, oneFlatGen A L j * α j = 0) ↔ (∑ j : Fin d, oneFlatGen A L j * α' j = 0) :=
    fun L ↦ by
      have h1 := (hside hp (Sum.inr L)).symm.trans (hside hp' (Sum.inr L))
      rw [inducedAdjointArr_inr,
        mem_affineHyperplaneSet_inducedAdjointOne (α := α) (a := a),
        mem_affineHyperplaneSet_inducedAdjointOne (α := α') (a := a')] at h1
      exact h1
  have hα_zero : ∀ {β₁ β₂ : Fin d → F},
      (∀ L : oneFlats A, ∑ j, oneFlatGen A L j * β₁ j = 0 → ∑ j, oneFlatGen A L j * β₂ j = 0) →
      β₁ = 0 → β₂ = 0 := by
    intro β₁ β₂ hLimp h1; by_contra hne
    obtain ⟨L, _, hL2⟩ := exists_oneFlat_not_le_ker hA (S := ∅) (φ := dotForm β₂)
      (by simp [dotForm_eq_zero_iff, hne])
    apply hL2; rw [LinearMap.mem_ker, dotForm_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans (hLimp L ?_)
    simp [h1]
  have h0_iff : hypPair α a = 0 ↔ hypPair α' a' = 0 := by
    have hhyp0 : ∀ (β : Fin d → F) (b : F), hypPair β b = 0 ↔ β = 0 ∧ b = 0 := by
      intro β b; rw [hypPair_def, Prod.mk_eq_zero, dotForm_eq_zero_iff]
    rw [hhyp0, hhyp0]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have h1' := hα_zero (fun L ↦ (hone_iff L).mp) h1
      refine ⟨h1', ?_⟩; have hv := hv₀_iff.mp (by simp [h1, h2]); simpa [h1'] using hv.symm
    · have h1' := hα_zero (fun L ↦ (hone_iff L).mpr) h1
      refine ⟨h1', ?_⟩; have hv := hv₀_iff.mpr (by simp [h1, h2]); simpa [h1'] using hv.symm
  have hamb : ∀ (β : Fin d → F) (b : F),
      hasAmbientHyperplane (extendArr A β b) ↔ hypPair β b = 0 := by
    intro β b; rw [hasAmbientHyperplane_def]
    refine ⟨?_, fun h ↦ ⟨Fin.last m, by simpa using h⟩⟩
    rintro ⟨i, hi⟩; refine Fin.lastCases (fun h ↦ by simpa using h) (fun j h ↦ ?_) i hi
    exfalso; exact hA_amb ((hasAmbientHyperplane_def A).mpr ⟨j, by simpa using h⟩)
  by_cases h1 : hypPair α a = 0
  · rw [charPolyExt_of_hasAmbientHyperplane ((hamb α a).mpr h1),
      charPolyExt_of_hasAmbientHyperplane ((hamb α' a').mpr (h0_iff.mp h1))]
  · rw [charPolyExt_of_not_hasAmbientHyperplane (fun h ↦ h1 ((hamb α a).mp h)),
      charPolyExt_of_not_hasAmbientHyperplane (fun h ↦ h1 (h0_iff.mpr ((hamb α' a').mp h)))]
    exact charPolyAffine_eq_of_orderIso (affineFlatOrderIso_extendArr_of_mem_arrStratum hA hp hp')

private lemma charPolyExt_extendArr_eq_of_mem_arrStratum {F : Type*} [Field F] {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {X : AffineFlat (inducedAdjointArr A)} {α α' : Fin d → F} {a a' : F}
    (hp : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X)
    (hp' : Fin.snoc α' a' ∈ arrStratum (inducedAdjointArr A) X) :
    charPolyExt (extendArr A α a) = charPolyExt (extendArr A α' a') := by
  by_cases hA_amb : hasAmbientHyperplane A
  · rw [charPolyExt_of_hasAmbientHyperplane (hasAmbientHyperplane_extendArr_of_left hA_amb α a),
      charPolyExt_of_hasAmbientHyperplane (hasAmbientHyperplane_extendArr_of_left hA_amb α' a')]
  · exact charPolyExt_extendArr_eq_of_mem_arrStratum_aux hA hA_amb hp hp'

/-- Over a finite field `E` with `Fintype.card ι < Fintype.card E`, every stratum `arrStratum B X`
is nonempty. -/
lemma nonempty_arrStratum_of_card_lt {E V ι : Type*} [Field E] [Fintype E]
    [AddCommGroup V] [Module E V] [Module.Finite E V] [Fintype ι]
    (B : ι → (V →ₗ[E] E) × E) (X : AffineFlat B) (hcard : Fintype.card ι < Fintype.card E) :
    (arrStratum B X).Nonempty := by
  classical
  have : Finite V := Module.finite_of_finite E
  have : Fintype ↥(dirSubspace X) := Fintype.ofFinite _
  let x₀ := basePoint X
  let J : Finset ι := Finset.univ.filter fun i ↦ ¬ X.set ⊆ affineHyperplaneSet (B i)
  let S : ι → Finset ↥(dirSubspace X) := fun i ↦
    Finset.univ.filter fun v ↦ x₀ + v.1 ∈ affineHyperplaneSet (B i)
  have hbound : ∀ i ∈ J, Fintype.card E * (S i).card ≤ Fintype.card ↥(dirSubspace X) := by
    intro i hi
    let φ : ↥(dirSubspace X) →ₗ[E] E := (B i).1.comp (dirSubspace X).subtype
    by_cases hφ : φ = 0
    · have hnot : ¬ X.set ⊆ affineHyperplaneSet (B i) := (Finset.mem_filter.mp hi).2
      have hS0 : S i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv; apply hnot; intro y hy
        obtain ⟨w, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace X).mp hy
        have hv1 := mem_affineHyperplaneSet_iff.mp (Finset.mem_filter.mp hv).2
        have hφv : φ v = 0 := by simp [hφ]
        have hφw : φ w = 0 := by simp [hφ]
        rw [mem_affineHyperplaneSet_iff, map_add]; rw [map_add] at hv1
        change (B i).1 x₀ + φ w = (B i).2; rw [hφw]
        change (B i).1 x₀ + φ v = (B i).2 at hv1; rw [hφv] at hv1
        exact hv1
      simp [hS0]
    · obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hφ
      have hr1 : finrank E ↥(LinearMap.range φ) = 1 :=
        Nat.le_antisymm (by simpa using Submodule.finrank_le (LinearMap.range φ))
          (finrank_pos_iff.mpr (nontrivial_iff.mpr ⟨⟨φ w, w, rfl⟩, 0,
            fun h ↦ hw (congrArg Subtype.val h)⟩))
      have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hr1] at hrn
      have hcardW : Fintype.card ↥(dirSubspace X) =
          Fintype.card E * Fintype.card ↥(LinearMap.ker φ) := by
        rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
          Module.natCard_eq_pow_finrank (K := E) (V := ↥(dirSubspace X)),
          Module.natCard_eq_pow_finrank (K := E) (V := ↥(LinearMap.ker φ)),
          ← hrn, pow_add, pow_one]
      by_cases hSne : (S i).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hSne
        have hsub : S i ⊆ Finset.univ.image (fun u : ↥(LinearMap.ker φ) ↦ v₀ + u.1) := by
          intro v hv
          have h1 := mem_affineHyperplaneSet_iff.mp (Finset.mem_filter.mp hv).2
          have h0 := mem_affineHyperplaneSet_iff.mp (Finset.mem_filter.mp hv₀).2
          rw [map_add] at h1 h0
          have hker : v - v₀ ∈ LinearMap.ker φ := by
            rw [LinearMap.mem_ker]; change (B i).1 (v.1 - v₀.1) = 0
            rw [map_sub]; linear_combination h1 - h0
          exact Finset.mem_image.mpr ⟨⟨v - v₀, hker⟩, Finset.mem_univ _, add_sub_cancel v₀ v⟩
        rw [hcardW]
        exact Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_image_le)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  have hbi : Fintype.card E * (J.biUnion S).card <
      Fintype.card E * Fintype.card ↥(dirSubspace X) := by
    calc Fintype.card E * (J.biUnion S).card
        ≤ Fintype.card E * ∑ i ∈ J, (S i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i ∈ J, Fintype.card E * (S i).card := Finset.mul_sum ..
      _ ≤ ∑ _i ∈ J, Fintype.card ↥(dirSubspace X) := Finset.sum_le_sum hbound
      _ = J.card * Fintype.card ↥(dirSubspace X) := by simp
      _ < Fintype.card E * Fintype.card ↥(dirSubspace X) :=
          Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Finset.card_filter_le _ _) hcard)
            Fintype.card_pos
  obtain ⟨v, _, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left hbi)
  refine ⟨x₀ + v.1, mem_arrStratum_iff.mpr
    ⟨(mem_affineFlat_set_iff_add_dirSubspace X).mpr ⟨v, rfl⟩, fun i hi hmem ↦ ?_⟩⟩
  exact hvnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmem⟩⟩)

/-- Base-changing an essential arrangement along a field homomorphism preserves essentiality. -/
lemma isEssentialArr_mapRingHomArr {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {d m : ℕ} {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A) :
    IsEssentialArr (mapRingHomArr φ A) := by
  rw [isEssentialArr_def, Submodule.eq_top_iff']; intro x
  have hmap : ∀ v ∈ Submodule.span F (Set.range (normalVec A)),
      (fun j ↦ φ (v j)) ∈ Submodule.span E (Set.range (normalVec (mapRingHomArr φ A))) := by
    intro v hv; induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h
                 exact Submodule.subset_span ⟨i, funext fun j ↦ normalVec_mapRingHomArr φ A i j⟩
    | zero =>
      convert Submodule.zero_mem (Submodule.span E (Set.range (normalVec (mapRingHomArr φ A))))
        using 1
      ext j; simp
    | add u w _ _ hu hw =>
      have : (fun j ↦ φ ((u + w) j)) = (fun j ↦ φ (u j)) + (fun j ↦ φ (w j)) := by ext j; simp
      rw [this]; exact Submodule.add_mem _ hu hw
    | smul c u _ hu =>
      have : (fun j ↦ φ ((c • u) j)) = φ c • (fun j ↦ φ (u j)) := by ext j; simp
      rw [this]; exact Submodule.smul_mem _ _ hu
  have hx_decomp : x = ∑ k : Fin d, x k • (Pi.single k (1 : E) : Fin d → E) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx_decomp]; refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  have hkF : (Pi.single k (1 : F) : Fin d → F) ∈ Submodule.span F (Set.range (normalVec A)) := by
    rw [(isEssentialArr_def A).mp hA]; trivial
  have hsingle : (fun j : Fin d ↦ φ ((Pi.single k (1 : F) : Fin d → F) j)) = Pi.single k 1 := by
    ext j; by_cases hjk : j = k <;> simp [hjk]
  rw [← hsingle]; exact hmap _ hkF

/-- A `0`-dimensional affine flat containing `p` is the singleton `{p}`. -/
lemma singleton_of_affineFlatDim_eq_zero {K : Type*} [Field K] {d m : ℕ}
    {B : Fin m → ((Fin d → K) →ₗ[K] K) × K} (Y : AffineFlat B) (hd0 : affineFlatDim Y = 0)
    {p : Fin d → K} (hp : p ∈ Y.set) : Y.set = {p} := by
  have hdim0 : finrank K (vectorSpan K Y.set) = 0 := by rw [← affineFlatDim_def]; exact hd0
  have hvs0 : vectorSpan K Y.set = ⊥ := Submodule.finrank_eq_zero.mp hdim0
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hp⟩
  have hmem := vsub_mem_vectorSpan K hy hp
  rw [hvs0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
  exact Set.mem_singleton_iff.mpr hmem

/-- Every flat of the linearized arrangement `linearizeArr B` coincides with its direction
subspace. -/
lemma linearizeFlat_set_eq_vectorSpan {K : Type*} [Field K] {d m : ℕ}
    {B : Fin m → ((Fin d → K) →ₗ[K] K) × K} (Y : AffineFlat (linearizeArr B)) :
    Y.set = (vectorSpan K Y.set : Set (Fin d → K)) := by
  obtain ⟨_, S, _, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
  have h0 : (0 : Fin d → K) ∈ Y.set := by
    rw [AffineFlat.set_def, ← hSY]; refine Set.mem_iInter₂.mpr fun i _ ↦ ?_
    rw [mem_affineHyperplaneSet_iff, linearizeArr_apply]; simp
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa [vsub_eq_sub] using vsub_mem_vectorSpan K hx h0
  · obtain ⟨u, hu⟩ := (mem_affineFlat_set_iff_add_dirSubspace Y).mp h0
    have hdir : dirSubspace Y = vectorSpan K Y.set := dirSubspace_def Y
    have hsum_mem : x + u.1 ∈ vectorSpan K Y.set := Submodule.add_mem _ hx (hdir ▸ u.2)
    have hsum : x + u.1 ∈ dirSubspace Y := by
      change x + u.1 ∈ (dirSubspace Y : Set (Fin d → K))
      exact (congrArg (fun S : Set (Fin d → K) ↦ x + u.1 ∈ S)
        (congrArg SetLike.coe (dirSubspace_def Y))).mpr hsum_mem
    rw [mem_affineFlat_set_iff_add_dirSubspace]
    refine ⟨⟨x + u.1, hsum⟩, ?_⟩
    change basePoint Y + (x + u.1) = x
    calc basePoint Y + (x + u.1) = (basePoint Y + u.1) + x := by abel_nf
      _ = 0 + x := by rw [hu]
      _ = x := zero_add x

/-- Base change of an arrangement commutes with forming the induced adjoint arrangement up to
canonical order isomorphism of affine flats. -/
noncomputable def adjBaseChangeOrderIso {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {d m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    AffineFlat (mapRingHomArr φ (inducedAdjointArr A)) ≃o
      AffineFlat (inducedAdjointArr (mapRingHomArr φ A)) := by
  classical
  let A' := mapRingHomArr φ A
  let eA := affineFlatOrderIso_mapRingHomArr φ A
  let eL := affineFlatOrderIso_mapRingHomArr φ (linearizeArr A)
  have hlin_eq : linearizeArr A' = mapRingHomArr φ (linearizeArr A) := by
    ext i : 1; conv_lhs => rw [linearizeArr_apply]
    dsimp only [A']; rw [mapRingHomArr_apply, mapRingHomArr_apply, hypPair_def, hypPair_def]
    refine Prod.ext (congrArg dotForm (funext fun j ↦ congrArg φ ?_))
      (by rw [linearizeArr_apply]; simp)
    rw [normalVec_apply_eq, normalVec_apply_eq, linearizeArr_apply]
  have hzero_img : ∀ v : zeroFlats A,
      (eA ⟨OrderDual.toDual ({v.1} : Set (Fin d → F)), mem_zeroFlats_iff.mp v.2⟩).set =
        {fun j ↦ φ (v.1 j)} := by
    intro v
    let Xv : AffineFlat A := ⟨OrderDual.toDual ({v.1} : Set (Fin d → F)), mem_zeroFlats_iff.mp v.2⟩
    have hd0 : affineFlatDim (eA Xv) = 0 := by
      have hXv_set : Xv.set = {v.1} := rfl
      rw [affineFlatDim_orderIso_eq (by simp) eA Xv, affineFlatDim_def, hXv_set]; simp
    let S := (mem_affineFlatFinset_iff.mp Xv.2).2.choose
    have hS_eq : (⋂ i ∈ S, affineHyperplaneSet (A i)) = {v.1} :=
      (mem_affineFlatFinset_iff.mp Xv.2).2.choose_spec.2
    have hφv : (fun j ↦ φ (v.1 j)) ∈ (eA Xv).set := by
      rw [set_affineFlatOrderIso_mapRingHomArr]
      refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have hvi := mem_affineHyperplaneSet_iff.mp
        (Set.mem_iInter₂.mp (hS_eq.symm ▸ Set.mem_singleton v.1) i hi)
      rw [mem_affineHyperplaneSet_iff, mapRingHomArr_apply, hypPair_def]
      simp only [dotForm_apply, ← map_mul, ← map_sum]
      have hsum : ∑ j : Fin d, normalVec A i j * v.1 j = (A i).2 := by
        have h1 := LinearMap.congr_fun (dotForm_normalVec A i) v.1
        rw [dotForm_apply] at h1; exact h1.trans hvi
      rw [hsum]
    exact singleton_of_affineFlatDim_eq_zero (eA Xv) hd0 hφv
  have hone_fwd : ∀ L : oneFlats A, ∃ L' : oneFlats A',
      (inducedAdjointArr A' (Sum.inr L')).1 ≠ 0 ∧
      affineHyperplaneSet (inducedAdjointArr A' (Sum.inr L')) =
        affineHyperplaneSet (mapRingHomArr φ (inducedAdjointArr A) (Sum.inr L)) ∧
      (L'.1 : Set (Fin d → E)) =
        (eL ⟨OrderDual.toDual (L.1 : Set (Fin d → F)), (mem_oneFlats_iff.mp L.2).2.choose_spec ▸
          (linearizeFlat_set_eq_vectorSpan (mem_oneFlats_iff.mp L.2).2.choose ▸
            (mem_oneFlats_iff.mp L.2).2.choose.2)⟩).set := by
    intro L
    obtain ⟨hL1, XL, hXL⟩ := mem_oneFlats_iff.mp L.2
    have hXL_eq : XL = ⟨OrderDual.toDual (L.1 : Set (Fin d → F)),
        by rw [← hXL, ← linearizeFlat_set_eq_vectorSpan XL]; exact XL.2⟩ :=
      AffineFlat.ext (by
        change XL.set = (L.1 : Set _); rw [← hXL]; exact linearizeFlat_set_eq_vectorSpan XL)
    let YL : AffineFlat (linearizeArr A') := ⟨(eL XL).1, by rw [hlin_eq]; exact (eL XL).2⟩
    have hd1 : finrank E (vectorSpan E YL.set) = 1 := by
      have := affineFlatDim_orderIso_eq (by simp) eL XL
      rw [affineFlatDim_def, affineFlatDim_def, hXL, hL1] at this; exact this
    let L' : oneFlats A' := ⟨vectorSpan E YL.set, mem_oneFlats_iff.mpr ⟨hd1, YL, rfl⟩⟩
    let S := (mem_affineFlatFinset_iff.mp XL.2).2.choose
    have hS_eq : (⋂ i ∈ S, affineHyperplaneSet (linearizeArr A i)) = XL.set :=
      (mem_affineFlatFinset_iff.mp XL.2).2.choose_spec.2
    have hgen_mem : (fun j ↦ φ (oneFlatGen A L j)) ∈ YL.set := by
      have hYL_set : YL.set = (eL XL).set := rfl
      rw [hYL_set, set_affineFlatOrderIso_mapRingHomArr]
      refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have hg_in : oneFlatGen A L ∈ XL.set := by
        rw [linearizeFlat_set_eq_vectorSpan XL, SetLike.mem_coe, hXL]; exact oneFlatGen_mem A L
      have hgi := mem_affineHyperplaneSet_iff.mp (Set.mem_iInter₂.mp (hS_eq ▸ hg_in) i hi)
      rw [mem_affineHyperplaneSet_iff, mapRingHomArr_apply, hypPair_def]
      simp only [dotForm_apply, ← map_mul, ← map_sum]
      have hsum : ∑ j : Fin d, normalVec (linearizeArr A) i j * oneFlatGen A L j = 0 := by
        have h1 := LinearMap.congr_fun (dotForm_normalVec (linearizeArr A) i) (oneFlatGen A L)
        rw [dotForm_apply] at h1; rw [h1, hgi, linearizeArr_apply]
      rw [hsum, linearizeArr_apply, map_zero]
    have hgen_span : (fun j ↦ φ (oneFlatGen A L j)) ∈ L'.1 := by
      rw [← SetLike.mem_coe, ← linearizeFlat_set_eq_vectorSpan YL]; exact hgen_mem
    rw [← span_oneFlatGen_eq A' L', Submodule.mem_span_singleton] at hgen_span
    obtain ⟨c, hceq⟩ := hgen_span
    have hc : c ≠ 0 := fun hc0 ↦ oneFlatGen_ne_zero A L (funext fun j ↦ φ.injective (by
      have hj := congrFun hceq j; simp [hc0] at hj; exact hj.symm.trans (map_zero φ).symm))
    refine ⟨L', ?_, ?_, ?_⟩
    · rw [inducedAdjointArr_inr, inducedAdjointOne_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
      intro h0; apply oneFlatGen_ne_zero A' L'; ext j; simpa using congrFun h0 (Fin.castSucc j)
    · have hmap_eq : mapRingHomArr φ (inducedAdjointArr A) (Sum.inr L) =
          hypPair (c • Fin.snoc (oneFlatGen A' L') 0) 0 := by
        rw [mapRingHomArr_apply, normalVec_inducedAdjointArr_inr, inducedAdjointArr_inr,
          inducedAdjointOne_apply, hypPair_def]
        let s : Fin (d + 1) → F := Fin.snoc (oneFlatGen A L) 0
        have hsnoc : (fun k : Fin (d + 1) ↦ φ (s k)) = c • Fin.snoc (oneFlatGen A' L') 0 := by
          ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp [s]
          · simp only [s, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
            exact (congrFun hceq j).symm
        rw [hsnoc, hypPair_def]; simp [hypPair_def]
      rw [inducedAdjointArr_inr, inducedAdjointOne_apply, hmap_eq]
      exact (scale_hypPair_zero_eq _ hc).symm
    · have hset : (L'.1 : Set (Fin d → E)) = YL.set := (linearizeFlat_set_eq_vectorSpan YL).symm
      rw [hset]; exact congrArg AffineFlat.set (congrArg eL hXL_eq)
  have hzero_pair : ∀ (v : zeroFlats A) (w : zeroFlats A'), w.1 = (fun j ↦ φ (v.1 j)) →
      (mapRingHomArr φ (inducedAdjointArr A) (Sum.inl v)).1 ≠ 0 ∧
      (inducedAdjointArr A' (Sum.inl w)).1 ≠ 0 ∧
      affineHyperplaneSet (inducedAdjointArr A' (Sum.inl w)) =
        affineHyperplaneSet (mapRingHomArr φ (inducedAdjointArr A) (Sum.inl v)) := by
    intro v w hw
    refine ⟨?_, ?_, ?_⟩
    · rw [mapRingHomArr_apply, normalVec_inducedAdjointArr_inl, hypPair_def, ne_eq,
        dotForm_eq_zero_iff]
      intro h0; simpa using congrFun h0 (Fin.last d)
    · rw [inducedAdjointArr_inl, inducedAdjointZero_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
      intro h0; simpa using congrFun h0 (Fin.last d)
    · rw [inducedAdjointArr_inl, inducedAdjointZero_apply, mapRingHomArr_apply,
        normalVec_inducedAdjointArr_inl, inducedAdjointArr_inl, inducedAdjointZero_apply,
        hypPair_def]
      let sv : Fin (d + 1) → F := Fin.snoc v.1 (-1 : F)
      have hvec : Fin.snoc w.1 (-1 : E) = fun j ↦ φ (sv j) := by
        ext k; refine Fin.lastCases ?_ ?_ k
        · simp [sv]
        · intro j; simp [sv, hw]
      rw [hvec, hypPair_def, hypPair_def, map_zero]
  refine affineFlatOrderIsoOfSameHyperplanes _ _ ?_ ?_
  · rintro (v | L) _
    · let Xv : AffineFlat A :=
        ⟨OrderDual.toDual ({v.1} : Set (Fin d → F)), mem_zeroFlats_iff.mp v.2⟩
      have hw_mem : (fun j ↦ φ (v.1 j)) ∈ zeroFlats A' := mem_zeroFlats_iff.mpr (by
        have himg := hzero_img v
        change (eA Xv).set = {fun j ↦ φ (v.1 j)} at himg
        exact himg ▸ (eA Xv).2)
      exact ⟨Sum.inl ⟨_, hw_mem⟩, (hzero_pair v ⟨_, hw_mem⟩ rfl).2.1,
        (hzero_pair v ⟨_, hw_mem⟩ rfl).2.2⟩
    · obtain ⟨L', hne, heq, _⟩ := hone_fwd L; exact ⟨Sum.inr L', hne, heq⟩
  · rintro (w | L') _
    · let Xw : AffineFlat A' :=
        ⟨OrderDual.toDual ({w.1} : Set (Fin d → E)), mem_zeroFlats_iff.mp w.2⟩
      have hd0 : affineFlatDim (eA.symm Xw) = 0 := by
        have hXw_set : Xw.set = {w.1} := rfl
        have := affineFlatDim_orderIso_eq (by simp) eA (eA.symm Xw)
        rw [eA.apply_symm_apply] at this; rw [← this, affineFlatDim_def, hXw_set]; simp
      obtain ⟨v₀, hv₀⟩ := (eA.symm Xw).set_nonempty
      have hset : (eA.symm Xw).set = {v₀} := singleton_of_affineFlatDim_eq_zero _ hd0 hv₀
      have hv_mem : v₀ ∈ zeroFlats A := mem_zeroFlats_iff.mpr (by
        have h2 := (eA.symm Xw).2; rw [AffineFlat.set_def] at hset; rwa [← hset])
      let v : zeroFlats A := ⟨v₀, hv_mem⟩
      have hXv : (⟨OrderDual.toDual ({v.1} : Set (Fin d → F)), mem_zeroFlats_iff.mp v.2⟩ :
          AffineFlat A) = eA.symm Xw :=
        AffineFlat.ext (by change ({v₀} : Set _) = _; exact hset.symm)
      have hw_eq : w.1 = fun j ↦ φ (v.1 j) := by
        have h1 := hzero_img v; rw [hXv, eA.apply_symm_apply] at h1
        exact Set.singleton_eq_singleton_iff.mp h1
      exact ⟨Sum.inl v, (hzero_pair v w hw_eq).1, (hzero_pair v w hw_eq).2.2.symm⟩
    · obtain ⟨hL'1, YL', hYL'⟩ := mem_oneFlats_iff.mp L'.2
      let Y0 : AffineFlat (mapRingHomArr φ (linearizeArr A)) :=
        ⟨YL'.1, by rw [← hlin_eq]; exact YL'.2⟩
      let X0 : AffineFlat (linearizeArr A) := eL.symm Y0
      have hd1 : finrank F (vectorSpan F X0.set) = 1 := by
        have := affineFlatDim_orderIso_eq (by simp) eL X0
        rw [eL.apply_symm_apply, affineFlatDim_def, affineFlatDim_def,
          show Y0.set = YL'.set from rfl, hYL', hL'1] at this; exact this.symm
      let L : oneFlats A := ⟨vectorSpan F X0.set, mem_oneFlats_iff.mpr ⟨hd1, X0, rfl⟩⟩
      obtain ⟨L'', _, heq'', hL''set⟩ := hone_fwd L
      have hLL'' : L' = L'' := Subtype.ext (SetLike.ext' (by
        rw [hL''set]
        have hX_eq : (⟨OrderDual.toDual (L.1 : Set (Fin d → F)),
            (mem_oneFlats_iff.mp L.2).2.choose_spec ▸
              (linearizeFlat_set_eq_vectorSpan (mem_oneFlats_iff.mp L.2).2.choose ▸
                (mem_oneFlats_iff.mp L.2).2.choose.2)⟩ :
            AffineFlat (linearizeArr A)) = X0 :=
          AffineFlat.ext (by
            change (L.1 : Set _) = X0.set; exact (linearizeFlat_set_eq_vectorSpan X0).symm)
        rw [hX_eq, eL.apply_symm_apply]
        change (L'.1 : Set (Fin d → E)) = Y0.set
        rw [← hYL']
        exact (linearizeFlat_set_eq_vectorSpan YL').symm))
      subst hLL''; exact ⟨Sum.inr L, by
        rw [mapRingHomArr_apply, normalVec_inducedAdjointArr_inr, hypPair_def, ne_eq,
          dotForm_eq_zero_iff]
        intro h0; apply oneFlatGen_ne_zero A L; ext j; apply φ.injective
        simpa using congrFun h0 (Fin.castSucc j),
        heq''.symm⟩

/-- Pushing a stratum point forward along a field homomorphism `φ : F →+* E` lands in the
corresponding stratum of `mapRingHomArr φ (inducedAdjointArr A)`. -/
lemma mem_arrStratum_mapRingHomArr {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {d m : ℕ} {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    {X : AffineFlat (inducedAdjointArr A)} {α : Fin d → F} {a : F}
    (hp : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X) :
    Fin.snoc (fun j ↦ φ (α j)) (φ a) ∈
      arrStratum (mapRingHomArr φ (inducedAdjointArr A))
        (affineFlatOrderIso_mapRingHomArr φ (inducedAdjointArr A) X) := by
  classical
  let Aadj := inducedAdjointArr A
  let e := affineFlatOrderIso_mapRingHomArr φ Aadj
  let sa : Fin (d + 1) → F := Fin.snoc α a
  have hp' : sa ∈ arrStratum Aadj X := hp
  have hsnoc : (fun k : Fin (d + 1) ↦ φ (sa k)) = Fin.snoc (fun j ↦ φ (α j)) (φ a) := by
    ext k; refine Fin.lastCases ?_ ?_ k
    · simp [sa]
    · intro j; simp [sa]
  rw [← hsnoc]
  let S₁ := (mem_affineFlatFinset_iff.mp X.2).2.choose
  have hS₁ : (⋂ k ∈ S₁, affineHyperplaneSet (Aadj k)) = X.set :=
    (mem_affineFlatFinset_iff.mp X.2).2.choose_spec.2
  have hmem_eX : (fun k : Fin (d + 1) ↦ φ (sa k)) ∈ (e X).set := by
    dsimp only [e]; rw [set_affineFlatOrderIso_mapRingHomArr]
    refine Set.mem_iInter₂.mpr fun k hk ↦ ?_
    have hk_mem := mem_affineHyperplaneSet_iff.mp
      (Set.mem_iInter₂.mp (hS₁.symm ▸ (mem_arrStratum_iff.mp hp').1) k hk)
    rw [mem_affineHyperplaneSet_iff, mapRingHomArr_apply, hypPair_def]
    simp only [dotForm_apply, ← map_mul, ← map_sum]
    have hsum : ∑ j : Fin (d + 1), normalVec Aadj k j * sa j = (Aadj k).2 := by
      have hdot := (LinearMap.congr_fun (dotForm_normalVec Aadj k) sa).trans hk_mem
      rw [dotForm_apply] at hdot; exact hdot
    rw [hsum]
  have hmem_eX_iInter : (fun k : Fin (d + 1) ↦ φ (sa k)) ∈
      ⋂ k ∈ S₁, affineHyperplaneSet (mapRingHomArr φ Aadj k) := by
    have h1 := hmem_eX; dsimp only [e] at h1; rwa [set_affineFlatOrderIso_mapRingHomArr] at h1
  refine mem_arrStratum_iff.mpr ⟨hmem_eX, fun k hnot hmem ↦ ?_⟩
  have hnotF : ¬ X.set ⊆ affineHyperplaneSet (Aadj k) := by
    intro hsub; apply hnot
    have hrk := ((subset_hyperplane_iff_rank_eq Aadj (hS₁.symm ▸ X.set_nonempty) k).mp
      (hS₁.symm ▸ hsub)).2
    have hm1 : coeffMat (mapRingHomArr φ Aadj) (insert k S₁) =
        (coeffMat Aadj (insert k S₁)).map φ := by
      ext i j; simp [coeffMat_apply, normalVec_mapRingHomArr]
    have hm2 : coeffMat (mapRingHomArr φ Aadj) S₁ = (coeffMat Aadj S₁).map φ := by
      ext i j; simp [coeffMat_apply, normalVec_mapRingHomArr]
    have hsubE := ((subset_hyperplane_iff_rank_eq (mapRingHomArr φ Aadj)
      ⟨_, hmem_eX_iInter⟩ k).mpr
      ⟨⟨_, Set.mem_iInter₂.mpr fun j hj ↦ (Finset.mem_insert.mp hj).elim (· ▸ hmem)
        (fun hj₁ ↦ Set.mem_iInter₂.mp hmem_eX_iInter j hj₁)⟩,
       by rw [hm1, hm2, matrix_rank_map_ringHom, matrix_rank_map_ringHom, hrk]⟩)
    rwa [set_affineFlatOrderIso_mapRingHomArr]
  have hnot_in := (mem_arrStratum_iff.mp hp').2 k hnotF
  apply hnot_in; rw [mem_affineHyperplaneSet_iff] at hmem ⊢
  rw [mapRingHomArr_apply, hypPair_def] at hmem
  simp only [dotForm_apply, ← map_mul, ← map_sum] at hmem
  have hsum : ∑ j : Fin (d + 1), normalVec Aadj k j * sa j = (Aadj k).2 := φ.injective hmem
  have hdot := LinearMap.congr_fun (dotForm_normalVec Aadj k) sa
  rw [dotForm_apply] at hdot; exact hdot.symm.trans hsum

/-- Existence of a finite Galois extension `GaloisField (ringChar F) k` of `F` with cardinality
strictly greater than `n`. -/
lemma exists_galoisField_ringHom_card_gt (F : Type*) [Field F] [Finite F]
    [Fact (Nat.Prime (ringChar F))] (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (F →+* GaloisField (ringChar F) k) ∧
      n < Nat.card (GaloisField (ringChar F) k) := by
  classical
  let p := ringChar F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Fintype F := Fintype.ofFinite F
  let r := finrank (ZMod p) F
  let k := max n 1
  have hr : 0 < r := finrank_pos
  have hkr : k * r ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hfrE : finrank (ZMod p) (GaloisField p (k * r)) = k * r := GaloisField.finrank p hkr
  have hdvd : finrank (ZMod p) F ∣ finrank (ZMod p) (GaloisField p (k * r)) := by
    rw [hfrE]; exact dvd_mul_left r k
  let φ : F →+* GaloisField p (k * r) := (FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := F) (L := GaloisField p (k * r)) hdvd).some.toRingHom
  have hlt : n < Nat.card (GaloisField p (k * r)) := by
    rw [GaloisField.card p (k * r) hkr]
    calc n ≤ k := le_max_left n 1
      _ = k * 1 := (mul_one k).symm
      _ ≤ k * r := Nat.mul_le_mul_left k hr
      _ < 2 ^ (k * r) := Nat.lt_two_pow_self
      _ ≤ p ^ (k * r) := Nat.pow_le_pow_left (Fact.out : Nat.Prime p).two_le _
  exact ⟨k * r, Nat.pos_of_ne_zero hkr, ⟨φ⟩, hlt⟩

/-- The common extended characteristic polynomial `χ(A + H_{α,a}, t)` for `(α, a)` in the
stratum `arrStratum (inducedAdjointArr A) X`. When the ground field
is a small finite field where the stratum has no rational points, it is evaluated over a finite
extension field large enough for the stratum to be inhabited. -/
noncomputable def stratumCharPoly {F : Type*} [Field F] {d m : ℕ}
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (X : AffineFlat (inducedAdjointArr A)) :
    Polynomial ℤ := by
  classical
  exact if h : ∃ u : (Fin d → F) × F, Fin.snoc u.1 u.2 ∈ arrStratum (inducedAdjointArr A) X then
    charPolyExt (extendArr A h.choose.1 h.choose.2)
  else if hfin : Nonempty (Fintype F) then
    let _ : Fintype F := hfin.some
    let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.prime_ringChar (R := F)⟩
    let hex := exists_galoisField_ringHom_card_gt F (Fintype.card (zeroFlats A ⊕ oneFlats A))
    let k := hex.choose
    let _ : Fintype (GaloisField (ringChar F) k) := Fintype.ofFinite _
    let φ : F →+* GaloisField (ringChar F) k := hex.choose_spec.2.1.some
    let X_E := affineFlatOrderIso_mapRingHomArr φ (inducedAdjointArr A) X
    let hlt : Fintype.card (zeroFlats A ⊕ oneFlats A) <
        Fintype.card (GaloisField (ringChar F) k) :=
      Nat.card_eq_fintype_card (α := GaloisField (ringChar F) k) ▸ hex.choose_spec.2.2
    let u_E := (nonempty_arrStratum_of_card_lt (mapRingHomArr φ (inducedAdjointArr A)) X_E
      hlt).choose
    charPolyExt (extendArr (mapRingHomArr φ A) (Fin.init u_E) (u_E (Fin.last d)))
  else 0

lemma stratumCharPoly_def {F : Type*} [Field F] {d m : ℕ}
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (X : AffineFlat (inducedAdjointArr A)) :
    stratumCharPoly A X = by
      classical
      exact if h : ∃ u : (Fin d → F) × F, Fin.snoc u.1 u.2 ∈ arrStratum (inducedAdjointArr A) X then
        charPolyExt (extendArr A h.choose.1 h.choose.2)
      else if hfin : Nonempty (Fintype F) then
        let _ : Fintype F := hfin.some
        let _ : Fact (Nat.Prime (ringChar F)) := ⟨CharP.prime_ringChar (R := F)⟩
        let hex := exists_galoisField_ringHom_card_gt F (Fintype.card (zeroFlats A ⊕ oneFlats A))
        let k := hex.choose
        let _ : Fintype (GaloisField (ringChar F) k) := Fintype.ofFinite _
        let φ : F →+* GaloisField (ringChar F) k := hex.choose_spec.2.1.some
        let X_E := affineFlatOrderIso_mapRingHomArr φ (inducedAdjointArr A) X
        let hlt : Fintype.card (zeroFlats A ⊕ oneFlats A) <
            Fintype.card (GaloisField (ringChar F) k) :=
          Nat.card_eq_fintype_card (α := GaloisField (ringChar F) k) ▸ hex.choose_spec.2.2
        let u_E := (nonempty_arrStratum_of_card_lt (mapRingHomArr φ (inducedAdjointArr A)) X_E
          hlt).choose
        charPolyExt (extendArr (mapRingHomArr φ A) (Fin.init u_E) (u_E (Fin.last d)))
      else 0 := by
  dsimp only [stratumCharPoly]

/-- Base change preserves presence of the degenerate ambient hyperplane `(0, 0)`. -/
lemma hasAmbientHyperplane_mapRingHomArr_iff {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {d m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    hasAmbientHyperplane (mapRingHomArr φ A) ↔ hasAmbientHyperplane A := by
  simp only [hasAmbientHyperplane_def]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
  · rintro ⟨i, hi⟩
    have hsnd : (mapRingHomArr φ A i).2 = 0 := congrArg Prod.snd hi
    rw [mapRingHomArr_apply, hypPair_def] at hsnd
    refine ⟨i, Prod.ext ?_ (φ.injective (by simpa using hsnd))⟩
    rw [← dotForm_normalVec A i, Prod.fst_zero, dotForm_eq_zero_iff]; ext j; apply φ.injective
    have h1 := LinearMap.congr_fun (congrArg Prod.fst hi) (Pi.single j 1)
    rw [mapRingHomArr_apply, hypPair_def] at h1
    simpa [dotForm_apply, Pi.single_apply] using h1
  · rw [mapRingHomArr_apply, hypPair_def, Prod.mk_eq_zero, dotForm_eq_zero_iff]
    refine ⟨funext fun j ↦ ?_, by simp [hi]⟩
    rw [normalVec_apply_eq, hi]; simp

/-- When `A` contains the ambient hyperplane `(0, 0)`, every stratum characteristic polynomial of
`A` vanishes. -/
lemma stratumCharPoly_of_hasAmbientHyperplane {F : Type*} [Field F] {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA_amb : hasAmbientHyperplane A)
    (X : AffineFlat (inducedAdjointArr A)) :
    stratumCharPoly A X = 0 := by
  classical
  by_cases hex : ∃ u : (Fin d → F) × F, Fin.snoc u.1 u.2 ∈ arrStratum (inducedAdjointArr A) X
  · rw [stratumCharPoly_def, dite_eq_left hex]
    exact charPolyExt_of_hasAmbientHyperplane (hasAmbientHyperplane_extendArr_of_left hA_amb _ _)
  · by_cases hfin : Nonempty (Fintype F)
    · rw [stratumCharPoly_def, dite_eq_right hex, dite_eq_left hfin]
      dsimp only
      exact charPolyExt_of_hasAmbientHyperplane (hasAmbientHyperplane_extendArr_of_left
        ((hasAmbientHyperplane_mapRingHomArr_iff _ A).mpr hA_amb) _ _)
    · rw [stratumCharPoly_def, dite_eq_right hex, dite_eq_right hfin]

/-- For any `(α, a) ∈ arrStratum (inducedAdjointArr A) X`, `stratumCharPoly A X` equals
`charPolyExt (extendArr A α a)`. -/
theorem stratumCharPoly_eq_charPolyExt_extendArr {F : Type*} [Field F] {d m : ℕ}
    {A : Fin m → ((Fin d → F) →ₗ[F] F) × F} (hA : IsEssentialArr A)
    {X : AffineFlat (inducedAdjointArr A)} {α : Fin d → F} {a : F}
    (hp : Fin.snoc α a ∈ arrStratum (inducedAdjointArr A) X) :
    stratumCharPoly A X = charPolyExt (extendArr A α a) := by
  classical
  have hex : ∃ u : (Fin d → F) × F, Fin.snoc u.1 u.2 ∈ arrStratum (inducedAdjointArr A) X :=
    ⟨(α, a), hp⟩
  rw [stratumCharPoly_def, dite_eq_left hex]
  exact charPolyExt_extendArr_eq_of_mem_arrStratum hA hex.choose_spec hp

/-- Base change along a field homomorphism preserves `charPolyExt`. -/
lemma charPolyExt_mapRingHomArr {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {d m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) :
    charPolyExt (mapRingHomArr φ A) = charPolyExt A := by
  have hamb := hasAmbientHyperplane_mapRingHomArr_iff φ A
  by_cases h : hasAmbientHyperplane A
  · rw [charPolyExt_of_hasAmbientHyperplane (hamb.mpr h), charPolyExt_of_hasAmbientHyperplane h]
  · rw [charPolyExt_of_not_hasAmbientHyperplane (fun h' ↦ h (hamb.mp h')),
      charPolyExt_of_not_hasAmbientHyperplane h]
    exact (charPolyAffine_eq_of_orderIso (affineFlatOrderIso_mapRingHomArr φ A)).symm

/-- Base change commutes with one-element extension `extendArr`. -/
lemma extendArr_mapRingHomArr {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {d m : ℕ} (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (α : Fin d → F) (a : F) :
    extendArr (mapRingHomArr φ A) (fun j ↦ φ (α j)) (φ a) =
      mapRingHomArr φ (extendArr A α a) := by
  funext i; refine Fin.lastCases ?_ ?_ i
  · rw [mapRingHomArr_apply, extendArr_last, extendArr_last, hypPair_def, hypPair_def]
    refine Prod.ext (congrArg dotForm (funext fun j ↦ congrArg φ ?_))
      (by rw [hypPair_def])
    rw [normalVec_apply_eq, extendArr_last, hypPair_def, dotForm_apply]
    simp [Pi.single_apply]
  · intro j; rw [mapRingHomArr_apply, extendArr_castSucc, extendArr_castSucc,
      hypPair_def, mapRingHomArr_apply, hypPair_def]
    refine Prod.ext (congrArg dotForm (funext fun k ↦ congrArg φ ?_)) rfl
    rw [normalVec_apply_eq, normalVec_apply_eq, extendArr_castSucc]

/-- Base change preserves absence of the degenerate ambient hyperplane `(0, 0)`. -/
lemma not_hasAmbientHyperplane_mapRingHomArr {F E : Type*} [Field F] [Field E]
    (φ : F →+* E) {d m : ℕ} {A : Fin m → ((Fin d → F) →ₗ[F] F) × F}
    (hA_amb : ¬ hasAmbientHyperplane A) :
    ¬ hasAmbientHyperplane (mapRingHomArr φ A) := by
  rw [hasAmbientHyperplane_def]; rintro ⟨i, hi⟩; apply hA_amb
  have hsnd : (mapRingHomArr φ A i).2 = 0 := congrArg Prod.snd hi
  rw [mapRingHomArr_apply, hypPair_def] at hsnd
  refine (hasAmbientHyperplane_def A).mpr ⟨i, Prod.ext ?_ (φ.injective (by simpa using hsnd))⟩
  rw [← dotForm_normalVec A i, Prod.fst_zero, dotForm_eq_zero_iff]; ext j; apply φ.injective
  have h1 := LinearMap.congr_fun (congrArg Prod.fst hi) (Pi.single j 1)
  rw [mapRingHomArr_apply, hypPair_def] at h1
  simpa [dotForm_apply, Pi.single_apply] using h1

end Theorem21

end Papers.arxiv_2308_09885
