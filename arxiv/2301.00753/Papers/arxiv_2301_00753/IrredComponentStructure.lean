module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.PolynomialRepresentation

/-!
# Irreducible Component Structure of `𝔽_{p^2}[X] / ⟨X^n - 1⟩` (Lemma 3.4)

Formalization of Lemma 3.4 of Dastbasteh and Shivji (`arXiv:2301.00753v1`)
describing the `ZMod p`-structure and `(ZMod p)[X]`-submodule lattice of each component
`N_f = componentSubmodule p F n f = ⟨(X^n - 1) / f(X)⟩` for a monic irreducible factor `f` of
`X^n - 1` over `ZMod p` when `Nat.Coprime n p`:

1. **Coordinate decomposition (`polyCoordZero`, `polyCoordOne`)**:
   Unique representation `Q = Q₀.map ι + C ω * Q₁.map ι` of `Q ∈ F[X]` over `(ZMod p)[X]` with
   respect to a quadratic basis `(1, ω)`, and divisibility equivalence
   `M.map ι ∣ Q₀.map ι + C ω * Q₁.map ι ↔ M ∣ Q₀ ∧ M ∣ Q₁`.
2. **Lemma 3.4(1) (`linearIndependent_pow_smul_of_mem_componentSubmodule`)**:
   Every nonzero `r ∈ N_f` generates a cyclic `(ZMod p)[X]`-submodule `fpSpan r` with
   `ZMod p`-basis `{r, X • r, ..., X^(deg f - 1) • r}` and dimension `deg f`.
3. **Lemma 3.4(3) (`finrank_componentSubmodule`)**:
   `N_f = fpSpan u_f ⊕ fpSpan (ω • u_f)` is `F`-linear of `ZMod p`-dimension `2 * deg f`.
4. **Lemma 3.4(2) (`eq_fpSpan_and_finrank_of_lt_componentSubmodule`)**:
   Every proper nonzero additive cyclic subcode `C < N_f` has `ZMod p`-dimension `deg f` and
   equals `fpSpan r` for any nonzero `r ∈ C`.
5. **Lemma 3.4(4) (`canonicalIrredSubcode`, `card_irredSubcodeIndex`)**:
   There are exactly `p ^ deg f + 1` irreducible additive cyclic subcodes of `N_f`, namely
   `fpSpan (ω • u_f)` and `fpSpan (u_f + A • (ω • u_f))` for `A ∈ (ZMod p)[X]` with
   `deg A < deg f`.

## Formalization Notes

* Lemma 3.4(4) states `2^k + 1` (`k = deg f`) for the number of irreducible
  additive cyclic codes inside `N_f` over `𝔽_{p^2}`; for a general prime `p`, the exact count is
  `(p^{2k} - 1) / (p^k - 1) = p^k + 1`, specializing to `2^k + 1` when `p = 2`.
-/

@[expose] public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

section PolyCoordinates

private theorem finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (g : ι → R[X]) (m : ℕ) : (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem mem_fpSpan_iff {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {x y : PolyQuot F n} :
    y ∈ fpSpan (p := p) x ↔ ∃ Q : (ZMod p)[X], Q • x = y :=
  Submodule.mem_span_singleton

private theorem mem_componentSubmodule_iff_quot {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {f : (ZMod p)[X]} {x : PolyQuot F n} :
    x ∈ componentSubmodule p F n f ↔
      ∃ R : PolyQuot F n, R * mkPolyQuot n ((cofactor n f).map (algebraMap (ZMod p) F)) = x := by
  change x ∈ Ideal.span _ ↔ _
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, (hc.trans (mul_comm _ _)).symm⟩,
    fun ⟨R, hR⟩ ↦ ⟨R, hR.symm.trans (mul_comm _ _)⟩⟩

/-- Apply a `𝔽_p`-linear functional `φ : F →ₗ[ZMod p] ZMod p` coefficientwise to a polynomial
`Q ∈ F[X]`. -/
noncomputable def polyCoordAux {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (φ : F →ₗ[ZMod p] ZMod p) (Q : F[X]) : (ZMod p)[X] :=
  ∑ i ∈ Q.support, Polynomial.C (φ (Q.coeff i)) * X ^ i

private theorem polyCoordAux_coeff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (φ : F →ₗ[ZMod p] ZMod p) (Q : F[X]) (m : ℕ) :
    (polyCoordAux φ Q).coeff m = φ (Q.coeff m) := by
  simp only [polyCoordAux, finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ Q.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro i _ him
      simp only [Ne.symm him, ↓reduceIte]
    · intro h; exact absurd hm h
  · rw [Polynomial.notMem_support_iff.mp hm, map_zero, Finset.sum_eq_zero]
    intro i hi
    have hne : m ≠ i := fun h ↦ hm (h ▸ hi)
    simp only [hne, ↓reduceIte]

/-- `ZMod p`-coefficient polynomial of the `1`-coordinate of `Q ∈ F[X]` with respect to
the quadratic basis `(1, ω)`. -/
noncomputable def polyCoordZero (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) [QuadraticBasis p F ω] :
    F[X] →ₗ[ZMod p] (ZMod p)[X] where
  toFun := polyCoordAux (coordZero p F ω)
  map_add' P Q := by
    ext m
    simp only [polyCoordAux_coeff, Polynomial.coeff_add, map_add]
  map_smul' c Q := by
    ext m
    simp only [polyCoordAux_coeff, AddMonoidAlgebra.coeff_smul_apply, map_smul, RingHom.id_apply]

/-- `ZMod p`-coefficient polynomial of the `ω`-coordinate of `Q ∈ F[X]` with respect to
the quadratic basis `(1, ω)`. -/
noncomputable def polyCoordOne (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) [QuadraticBasis p F ω] :
    F[X] →ₗ[ZMod p] (ZMod p)[X] where
  toFun := polyCoordAux (coordOne p F ω)
  map_add' P Q := by
    ext m
    simp only [polyCoordAux_coeff, Polynomial.coeff_add, map_add]
  map_smul' c Q := by
    ext m
    simp only [polyCoordAux_coeff, AddMonoidAlgebra.coeff_smul_apply, map_smul, RingHom.id_apply]

@[simp]
theorem polyCoordZero_coeff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] (Q : F[X]) (m : ℕ) :
    (polyCoordZero p F ω Q).coeff m = coordZero p F ω (Q.coeff m) :=
  polyCoordAux_coeff (coordZero p F ω) Q m

@[simp]
theorem polyCoordOne_coeff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] (Q : F[X]) (m : ℕ) :
    (polyCoordOne p F ω Q).coeff m = coordOne p F ω (Q.coeff m) :=
  polyCoordAux_coeff (coordOne p F ω) Q m

theorem eq_polyCoordZero_add_polyCoordOne_mul {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] (Q : F[X]) :
    Q = (polyCoordZero p F ω Q).map (algebraMap (ZMod p) F) +
      Polynomial.C ω * (polyCoordOne p F ω Q).map (algebraMap (ZMod p) F) := by
  ext m
  simp only [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C_mul,
    polyCoordZero_coeff, polyCoordOne_coeff]
  conv_lhs => rw [eq_coordZero_add_coordOne_mul (p := p) (ω := ω) (Q.coeff m)]
  rw [mul_comm ω]

@[simp]
theorem polyCoordZero_map_add_C_mul_map {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] (A B : (ZMod p)[X]) :
    polyCoordZero p F ω
      (A.map (algebraMap (ZMod p) F) + Polynomial.C ω * B.map (algebraMap (ZMod p) F)) = A := by
  ext m
  simp only [polyCoordZero_coeff, Polynomial.coeff_add, Polynomial.coeff_map,
    Polynomial.coeff_C_mul, map_add, coordZero_algebraMap]
  have h2 : coordZero p F ω (ω * algebraMap (ZMod p) F (B.coeff m)) = 0 := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, coordZero_omega, smul_zero]
  rw [h2, add_zero]

@[simp]
theorem polyCoordOne_map_add_C_mul_map {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] (A B : (ZMod p)[X]) :
    polyCoordOne p F ω
      (A.map (algebraMap (ZMod p) F) + Polynomial.C ω * B.map (algebraMap (ZMod p) F)) = B := by
  ext m
  simp only [polyCoordOne_coeff, Polynomial.coeff_add, Polynomial.coeff_map,
    Polynomial.coeff_C_mul, map_add, coordOne_algebraMap, zero_add]
  rw [mul_comm, ← Algebra.smul_def, map_smul, coordOne_omega, smul_eq_mul, mul_one]

theorem map_dvd_map_add_C_mul_map_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] (M A B : (ZMod p)[X]) :
    M.map (algebraMap (ZMod p) F) ∣
      (A.map (algebraMap (ZMod p) F) + Polynomial.C ω * B.map (algebraMap (ZMod p) F)) ↔
        M ∣ A ∧ M ∣ B := by
  constructor
  · rintro ⟨U, hU⟩
    rw [eq_polyCoordZero_add_polyCoordOne_mul (p := p) (ω := ω) U] at hU
    have hexp : M.map (algebraMap (ZMod p) F) *
        ((polyCoordZero p F ω U).map (algebraMap (ZMod p) F) +
          Polynomial.C ω * (polyCoordOne p F ω U).map (algebraMap (ZMod p) F)) =
        (M * polyCoordZero p F ω U).map (algebraMap (ZMod p) F) +
          Polynomial.C ω * (M * polyCoordOne p F ω U).map (algebraMap (ZMod p) F) := by
      simp only [Polynomial.map_mul]
      ring
    rw [hexp] at hU
    have hA := congrArg (polyCoordZero p F ω) hU
    have hB := congrArg (polyCoordOne p F ω) hU
    simp only [polyCoordZero_map_add_C_mul_map, polyCoordOne_map_add_C_mul_map] at hA hB
    exact ⟨⟨_, hA⟩, ⟨_, hB⟩⟩
  · rintro ⟨⟨U₀, rfl⟩, ⟨U₁, rfl⟩⟩
    refine ⟨U₀.map (algebraMap (ZMod p) F) + Polynomial.C ω * U₁.map (algebraMap (ZMod p) F), ?_⟩
    simp only [Polynomial.map_mul]
    ring

end PolyCoordinates

section IrredComponentLemmas

/-- The standard generator `u_f = (X^n - 1) / f(X)` of the `f`-component submodule `N_f`. -/
noncomputable def componentGen (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (n : ℕ) (f : (ZMod p)[X]) : PolyQuot F n :=
  mkPolyQuot n ((cofactor n f).map (algebraMap (ZMod p) F))

theorem componentGen_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (n : ℕ) (f : (ZMod p)[X]) :
    componentGen p F n f = mkPolyQuot n ((cofactor n f).map (algebraMap (ZMod p) F)) := rfl

theorem componentGen_mem_componentSubmodule {p : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (n : ℕ) (f : (ZMod p)[X]) :
    componentGen p F n f ∈ componentSubmodule p F n f :=
  mem_componentSubmodule_iff_quot.mpr ⟨1, by simp [componentGen]⟩

theorem componentGen_ne_zero {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    (F : Type*) [Field F] [Algebra (ZMod p) F]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    componentGen p F n f ≠ 0 := by
  intro h0
  have h1 : f.map (algebraMap (ZMod p) F) * (cofactor n f).map (algebraMap (ZMod p) F) =
      (X ^ n - 1 : F[X]) := by
    rw [← Polynomial.map_mul, mul_cofactor_eq hcop hf]; simp
  change Ideal.Quotient.mk _ _ = 0 at h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  rcases h0 with ⟨V, hV⟩
  have h2 : (X ^ n - 1 : F[X]) * (f.map (algebraMap (ZMod p) F) * V - 1) = 0 := by
    calc
      (X ^ n - 1 : F[X]) * (f.map (algebraMap (ZMod p) F) * V - 1)
          = f.map (algebraMap (ZMod p) F) * ((X ^ n - 1) * V) - (X ^ n - 1) := by ring
      _ = f.map (algebraMap (ZMod p) F) * (cofactor n f).map (algebraMap (ZMod p) F) -
            (X ^ n - 1) := by rw [← hV]
      _ = 0 := by rw [h1, sub_self]
  have hxn_ne : (X ^ n - 1 : F[X]) ≠ 0 := by
    have hn0 : n ≠ 0 := fun h ↦ Nat.Prime.ne_one Fact.out (by simpa [h] using hcop)
    exact (Polynomial.monic_X_pow_sub_C (1 : F) hn0).ne_zero
  rcases mul_eq_zero.mp h2 with h | h
  · exact hxn_ne h
  · have hdvd1 : f.map (algebraMap (ZMod p) F) ∣ 1 := ⟨V, (eq_of_sub_eq_zero h).symm⟩
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
    have hdeg_pos : 0 < (f.map (algebraMap (ZMod p) F)).natDegree := by
      rw [(monic_of_mem_irredFactors hf).natDegree_map]
      exact natDegree_pos_of_mem_irredFactors hf
    rw [Polynomial.natDegree_one] at hdeg
    omega

/-- **Lemma 3.4(1)**: For any nonzero element `r ∈ N_f`, the cyclic
`(ZMod p)[X]`-submodule `fpSpan r` has `ZMod p`-basis `{r, X • r, ..., X^(deg f - 1) • r}`
and dimension `deg f`. -/
theorem linearIndependent_pow_smul_of_mem_componentSubmodule {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    {r : PolyQuot F n} (hr : r ∈ componentSubmodule p F n f) (hr0 : r ≠ 0) :
    LinearIndependent (ZMod p) (fun j : Fin f.natDegree ↦ (X ^ (j : ℕ) : (ZMod p)[X]) • r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : (ZMod p)[X] := ∑ j : Fin f.natDegree, Polynomial.C (c j) * X ^ (j : ℕ)
  have hPr : P • r = 0 := by
    simp only [P, Finset.sum_smul]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hc
    rw [← Polynomial.smul_eq_C_mul, IsScalarTower.smul_assoc]
  have hP0 : P = 0 := by
    by_contra hP_ne
    have hdegP : P.natDegree < f.natDegree := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨natDegree_pos_of_mem_irredFactors hf, fun j _ ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_X_pow_le (c j) j).trans_lt j.2
    have hndvd : ¬ f ∣ P := fun hdvd ↦
      Nat.not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hP_ne) hdegP
    have hcop_Pf : IsCoprime P f :=
      ((irreducible_of_mem_irredFactors hf).coprime_iff_not_dvd.mpr hndvd).symm
    rcases hcop_Pf with ⟨u, v, huv⟩
    have hfr : f • r = 0 := (mem_componentSubmodule_iff_smul_eq_zero hcop hf r).mp hr
    have hr_eq : r = 0 := by
      calc
        r = (1 : (ZMod p)[X]) • r := (one_smul _ r).symm
        _ = (u * P + v * f) • r := by rw [huv]
        _ = u • (P • r) + v • (f • r) := by rw [add_smul, mul_smul, mul_smul]
        _ = 0 := by rw [hPr, hfr, smul_zero, smul_zero, add_zero]
    exact hr0 hr_eq
  intro j
  have hcoeff := congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff (j : ℕ)) hP0
  dsimp only [P] at hcoeff
  simp only [finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro i _ hij
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
    simp only [hne, ↓reduceIte]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem span_pow_smul_eq_fpSpan (p : ℕ) {n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    {r : PolyQuot F n} (hr : r ∈ componentSubmodule p F n f) :
    Submodule.span (ZMod p)
      (Set.range (fun j : Fin f.natDegree ↦ (X ^ (j : ℕ) : (ZMod p)[X]) • r)) =
      submoduleToZModSubmodule (fpSpan (p := p) r) := by
  have hm := monic_of_mem_irredFactors hf
  have hfr : f • r = 0 := (mem_componentSubmodule_iff_smul_eq_zero hcop hf r).mp hr
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact mem_fpSpan_iff.mpr ⟨X ^ (j : ℕ), rfl⟩
  · intro y hy; rcases mem_fpSpan_iff.mp hy with ⟨Q, rfl⟩
    have hmod := Polynomial.modByMonic_add_div Q f
    have hQr : Q • r = (Q %ₘ f) • r := by
      calc
        Q • r = (Q %ₘ f + f * (Q /ₘ f)) • r := by conv_lhs => rw [← hmod]
        _ = (Q %ₘ f) • r + (Q /ₘ f) • (f • r) := by rw [add_smul, mul_comm f, mul_smul]
        _ = (Q %ₘ f) • r := by rw [hfr, smul_zero, add_zero]
    rw [hQr]
    by_cases hR0 : Q %ₘ f = 0
    · rw [hR0, zero_smul]; exact zero_mem _
    · have hdeg : (Q %ₘ f).natDegree < f.natDegree :=
        Polynomial.natDegree_lt_natDegree hR0 (Polynomial.degree_modByMonic_lt Q hm)
      have hR_eq : Q %ₘ f =
          ∑ j : Fin f.natDegree, Polynomial.C ((Q %ₘ f).coeff (j : ℕ)) * X ^ (j : ℕ) := by
        ext m
        simp only [finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        by_cases hm_lt : m < f.natDegree
        · rw [Finset.sum_eq_single ⟨m, hm_lt⟩]
          · simp
          · intro j _ hj
            have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
            simp only [hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
          intro j _
          have hne : m ≠ (j : ℕ) := by omega
          simp only [hne, ↓reduceIte]
      rw [hR_eq, Finset.sum_smul]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [← Polynomial.smul_eq_C_mul, IsScalarTower.smul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem finrank_fpSpan_eq_natDegree (p : ℕ) {n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    {r : PolyQuot F n} (hr : r ∈ componentSubmodule p F n f) (hr0 : r ≠ 0) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule (fpSpan (p := p) r)) = f.natDegree := by
  rw [← span_pow_smul_eq_fpSpan p hcop hf hr,
    finrank_span_eq_card (linearIndependent_pow_smul_of_mem_componentSubmodule hcop hf hr hr0),
    Fintype.card_fin]

/-- **Lemma 3.4(3)**: `N_f = componentSubmodule p F n f` is `F`-linear,
decomposes as `fpSpan u_f ⊕ fpSpan (ω • u_f)`, and has `ZMod p`-dimension `2 * deg f`. -/
theorem smul_mem_componentSubmodule_of_field {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (f : (ZMod p)[X]) (c : F) {x : PolyQuot F n}
    (hx : x ∈ componentSubmodule p F n f) :
    (mkPolyQuot n (Polynomial.C c) * x) ∈ componentSubmodule p F n f := by
  rcases mem_componentSubmodule_iff_quot.mp hx with ⟨R, rfl⟩
  refine mem_componentSubmodule_iff_quot.mpr ⟨mkPolyQuot n (Polynomial.C c) * R, ?_⟩
  rw [mul_assoc]

theorem componentSubmodule_eq_sup_fpSpan {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    componentSubmodule p F n f =
      fpSpan (p := p) (componentGen p F n f) ⊔
        fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
  have hdvd_xn : f ∣ (X ^ n - 1 : (ZMod p)[X]) := dvd_X_pow_sub_one_of_mem_irredFactors hcop hf
  apply le_antisymm
  · intro x hx
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rcases (mem_componentSubmodule_iff_dvd hdvd_xn Q).mp hx with ⟨U, rfl⟩
    rw [eq_polyCoordZero_add_polyCoordOne_mul (p := p) (ω := ω) U]
    have hsplit : mkPolyQuot n ((cofactor n f).map (algebraMap (ZMod p) F) *
        ((polyCoordZero p F ω U).map (algebraMap (ZMod p) F) +
          Polynomial.C ω * (polyCoordOne p F ω U).map (algebraMap (ZMod p) F))) =
        (polyCoordZero p F ω U) • componentGen p F n f +
          (polyCoordOne p F ω U) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
      simp only [componentGen, zmodPoly_smul_def, mkPolyQuot_apply, ← map_mul, ← map_add]
      apply congrArg (Ideal.Quotient.mk _)
      ring
    change mkPolyQuot n _ ∈ _
    rw [hsplit]
    exact Submodule.add_mem_sup
      (mem_fpSpan_iff.mpr ⟨polyCoordZero p F ω U, rfl⟩)
      (mem_fpSpan_iff.mpr ⟨polyCoordOne p F ω U, rfl⟩)
  · refine sup_le ?_ ?_
    · intro y hy; rcases mem_fpSpan_iff.mp hy with ⟨A, rfl⟩
      exact (componentSubmodule p F n f).smul_mem A (componentGen_mem_componentSubmodule F n f)
    · intro y hy; rcases mem_fpSpan_iff.mp hy with ⟨B, rfl⟩
      exact (componentSubmodule p F n f).smul_mem B
        (smul_mem_componentSubmodule_of_field f ω (componentGen_mem_componentSubmodule F n f))

theorem disjoint_fpSpan_componentGen {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    Disjoint (fpSpan (p := p) (componentGen p F n f))
      (fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f)) := by
  rw [disjoint_iff]
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨?_, fun hx ↦ by subst hx; exact ⟨zero_mem _, zero_mem _⟩⟩
  rintro ⟨h1, h2⟩
  rcases mem_fpSpan_iff.mp h1 with ⟨A, rfl⟩
  rcases mem_fpSpan_iff.mp h2 with ⟨B, hB⟩
  have heq : mkPolyQuot n ((cofactor n f).map (algebraMap (ZMod p) F) *
      (A.map (algebraMap (ZMod p) F) + Polynomial.C ω * (-B).map (algebraMap (ZMod p) F))) = 0 := by
    have h1 : A • componentGen p F n f -
        B • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) = 0 :=
      sub_eq_zero.mpr hB.symm
    convert h1 using 1
    simp only [componentGen, zmodPoly_smul_def, mkPolyQuot_apply, ← map_mul, ← map_sub]
    apply congrArg (Ideal.Quotient.mk _)
    simp only [Polynomial.map_neg]
    ring
  change Ideal.Quotient.mk _ _ = 0 at heq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at heq
  have hxn : (X ^ n - 1 : F[X]) =
      (cofactor n f).map (algebraMap (ZMod p) F) * f.map (algebraMap (ZMod p) F) := by
    rw [← Polynomial.map_mul, mul_comm, mul_cofactor_eq hcop hf]; simp
  rw [hxn] at heq
  have hcof_ne : (cofactor n f).map (algebraMap (ZMod p) F) ≠ 0 := by
    intro h0
    have hxn0 : (X ^ n - 1 : F[X]) = 0 := by rw [hxn, h0, zero_mul]
    have hn0 : n ≠ 0 := fun h ↦ Nat.Prime.ne_one Fact.out (by simpa [h] using hcop)
    exact (Polynomial.monic_X_pow_sub_C (1 : F) hn0).ne_zero hxn0
  have hdvd_f : f.map (algebraMap (ZMod p) F) ∣
      (A.map (algebraMap (ZMod p) F) + Polynomial.C ω * (-B).map (algebraMap (ZMod p) F)) :=
    (mul_dvd_mul_iff_left hcof_ne).mp heq
  have hdvdA : f ∣ A := ((map_dvd_map_add_C_mul_map_iff (p := p) (ω := ω) f A (-B)).mp hdvd_f).1
  rcases hdvdA with ⟨U, rfl⟩
  have hfr : f • componentGen p F n f = 0 :=
    (mem_componentSubmodule_iff_smul_eq_zero hcop hf _).mp
      (componentGen_mem_componentSubmodule F n f)
  rw [mul_comm, mul_smul, hfr, smul_zero]

theorem omega_mul_ne_zero_of_ne_zero {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {x : PolyQuot F n} (hx0 : x ≠ 0) :
    mkPolyQuot n (Polynomial.C ω) * x ≠ 0 := by
  intro h0
  apply hx0
  have hω_ne : ω ≠ 0 :=
    (QuadraticBasis.linearIndependent_one_ω (p := p) (F := F) (ω := ω)).ne_zero 1
  calc
    x = mkPolyQuot n (Polynomial.C ω⁻¹) * (mkPolyQuot n (Polynomial.C ω) * x) := by
        rw [← mul_assoc, ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hω_ne]
        simp
    _ = 0 := by rw [h0, mul_zero]

theorem finrank_componentSubmodule {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule (componentSubmodule p F n f)) =
      2 * f.natDegree := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  have hn0 : n ≠ 0 := fun h ↦ Nat.Prime.ne_one Fact.out (by simpa [h] using hcop)
  let _ : NeZero n := ⟨hn0⟩
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  let u := componentGen p F n f
  let wu := mkPolyQuot n (Polynomial.C ω) * u
  have hu_mem : u ∈ componentSubmodule p F n f := componentGen_mem_componentSubmodule F n f
  have hwu_mem : wu ∈ componentSubmodule p F n f :=
    smul_mem_componentSubmodule_of_field f ω hu_mem
  have hu0 : u ≠ 0 := componentGen_ne_zero hcop F hf
  have hwu0 : wu ≠ 0 := omega_mul_ne_zero_of_ne_zero (p := p) (ω := ω) hu0
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (submoduleToZModSubmodule (fpSpan (p := p) u))
    (submoduleToZModSubmodule (fpSpan (p := p) wu))
  have hdisj : Disjoint (submoduleToZModSubmodule (fpSpan (p := p) u))
      (submoduleToZModSubmodule (fpSpan (p := p) wu)) := by
    rw [disjoint_iff]
    ext x
    have h0 := disjoint_iff.mp (disjoint_fpSpan_componentGen (ω := ω) hcop hf)
    simp only [Submodule.mem_inf, Submodule.mem_bot, mem_submoduleToZModSubmodule] at h0 ⊢
    exact ⟨fun hx ↦ by
      have : x ∈ fpSpan (p := p) u ⊓ fpSpan (p := p) wu := hx
      rw [h0] at this; exact this,
      fun hx ↦ by subst hx; exact ⟨zero_mem _, zero_mem _⟩⟩
  have hcomp : componentSubmodule p F n f = fpSpan (p := p) u ⊔ fpSpan (p := p) wu :=
    componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hf
  have hsup_eq : submoduleToZModSubmodule (fpSpan (p := p) u) ⊔
      submoduleToZModSubmodule (fpSpan (p := p) wu) =
      submoduleToZModSubmodule (componentSubmodule p F n f) := by
    ext x
    simp only [Submodule.mem_sup, mem_submoduleToZModSubmodule]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [hcomp]
      exact Submodule.add_mem_sup ha hb
    · intro hx
      rw [hcomp] at hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hsup_eq] at hsup
  rw [finrank_fpSpan_eq_natDegree p hcop hf hu_mem hu0,
    finrank_fpSpan_eq_natDegree p hcop hf hwu_mem hwu0] at hsup
  omega

/-- **Lemma 3.4(2)**: Every proper nonzero additive cyclic subcode
`C < N_f` has `ZMod p`-dimension `deg f` and is generated as a `(ZMod p)[X]`-module
by any single nonzero element `r ∈ C`. -/
theorem eq_fpSpan_and_finrank_of_lt_componentSubmodule {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    {C : Submodule (ZMod p)[X] (PolyQuot F n)}
    (hC_lt : C < componentSubmodule p F n f) :
    (∀ {r : PolyQuot F n}, r ∈ C → r ≠ 0 →
      C = fpSpan r ∧ Module.finrank (ZMod p) (submoduleToZModSubmodule C) = f.natDegree) := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  have hn0 : n ≠ 0 := fun h ↦ Nat.Prime.ne_one Fact.out (by simpa [h] using hcop)
  let _ : NeZero n := ⟨hn0⟩
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  intro r hrC hr0
  have hrN : r ∈ componentSubmodule p F n f := hC_lt.le hrC
  have hspan_le : fpSpan (p := p) r ≤ C := by
    intro y hy; rcases mem_fpSpan_iff.mp hy with ⟨Q, rfl⟩
    exact C.smul_mem Q hrC
  have hspan_dim : Module.finrank (ZMod p) (submoduleToZModSubmodule (fpSpan (p := p) r)) =
      f.natDegree :=
    finrank_fpSpan_eq_natDegree p hcop hf hrN hr0
  have heq_mod : fpSpan (p := p) r = C := by
    by_contra hne
    have hex_s : ∃ s ∈ C, s ∉ fpSpan (p := p) r := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hspan_le hall)
    obtain ⟨s, hsC, hs_notMem⟩ := hex_s
    have hs0 : s ≠ 0 := fun hs ↦ hs_notMem (hs ▸ zero_mem _)
    have hsN : s ∈ componentSubmodule p F n f := hC_lt.le hsC
    have hdisj : Disjoint (submoduleToZModSubmodule (fpSpan (p := p) r))
        (submoduleToZModSubmodule (fpSpan (p := p) s)) := by
      rw [disjoint_iff]
      ext z
      simp only [Submodule.mem_inf, Submodule.mem_bot, mem_submoduleToZModSubmodule]
      refine ⟨?_, fun hz ↦ by subst hz; exact ⟨zero_mem _, zero_mem _⟩⟩
      rintro ⟨hzR, hzS⟩
      by_contra hz0
      have hzN : z ∈ componentSubmodule p F n f := hC_lt.le (hspan_le hzR)
      have hzR_le : fpSpan (p := p) z ≤ fpSpan (p := p) r := by
        intro y hy; rcases mem_fpSpan_iff.mp hy with ⟨Q, rfl⟩
        exact (fpSpan (p := p) r).smul_mem Q hzR
      have hzS_le : fpSpan (p := p) z ≤ fpSpan (p := p) s := by
        intro y hy; rcases mem_fpSpan_iff.mp hy with ⟨Q, rfl⟩
        exact (fpSpan (p := p) s).smul_mem Q hzS
      have hzR_eq : fpSpan (p := p) z = fpSpan (p := p) r := by
        have hdim_eq : Module.finrank (ZMod p) (submoduleToZModSubmodule (fpSpan (p := p) z)) =
            Module.finrank (ZMod p) (submoduleToZModSubmodule (fpSpan (p := p) r)) := by
          rw [finrank_fpSpan_eq_natDegree p hcop hf hzN hz0, hspan_dim]
        have heq_z : submoduleToZModSubmodule (fpSpan (p := p) z) =
            submoduleToZModSubmodule (fpSpan (p := p) r) :=
          Submodule.eq_of_le_of_finrank_eq hzR_le hdim_eq
        ext x
        exact Iff.of_eq (congrArg (fun S : Submodule (ZMod p) (PolyQuot F n) ↦ x ∈ S) heq_z)
      have hzS_eq : fpSpan (p := p) z = fpSpan (p := p) s := by
        have hdim_eq : Module.finrank (ZMod p) (submoduleToZModSubmodule (fpSpan (p := p) z)) =
            Module.finrank (ZMod p) (submoduleToZModSubmodule (fpSpan (p := p) s)) := by
          rw [finrank_fpSpan_eq_natDegree p hcop hf hzN hz0,
            finrank_fpSpan_eq_natDegree p hcop hf hsN hs0]
        have heq_z : submoduleToZModSubmodule (fpSpan (p := p) z) =
            submoduleToZModSubmodule (fpSpan (p := p) s) :=
          Submodule.eq_of_le_of_finrank_eq hzS_le hdim_eq
        ext x
        exact Iff.of_eq (congrArg (fun S : Submodule (ZMod p) (PolyQuot F n) ↦ x ∈ S) heq_z)
      have hs_in_z : s ∈ fpSpan (p := p) z := by
        rw [hzS_eq]; exact mem_fpSpan_iff.mpr ⟨1, one_smul _ _⟩
      exact hs_notMem (hzR_eq ▸ hs_in_z)
    have hsup_le : submoduleToZModSubmodule (fpSpan (p := p) r) ⊔
        submoduleToZModSubmodule (fpSpan (p := p) s) ≤
        submoduleToZModSubmodule (componentSubmodule p F n f) := by
      refine sup_le (hspan_le.trans hC_lt.le) ?_
      intro y hy; rcases mem_fpSpan_iff.mp hy with ⟨Q, rfl⟩
      exact hC_lt.le (C.smul_mem Q hsC)
    have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq
      (submoduleToZModSubmodule (fpSpan (p := p) r))
      (submoduleToZModSubmodule (fpSpan (p := p) s))
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hfin_sup
    have hfin_eq : Module.finrank (ZMod p)
        ↥(submoduleToZModSubmodule (fpSpan (p := p) r) ⊔
          submoduleToZModSubmodule (fpSpan (p := p) s)) =
        Module.finrank (ZMod p) (submoduleToZModSubmodule (componentSubmodule p F n f)) := by
      rw [hfin_sup, hspan_dim, finrank_fpSpan_eq_natDegree p hcop hf hsN hs0,
        finrank_componentSubmodule (ω := ω) hcop hf]
      omega
    have hsup_eq_N : submoduleToZModSubmodule (fpSpan (p := p) r) ⊔
        submoduleToZModSubmodule (fpSpan (p := p) s) =
        submoduleToZModSubmodule (componentSubmodule p F n f) :=
      Submodule.eq_of_le_of_finrank_eq hsup_le hfin_eq
    apply hC_lt.not_ge
    intro x hx
    have hx' : x ∈ submoduleToZModSubmodule (fpSpan (p := p) r) ⊔
        submoduleToZModSubmodule (fpSpan (p := p) s) := by
      rw [hsup_eq_N]; exact hx
    rcases Submodule.mem_sup.mp hx' with ⟨a, ha, b, hb, rfl⟩
    refine add_mem (hspan_le ha) ?_
    rcases mem_fpSpan_iff.mp hb with ⟨Q, rfl⟩
    exact C.smul_mem Q hsC
  refine ⟨heq_mod.symm, ?_⟩
  rw [← heq_mod]
  exact hspan_dim

/-- Index type `{∞} ⊔ {A ∈ (ZMod p)[X] | deg A < deg f}` of cardinality `p ^ deg f + 1`
parameterizing the canonical generators of irreducible subcodes of `N_f`. -/
abbrev IrredSubcodeIndex (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) : Type :=
  Option {A : (ZMod p)[X] // A.natDegree < f.natDegree}

/-- Coordinate equivalence between polynomials over `𝔽_p` of degree `< deg f` and
`Fin f.natDegree → ZMod p`. -/
noncomputable def polyBelowDegEquiv (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X])
    (hf0 : 0 < f.natDegree) :
    {A : (ZMod p)[X] // A.natDegree < f.natDegree} ≃ (Fin f.natDegree → ZMod p) where
  toFun A j := A.1.coeff (j : ℕ)
  invFun c :=
    ⟨∑ j : Fin f.natDegree, Polynomial.C (c j) * X ^ (j : ℕ), by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨hf0, fun j _ ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_X_pow_le (c j) j).trans_lt j.2⟩
  left_inv A := by
    ext m
    dsimp only
    simp only [finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hm : m < f.natDegree
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro j _ hj
        have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hm_ge : A.1.natDegree < m := lt_of_lt_of_le A.2 (Nat.not_lt.mp hm)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm_ge, Finset.sum_eq_zero]
      intro j _
      have hne : m ≠ (j : ℕ) := by omega
      simp only [hne, ↓reduceIte]
  right_inv c := by
    ext j
    dsimp only
    simp only [finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
      simp only [hne, ↓reduceIte]
    · intro hj; exact absurd (Finset.mem_univ j) hj

noncomputable instance instFintypeIrredSubcodeIndex (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    Fintype (IrredSubcodeIndex p f) := by
  classical
  by_cases hf0 : 0 < f.natDegree
  · let _ : Fintype {A : (ZMod p)[X] // A.natDegree < f.natDegree} :=
      Fintype.ofEquiv (Fin f.natDegree → ZMod p) (polyBelowDegEquiv p f hf0).symm
    infer_instance
  · have hempty : IsEmpty {A : (ZMod p)[X] // A.natDegree < f.natDegree} :=
      ⟨fun A ↦ hf0 (Nat.zero_le _ |>.trans_lt A.2)⟩
    let _ : Fintype {A : (ZMod p)[X] // A.natDegree < f.natDegree} := Fintype.ofIsEmpty
    infer_instance

theorem card_irredSubcodeIndex (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) (hf0 : 0 < f.natDegree) :
    Fintype.card (IrredSubcodeIndex p f) = p ^ f.natDegree + 1 := by
  rw [Fintype.card_congr (Equiv.optionCongr (polyBelowDegEquiv p f hf0))]
  simp [ZMod.card]

/-- Canonical generator element in `N_f` corresponding to `idx : IrredSubcodeIndex p f`:
`none ↦ ω * u_f`, and `some A ↦ u_f + A • (ω * u_f)`. -/
noncomputable def canonicalIrredGenElem (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) (n : ℕ) (f : (ZMod p)[X])
    (idx : IrredSubcodeIndex p f) : PolyQuot F n :=
  match idx with
  | none => mkPolyQuot n (Polynomial.C ω) * componentGen p F n f
  | some A =>
      componentGen p F n f + A.1 • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f)

theorem canonicalIrredGenElem_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) (n : ℕ) (f : (ZMod p)[X])
    (idx : IrredSubcodeIndex p f) :
    canonicalIrredGenElem p F ω n f idx =
      match idx with
      | none => mkPolyQuot n (Polynomial.C ω) * componentGen p F n f
      | some A =>
          componentGen p F n f + A.1 • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := rfl

/-- Canonical irreducible additive cyclic subcode of `N_f` generated over `(ZMod p)[X]`
by `canonicalIrredGenElem p F ω n f idx`. -/
noncomputable def canonicalIrredSubcode (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) (n : ℕ) (f : (ZMod p)[X])
    (idx : IrredSubcodeIndex p f) : Submodule (ZMod p)[X] (PolyQuot F n) :=
  fpSpan (canonicalIrredGenElem p F ω n f idx)

theorem canonicalIrredSubcode_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) (n : ℕ) (f : (ZMod p)[X])
    (idx : IrredSubcodeIndex p f) :
    canonicalIrredSubcode p F ω n f idx =
      fpSpan (canonicalIrredGenElem p F ω n f idx) := rfl

theorem canonicalIrredGenElem_mem {p n : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) (f : (ZMod p)[X]) (idx : IrredSubcodeIndex p f) :
    canonicalIrredGenElem p F ω n f idx ∈ componentSubmodule p F n f := by
  have hu := componentGen_mem_componentSubmodule F n f
  have hwu := smul_mem_componentSubmodule_of_field f ω hu
  cases idx with
  | none => exact hwu
  | some A => exact add_mem hu ((componentSubmodule p F n f).smul_mem A.1 hwu)

theorem canonicalIrredGenElem_ne_zero {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) (idx : IrredSubcodeIndex p f) :
    canonicalIrredGenElem p F ω n f idx ≠ 0 := by
  have hu0 := componentGen_ne_zero hcop F hf
  have hdisj := disjoint_fpSpan_componentGen (ω := ω) hcop hf
  cases idx with
  | none => exact omega_mul_ne_zero_of_ne_zero (p := p) (ω := ω) hu0
  | some A =>
    intro h0
    have heq : componentGen p F n f =
        (-A.1) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
    have hmem : componentGen p F n f ∈
        fpSpan (p := p) (componentGen p F n f) ⊓
          fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) :=
      ⟨mem_fpSpan_iff.mpr ⟨1, one_smul _ _⟩, mem_fpSpan_iff.mpr ⟨-A.1, heq.symm⟩⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    exact hu0 hmem

/-- **Lemma 3.4(4)**: The `p ^ deg f + 1` canonical subcodes
`canonicalIrredSubcode p F ω n f idx` are pairwise distinct, proper, nonzero subcodes of
`N_f` and exhaust all irreducible additive cyclic subcodes of `N_f`. -/
theorem canonicalIrredSubcode_lt_and_ne_bot {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) (idx : IrredSubcodeIndex p f) :
    canonicalIrredSubcode p F ω n f idx < componentSubmodule p F n f ∧
      canonicalIrredSubcode p F ω n f idx ≠ ⊥ := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  have hmem := canonicalIrredGenElem_mem (n := n) (ω := ω) F f idx
  have hne0 := canonicalIrredGenElem_ne_zero (ω := ω) hcop hf idx
  have hle : canonicalIrredSubcode p F ω n f idx ≤ componentSubmodule p F n f := by
    intro y hy; rcases mem_fpSpan_iff.mp hy with ⟨Q, rfl⟩
    exact (componentSubmodule p F n f).smul_mem Q hmem
  have hne_bot : canonicalIrredSubcode p F ω n f idx ≠ ⊥ := by
    intro hbot
    have : canonicalIrredGenElem p F ω n f idx ∈
        (⊥ : Submodule (ZMod p)[X] (PolyQuot F n)) := by
      rw [← hbot]; exact mem_fpSpan_iff.mpr ⟨1, one_smul _ _⟩
    exact hne0 this
  refine ⟨lt_of_le_of_ne hle fun heq ↦ ?_, hne_bot⟩
  have hfin1 := finrank_fpSpan_eq_natDegree p hcop hf hmem hne0
  have hfin2 := finrank_componentSubmodule (ω := ω) hcop hf
  have hdeg_pos := natDegree_pos_of_mem_irredFactors hf
  have hfin_eq : Module.finrank (ZMod p)
      (submoduleToZModSubmodule (canonicalIrredSubcode p F ω n f idx)) =
      Module.finrank (ZMod p) (submoduleToZModSubmodule (componentSubmodule p F n f)) := by
    rw [heq]
  change Module.finrank (ZMod p)
    (submoduleToZModSubmodule (fpSpan (p := p) (canonicalIrredGenElem p F ω n f idx))) =
    Module.finrank (ZMod p) (submoduleToZModSubmodule (componentSubmodule p F n f)) at hfin_eq
  omega

theorem canonicalIrredSubcode_injective {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    Function.Injective (canonicalIrredSubcode p F ω n f) := by
  intro i j hij
  have hdisj := disjoint_iff.mp (disjoint_fpSpan_componentGen (ω := ω) hcop hf)
  have hu0 := componentGen_ne_zero hcop F hf
  have hwu0 := canonicalIrredGenElem_ne_zero (ω := ω) hcop hf none
  have hfu : f • componentGen p F n f = 0 :=
    (mem_componentSubmodule_iff_smul_eq_zero hcop hf _).mp
      (componentGen_mem_componentSubmodule F n f)
  have hfwu : f • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) = 0 := by
    rw [zmodPoly_smul_def, ← mul_assoc, mul_comm (mkPolyQuot n (f.map _)), mul_assoc,
      ← zmodPoly_smul_def, hfu, mul_zero]
  have hdvd_of_smul_u : ∀ Q : (ZMod p)[X], Q • componentGen p F n f = 0 → f ∣ Q := by
    intro Q hQ0
    by_contra hndvd
    rcases ((irreducible_of_mem_irredFactors hf).coprime_iff_not_dvd.mpr hndvd).symm with
      ⟨U, V, hUV⟩
    apply hu0
    calc
      componentGen p F n f = (U * Q + V * f) • componentGen p F n f := by rw [hUV, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, hQ0, mul_smul, hfu, smul_zero, smul_zero, add_zero]
  have hdvd_of_smul_wu : ∀ Q : (ZMod p)[X],
      Q • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) = 0 → f ∣ Q := by
    intro Q hQ0
    by_contra hndvd
    rcases ((irreducible_of_mem_irredFactors hf).coprime_iff_not_dvd.mpr hndvd).symm with
      ⟨U, V, hUV⟩
    apply hwu0
    calc
      mkPolyQuot n (Polynomial.C ω) * componentGen p F n f
          = (U * Q + V * f) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
              rw [hUV, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, hQ0, mul_smul, hfwu, smul_zero, smul_zero, add_zero]
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some B =>
      exfalso
      have hmem : canonicalIrredGenElem p F ω n f none ∈
          canonicalIrredSubcode p F ω n f (some B) := by
        rw [← hij]; exact mem_fpSpan_iff.mpr ⟨1, one_smul _ _⟩
      rcases mem_fpSpan_iff.mp hmem with ⟨Q, hQ⟩
      dsimp only [canonicalIrredGenElem] at hQ
      rw [smul_add, ← mul_smul] at hQ
      have hsplit : Q • componentGen p F n f =
          (1 - Q * B.1) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
        rw [sub_smul, one_smul]
        exact eq_sub_of_add_eq hQ
      have hbot : Q • componentGen p F n f ∈
          fpSpan (p := p) (componentGen p F n f) ⊓
            fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) :=
        ⟨mem_fpSpan_iff.mpr ⟨Q, rfl⟩, mem_fpSpan_iff.mpr ⟨1 - Q * B.1, hsplit.symm⟩⟩
      rw [hdisj, Submodule.mem_bot] at hbot
      have hdvdQ := hdvd_of_smul_u Q hbot
      have hdvd1 : f ∣ 1 - Q * B.1 := hdvd_of_smul_wu _ (hsplit.symm.trans hbot)
      have hdvd_one : f ∣ 1 := by
        have := dvd_add hdvd1 (dvd_mul_of_dvd_left hdvdQ B.1)
        simpa using this
      exact (irreducible_of_mem_irredFactors hf).not_isUnit (isUnit_of_dvd_one hdvd_one)
  | some A =>
    cases j with
    | none =>
      exfalso
      have hmem : canonicalIrredGenElem p F ω n f none ∈
          canonicalIrredSubcode p F ω n f (some A) := by
        rw [hij]; exact mem_fpSpan_iff.mpr ⟨1, one_smul _ _⟩
      rcases mem_fpSpan_iff.mp hmem with ⟨Q, hQ⟩
      dsimp only [canonicalIrredGenElem] at hQ
      rw [smul_add, ← mul_smul] at hQ
      have hsplit : Q • componentGen p F n f =
          (1 - Q * A.1) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
        rw [sub_smul, one_smul]
        exact eq_sub_of_add_eq hQ
      have hbot : Q • componentGen p F n f ∈
          fpSpan (p := p) (componentGen p F n f) ⊓
            fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) :=
        ⟨mem_fpSpan_iff.mpr ⟨Q, rfl⟩, mem_fpSpan_iff.mpr ⟨1 - Q * A.1, hsplit.symm⟩⟩
      rw [hdisj, Submodule.mem_bot] at hbot
      have hdvdQ := hdvd_of_smul_u Q hbot
      have hdvd1 : f ∣ 1 - Q * A.1 := hdvd_of_smul_wu _ (hsplit.symm.trans hbot)
      have hdvd_one : f ∣ 1 := by
        have := dvd_add hdvd1 (dvd_mul_of_dvd_left hdvdQ A.1)
        simpa using this
      exact (irreducible_of_mem_irredFactors hf).not_isUnit (isUnit_of_dvd_one hdvd_one)
    | some B =>
      congr 1
      apply Subtype.ext
      have hmem : canonicalIrredGenElem p F ω n f (some A) ∈
          canonicalIrredSubcode p F ω n f (some B) := by
        rw [← hij]; exact mem_fpSpan_iff.mpr ⟨1, one_smul _ _⟩
      rcases mem_fpSpan_iff.mp hmem with ⟨Q, hQ⟩
      dsimp only [canonicalIrredGenElem] at hQ
      rw [smul_add, ← mul_smul] at hQ
      have hsplit : (1 - Q) • componentGen p F n f =
          (Q * B.1 - A.1) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
        rw [sub_smul, one_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
        calc
          componentGen p F n f + A.1 • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f)
              = Q • componentGen p F n f +
                  (Q * B.1) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := hQ.symm
          _ = (Q * B.1) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) +
                Q • componentGen p F n f := add_comm _ _
      have hbot : (1 - Q) • componentGen p F n f ∈
          fpSpan (p := p) (componentGen p F n f) ⊓
            fpSpan (p := p) (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) :=
        ⟨mem_fpSpan_iff.mpr ⟨1 - Q, rfl⟩, mem_fpSpan_iff.mpr ⟨Q * B.1 - A.1, hsplit.symm⟩⟩
      rw [hdisj, Submodule.mem_bot] at hbot
      have hdvd1Q : f ∣ 1 - Q := hdvd_of_smul_u _ hbot
      have hdvdQB : f ∣ Q * B.1 - A.1 := hdvd_of_smul_wu _ (hsplit.symm.trans hbot)
      have hdvdBA : f ∣ B.1 - A.1 := by
        have h1 : f ∣ (1 - Q) * B.1 + (Q * B.1 - A.1) :=
          dvd_add (dvd_mul_of_dvd_left hdvd1Q B.1) hdvdQB
        have heq : (1 - Q) * B.1 + (Q * B.1 - A.1) = B.1 - A.1 := by ring
        rwa [heq] at h1
      by_contra hne
      have hBA0 : B.1 - A.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hdeg := Polynomial.natDegree_le_of_dvd hdvdBA hBA0
      have hdeg_lt : (B.1 - A.1).natDegree < f.natDegree :=
        (Polynomial.natDegree_sub_le B.1 A.1).trans_lt (max_lt B.2 A.2)
      omega

theorem exists_canonicalIrredSubcode_eq {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    {C : Submodule (ZMod p)[X] (PolyQuot F n)}
    (hC_lt : C < componentSubmodule p F n f) (hC_ne : C ≠ ⊥) :
    ∃ idx : IrredSubcodeIndex p f, C = canonicalIrredSubcode p F ω n f idx := by
  have hex_r : ∃ r ∈ C, r ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hC_ne
    rw [eq_bot_iff]
    intro x hx
    exact hall x hx
  obtain ⟨r, hrC, hr0⟩ := hex_r
  have hrN : r ∈ componentSubmodule p F n f := hC_lt.le hrC
  rw [componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hf] at hrN
  rcases Submodule.mem_sup.mp hrN with ⟨_, hxA, _, hxB, hr_eq⟩
  rcases mem_fpSpan_iff.mp hxA with ⟨A₀, rfl⟩
  rcases mem_fpSpan_iff.mp hxB with ⟨B₀, rfl⟩
  have hfu : f • componentGen p F n f = 0 :=
    (mem_componentSubmodule_iff_smul_eq_zero hcop hf _).mp
      (componentGen_mem_componentSubmodule F n f)
  by_cases hdvdA : f ∣ A₀
  · refine ⟨none, ?_⟩
    rcases hdvdA with ⟨U, rfl⟩
    have hr_simp : r = B₀ • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
      rw [← hr_eq, mul_comm, mul_smul, hfu, smul_zero, zero_add]
    have hr_mem_none : r ∈ canonicalIrredSubcode p F ω n f none :=
      mem_fpSpan_iff.mpr ⟨B₀, hr_simp.symm⟩
    have hnone_lt := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf none).1
    have h1 := (eq_fpSpan_and_finrank_of_lt_componentSubmodule (ω := ω) hcop hf hC_lt hrC hr0).1
    have h2 := (eq_fpSpan_and_finrank_of_lt_componentSubmodule (ω := ω) hcop hf
      hnone_lt hr_mem_none hr0).1
    exact h1.trans h2.symm
  · rcases ((irreducible_of_mem_irredFactors hf).coprime_iff_not_dvd.mpr hdvdA).symm with
      ⟨U, V, hUV⟩
    have hm := monic_of_mem_irredFactors hf
    let A : (ZMod p)[X] := (U * B₀) %ₘ f
    have hA_deg : A.natDegree < f.natDegree := by
      by_cases hA0 : A = 0
      · rw [hA0, Polynomial.natDegree_zero]; exact natDegree_pos_of_mem_irredFactors hf
      · exact Polynomial.natDegree_lt_natDegree hA0 (Polynomial.degree_modByMonic_lt (U * B₀) hm)
    refine ⟨some ⟨A, hA_deg⟩, ?_⟩
    have hfwu : f • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) = 0 := by
      rw [zmodPoly_smul_def, ← mul_assoc, mul_comm (mkPolyQuot n (f.map _)), mul_assoc,
        ← zmodPoly_smul_def, hfu, mul_zero]
    have hUr : U • r = canonicalIrredGenElem p F ω n f (some ⟨A, hA_deg⟩) := by
      have hmod := Polynomial.modByMonic_add_div (U * B₀) f
      have hUB : (U * B₀) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) =
          A • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
        calc
          (U * B₀) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f)
              = (A + f * ((U * B₀) /ₘ f)) •
                  (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
                  conv_lhs => rw [← hmod]
          _ = A • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
                  rw [add_smul, mul_comm f, mul_smul, hfwu, smul_zero, add_zero]
      calc
        U • r = (U * A₀) • componentGen p F n f +
            (U * B₀) • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
            rw [← hr_eq, smul_add, mul_smul, mul_smul]
        _ = (U * A₀ + V * f) • componentGen p F n f +
            A • (mkPolyQuot n (Polynomial.C ω) * componentGen p F n f) := by
            rw [hUB, add_smul (U * A₀) (V * f), mul_smul V f, hfu, smul_zero, add_zero]
        _ = canonicalIrredGenElem p F ω n f (some ⟨A, hA_deg⟩) := by
            rw [hUV, one_smul]; rfl
    have hgen_mem : canonicalIrredGenElem p F ω n f (some ⟨A, hA_deg⟩) ∈ C :=
      hUr ▸ C.smul_mem U hrC
    have hgen_ne0 := canonicalIrredGenElem_ne_zero (ω := ω) hcop hf (some ⟨A, hA_deg⟩)
    exact (eq_fpSpan_and_finrank_of_lt_componentSubmodule (ω := ω) hcop hf hC_lt
      hgen_mem hgen_ne0).1

end IrredComponentLemmas

end Papers.arxiv_2301_00753
