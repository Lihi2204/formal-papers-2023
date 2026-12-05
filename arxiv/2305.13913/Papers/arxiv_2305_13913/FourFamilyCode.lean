module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Hongwei Liu, Sihem Mesnager,
   "Constructions of Constant Dimension Subspace Codes", arXiv:2305.13913 (v1),
   https://arxiv.org/abs/2305.13913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13913.FieldTowerBasis
public import Papers.arxiv_2305_13913.SidonSpace

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Four-Family Constant-Dimension Subspace Codes of Size $q^{2k} \frac{q^n - 1}{q - 1}$

This module formalizes Lemma 3.6, Theorem 3.7, and
Example 3.8 of Li, Liu, and Mesnager (`arXiv:2305.13913v1`), building
directly on `SidonSpace` and `FieldTowerBasis` under standard Lean axioms:

1. **Four families of $k$-dimensional subspaces**:
   for a tower $F \subseteq E \subseteq K$ of finite fields with $|F| = q$, $[E : F] = k \ge 2$,
   $[K : E] = r > 4$, and $\gamma \in K$ with $1, \gamma, \dots, \gamma^{r-1}$ $E$-linearly
   independent, we define:
   - `fourFamSubspace1 E γ τ δ` for $(\tau, \delta) \in E^\times \times E^\times$
     ($(q^k - 1)^2$ subspaces),
   - `fourFamSubspace2 E γ τ'` for $\tau' \in E^\times$ ($q^k - 1$ subspaces),
   - `fourFamSubspace3 E γ τ''` for $\tau'' \in E^\times$ ($q^k - 1$ subspaces),
   - `fourFamSubspace4 E γ` ($1$ subspace),
   and prove that all $q^{2k}$ subspaces have $F$-dimension $k$ and are pairwise distinct.
2. **Lemma 3.6**:
   `fourFamSubspace1_prod_rel` and `lemma3_6`, proving that the $(q^k - 1)^2$ orbits of the first
   family form a cyclic constant-dimension $k$ subspace code of cardinality
   $(q^k - 1)^2 \frac{q^n - 1}{q - 1}$ and minimum subspace distance $2k - 2$.
3. **Theorem 3.7 and Example 3.8**:
   `theorem3_7`, `exists_theorem3_7_code`, `theorem3_7_le_maxCodeCard`, and `example3_8`,
   showing that all four families are Sidon spaces with pairwise cross-intersections of
   $F$-dimension at most $1$ across all $10$ unordered family pairs, yielding a cyclic
   constant-dimension $k$ subspace code of cardinality $q^{2k} \frac{q^n - 1}{q - 1}$ and minimum
   subspace distance $2k - 2$, instantiated at $p = 2, m = 4, k = 14, r = 5$ ($n = 70$,
   size $2^{112}(2^{280} - 1)/15$).

## Main declarations

* `Papers.arxiv_2305_13913.fourFamSubspace1`,
  `Papers.arxiv_2305_13913.fourFamSubspace2`,
  `Papers.arxiv_2305_13913.fourFamSubspace3`,
  `Papers.arxiv_2305_13913.fourFamSubspace4`,
  `Papers.arxiv_2305_13913.fourFamSubspace`,
  `Papers.arxiv_2305_13913.fourFamSubspace_injective`:
  the four families of $k$-dimensional subspaces and pairwise distinctness of all $q^{2k}$ spaces.
* `Papers.arxiv_2305_13913.fourFamSubspace1_prod_rel`,
  `Papers.arxiv_2305_13913.lemma3_6`:
  Lemma 3.6.
* `Papers.arxiv_2305_13913.theorem3_7`,
  `Papers.arxiv_2305_13913.exists_theorem3_7_code`,
  `Papers.arxiv_2305_13913.theorem3_7_le_maxCodeCard`:
  Theorem 3.7 and extremal cardinality lower bound.
* `Papers.arxiv_2305_13913.example3_8`,
  `Papers.arxiv_2305_13913.example3_8_le_maxCodeCard`:
  Example 3.8.

## Source correspondence

* `main.tex` (`arXiv:2305.13913v1`):
  * `\label{lem3.6}`: `fourFamSubspace1`, `fourFamSubspace1_prod_rel`, `lemma3_6`.
  * `\label{thm3.7}`: `fourFamSubspace2`, `fourFamSubspace3`, `fourFamSubspace4`,
    `fourFamSubspace`, `fourFamCode`, `theorem3_7`, `exists_theorem3_7_code`,
    `theorem3_7_le_maxCodeCard`.
  * `\label{exam3.8}`: `example3_8`, `example3_8_le_maxCodeCard`.

## Formalization Notes

* In `\label{thm3.7}` (`main.tex`, lines 391–403), the second and third families require coupling
  $\delta'_j = \tau'_j$ and $\delta''_l = \tau''_l$, and the fourth family $U$ is the subspace
  $\{u + u^q \gamma + u^q \gamma^2 \mid u \in \mathbb{F}_{q^k}\}$ (see
  `README.md#formalization-notes` §3).
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

section FrobeniusLinearMaps

/-- The $|F|$-power Frobenius map $u \mapsto u^{|F|}$ as an $F$-linear endomorphism of $E$. -/
noncomputable def frobMap (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E] :
    E →ₗ[F] E :=
  let _ := Fintype.ofFinite F
  (FiniteField.frobeniusAlgHom F E).toLinearMap

/-- Evaluation of `frobMap F E` as `u ^ Nat.card F`. -/
@[simp]
lemma frobMap_apply {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] (u : E) :
    frobMap F E u = u ^ Nat.card F := by
  let _ := Fintype.ofFinite F
  change (FiniteField.frobeniusAlgHom F E) u = u ^ Nat.card F
  rw [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card]

end FrobeniusLinearMaps

section FourFamilyDefinitions

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The $F$-linear embedding $u \mapsto u + L_1(u)\gamma + L_2(u)\gamma^2$ from $E$ into $K$
associated to two $F$-linear endomorphisms $L_1, L_2 : E \to_F E$. -/
noncomputable def threeTermMap (E : IntermediateField F K) (γ : K)
    (L₁ L₂ : E →ₗ[F] E) : E →ₗ[F] K :=
  (IsScalarTower.toAlgHom F E K).toLinearMap +
    ((LinearMap.mulRight E γ).restrictScalars F).comp
      ((IsScalarTower.toAlgHom F E K).toLinearMap.comp L₁) +
    ((LinearMap.mulRight E (γ ^ 2)).restrictScalars F).comp
      ((IsScalarTower.toAlgHom F E K).toLinearMap.comp L₂)

/-- Evaluation of `threeTermMap`. -/
@[simp]
lemma threeTermMap_apply (E : IntermediateField F K) (γ : K) (L₁ L₂ : E →ₗ[F] E) (u : E) :
    threeTermMap E γ L₁ L₂ u =
      algebraMap E K u + algebraMap E K (L₁ u) * γ + algebraMap E K (L₂ u) * γ ^ 2 := by
  simp [threeTermMap]

/-- **Family 1**: for $(\tau, \delta) \in E^\times \times E^\times$,
$U_{\tau, \delta} = \{u + (u^q + u)\tau\gamma + (u^q + u)\delta\gamma^2 \mid u \in E\}$. -/
noncomputable def fourFamSubspace1 [Finite F] (E : IntermediateField F K) (γ : K)
    (τ δ : Eˣ) : Submodule F K :=
  LinearMap.range (threeTermMap E γ
    ((LinearMap.mulRight F (τ : E)).comp (frobMap F E + LinearMap.id))
    ((LinearMap.mulRight F (δ : E)).comp (frobMap F E + LinearMap.id)))

/-- Membership characterization for `fourFamSubspace1`. -/
@[simp, grind =]
lemma mem_fourFamSubspace1 [Finite F] {E : IntermediateField F K} {γ : K} {τ δ : Eˣ} {x : K} :
    x ∈ fourFamSubspace1 E γ τ δ ↔
      ∃ u : E, algebraMap E K u +
        algebraMap E K ((u ^ Nat.card F + u) * (τ : E)) * γ +
        algebraMap E K ((u ^ Nat.card F + u) * (δ : E)) * γ ^ 2 = x := by
  simp [fourFamSubspace1]

/-- **Family 2**: for $\tau' \in E^\times$,
$V_{\tau'} = \{u + u^q \tau' \gamma + (u^q + u)\tau' \gamma^2 \mid u \in E\}$. -/
noncomputable def fourFamSubspace2 [Finite F] (E : IntermediateField F K) (γ : K)
    (τ' : Eˣ) : Submodule F K :=
  LinearMap.range (threeTermMap E γ
    ((LinearMap.mulRight F (τ' : E)).comp (frobMap F E))
    ((LinearMap.mulRight F (τ' : E)).comp (frobMap F E + LinearMap.id)))

/-- Membership characterization for `fourFamSubspace2`. -/
@[simp, grind =]
lemma mem_fourFamSubspace2 [Finite F] {E : IntermediateField F K} {γ : K} {τ' : Eˣ} {x : K} :
    x ∈ fourFamSubspace2 E γ τ' ↔
      ∃ u : E, algebraMap E K u +
        algebraMap E K (u ^ Nat.card F * (τ' : E)) * γ +
        algebraMap E K ((u ^ Nat.card F + u) * (τ' : E)) * γ ^ 2 = x := by
  simp [fourFamSubspace2]

/-- **Family 3**: for $\tau'' \in E^\times$,
$W_{\tau''} = \{u + (u^q + u)\tau'' \gamma + u^q \tau'' \gamma^2 \mid u \in E\}$. -/
noncomputable def fourFamSubspace3 [Finite F] (E : IntermediateField F K) (γ : K)
    (τ'' : Eˣ) : Submodule F K :=
  LinearMap.range (threeTermMap E γ
    ((LinearMap.mulRight F (τ'' : E)).comp (frobMap F E + LinearMap.id))
    ((LinearMap.mulRight F (τ'' : E)).comp (frobMap F E)))

/-- Membership characterization for `fourFamSubspace3`. -/
@[simp, grind =]
lemma mem_fourFamSubspace3 [Finite F] {E : IntermediateField F K} {γ : K} {τ'' : Eˣ} {x : K} :
    x ∈ fourFamSubspace3 E γ τ'' ↔
      ∃ u : E, algebraMap E K u +
        algebraMap E K ((u ^ Nat.card F + u) * (τ'' : E)) * γ +
        algebraMap E K (u ^ Nat.card F * (τ'' : E)) * γ ^ 2 = x := by
  simp [fourFamSubspace3]

/-- **Family 4**:
$U = \{u + u^q \gamma + u^q \gamma^2 \mid u \in E\}$. -/
noncomputable def fourFamSubspace4 [Finite F] (E : IntermediateField F K) (γ : K) :
    Submodule F K :=
  LinearMap.range (threeTermMap E γ (frobMap F E) (frobMap F E))

/-- Membership characterization for `fourFamSubspace4`. -/
@[simp, grind =]
lemma mem_fourFamSubspace4 [Finite F] {E : IntermediateField F K} {γ : K} {x : K} :
    x ∈ fourFamSubspace4 E γ ↔
      ∃ u : E, algebraMap E K u +
        algebraMap E K (u ^ Nat.card F) * γ +
        algebraMap E K (u ^ Nat.card F) * γ ^ 2 = x := by
  simp [fourFamSubspace4]

/-- Combined indexing of all $q^{2k} = (q^k - 1)^2 + (q^k - 1) + (q^k - 1) + 1$ subspaces across
the four families in Theorem 3.7. -/
noncomputable def fourFamSubspace [Finite F] (E : IntermediateField F K) (γ : K) :
    (Eˣ × Eˣ) ⊕ Eˣ ⊕ Eˣ ⊕ Unit → Submodule F K
  | Sum.inl p => fourFamSubspace1 E γ p.1 p.2
  | Sum.inr (Sum.inl τ') => fourFamSubspace2 E γ τ'
  | Sum.inr (Sum.inr (Sum.inl τ'')) => fourFamSubspace3 E γ τ''
  | Sum.inr (Sum.inr (Sum.inr ())) => fourFamSubspace4 E γ

/-- The cyclic subspace code $\mathcal{C}_1$ of Lemma 3.6. -/
noncomputable def fourFamCode1 [Finite F] (E : IntermediateField F K) (γ : K) :
    Set (Submodule F K) :=
  ⋃ p : Eˣ × Eˣ, cyclicOrbit F K (fourFamSubspace1 E γ p.1 p.2)

/-- The four-family cyclic subspace code $\mathcal{C}$ of Theorem 3.7. -/
noncomputable def fourFamCode [Finite F] (E : IntermediateField F K) (γ : K) :
    Set (Submodule F K) :=
  ⋃ i, cyclicOrbit F K (fourFamSubspace E γ i)

end FourFamilyDefinitions

section DimensionsAndDistinctness

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

/-- When $[E : F] \ge 2$, there exists $u \in E$ such that $u^q + u \neq 0$ (in every
characteristic, including characteristic $2$). -/
theorem exists_frobenius_add_ne_zero {E : Type*} [Field E] [Finite E] [Algebra F E]
    (hk : 2 ≤ Module.finrank F E) :
    ∃ u : E, u ^ Nat.card F + u ≠ 0 := by
  by_cases htwo : (1 : E) + 1 = 0
  · obtain ⟨u, _, hu_ne⟩ := exists_pow_natCard_ne (F := F) (E := E) hk
    refine ⟨u, fun hsum ↦ hu_ne ?_⟩
    have hneg : -u = u := (eq_neg_of_add_eq_zero_left (by
      calc u + u = ((1 : E) + 1) * u := by ring
        _ = 0 := by rw [htwo, zero_mul])).symm
    rw [eq_neg_of_add_eq_zero_left hsum, hneg]
  · refine ⟨1, ?_⟩
    simpa [one_pow] using htwo

omit [Finite F] in
private lemma threeTermMap_injective {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (L₁ L₂ : E →ₗ[F] E) :
    Function.Injective (threeTermMap E γ L₁ L₂) := by
  intro u v huv
  simp only [threeTermMap_apply] at huv
  have h5 : algebraMap E K u + algebraMap E K (L₁ u) * γ + algebraMap E K (L₂ u) * γ ^ 2 +
      algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
    algebraMap E K v + algebraMap E K (L₁ v) * γ + algebraMap E K (L₂ v) * γ ^ 2 +
      algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
    simp only [map_zero, zero_mul, add_zero]
    exact huv
  exact (eq_of_linear_five_consecutive_powers_eq hlin hr h5).1

omit [Finite F] in
private lemma finrank_range_threeTermMap {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (L₁ L₂ : E →ₗ[F] E) :
    Module.finrank F ↥(LinearMap.range (threeTermMap E γ L₁ L₂)) = Module.finrank F E :=
  LinearMap.finrank_range_of_inj (threeTermMap_injective hlin hr L₁ L₂)

/-- Each subspace in Family 1 has $F$-dimension $[E : F] = k$. -/
theorem finrank_fourFamSubspace1 {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) (τ δ : Eˣ) :
    Module.finrank F ↥(fourFamSubspace1 E γ τ δ) = Module.finrank F E :=
  finrank_range_threeTermMap hlin hr _ _

/-- Each subspace in Family 2 has $F$-dimension $[E : F] = k$. -/
theorem finrank_fourFamSubspace2 {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) (τ' : Eˣ) :
    Module.finrank F ↥(fourFamSubspace2 E γ τ') = Module.finrank F E :=
  finrank_range_threeTermMap hlin hr _ _

/-- Each subspace in Family 3 has $F$-dimension $[E : F] = k$. -/
theorem finrank_fourFamSubspace3 {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) (τ'' : Eˣ) :
    Module.finrank F ↥(fourFamSubspace3 E γ τ'') = Module.finrank F E :=
  finrank_range_threeTermMap hlin hr _ _

/-- The subspace in Family 4 has $F$-dimension $[E : F] = k$. -/
theorem finrank_fourFamSubspace4 {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) :
    Module.finrank F ↥(fourFamSubspace4 E γ) = Module.finrank F E :=
  finrank_range_threeTermMap hlin hr _ _

/-- Each of the $q^{2k}$ subspaces in `fourFamSubspace` has $F$-dimension $[E : F] = k$. -/
theorem finrank_fourFamSubspace {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (i : (Eˣ × Eˣ) ⊕ Eˣ ⊕ Eˣ ⊕ Unit) :
    Module.finrank F ↥(fourFamSubspace E γ i) = Module.finrank F E := by
  rcases i with ⟨τ, δ⟩ | τ' | τ'' | ⟨⟩
  · exact finrank_fourFamSubspace1 hlin hr τ δ
  · exact finrank_fourFamSubspace2 hlin hr τ'
  · exact finrank_fourFamSubspace3 hlin hr τ''
  · exact finrank_fourFamSubspace4 hlin hr

omit [Finite F] in
private lemma eq_coeffs_of_threeTerm_eq {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {a₀ a₁ a₂ b₀ b₁ b₂ : E}
    (h : algebraMap E K a₀ + algebraMap E K a₁ * γ + algebraMap E K a₂ * γ ^ 2 =
      algebraMap E K b₀ + algebraMap E K b₁ * γ + algebraMap E K b₂ * γ ^ 2) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have h5 : algebraMap E K a₀ + algebraMap E K a₁ * γ + algebraMap E K a₂ * γ ^ 2 +
      algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 =
    algebraMap E K b₀ + algebraMap E K b₁ * γ + algebraMap E K b₂ * γ ^ 2 +
      algebraMap E K 0 * γ ^ 3 + algebraMap E K 0 * γ ^ 4 := by
    simp only [map_zero, zero_mul, add_zero]
    exact h
  obtain ⟨h0, h1, h2, _, _⟩ := eq_of_linear_five_consecutive_powers_eq hlin hr h5
  exact ⟨h0, h1, h2⟩

/-- Subspaces in Family 1 are uniquely determined by $(\tau, \delta) \in E^\times \times E^\times$.
-/
theorem fourFamSubspace1_inj [Finite K] {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hk : 2 ≤ Module.finrank F E)
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {τ₁ δ₁ τ₂ δ₂ : Eˣ}
    (h : fourFamSubspace1 E γ τ₁ δ₁ = fourFamSubspace1 E γ τ₂ δ₂) :
    τ₁ = τ₂ ∧ δ₁ = δ₂ := by
  have _ : Finite E := Subtype.finite
  obtain ⟨u, hu⟩ := exists_frobenius_add_ne_zero (F := F) (E := E) hk
  have hx : algebraMap E K u +
      algebraMap E K ((u ^ Nat.card F + u) * (τ₁ : E)) * γ +
      algebraMap E K ((u ^ Nat.card F + u) * (δ₁ : E)) * γ ^ 2 ∈
      fourFamSubspace1 E γ τ₂ δ₂ := by
    rw [← h]
    exact mem_fourFamSubspace1.mpr ⟨u, rfl⟩
  rcases mem_fourFamSubspace1.mp hx with ⟨v, hv⟩
  obtain ⟨hv_eq, h1, h2⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
  subst hv_eq
  exact ⟨Units.ext (mul_left_cancel₀ hu h1), Units.ext (mul_left_cancel₀ hu h2)⟩

/-- Subspaces in Family 2 are uniquely determined by $\tau' \in E^\times$. -/
theorem fourFamSubspace2_inj {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {τ'₁ τ'₂ : Eˣ} (h : fourFamSubspace2 E γ τ'₁ = fourFamSubspace2 E γ τ'₂) :
    τ'₁ = τ'₂ := by
  have hx : algebraMap E K 1 +
      algebraMap E K ((1 : E) ^ Nat.card F * (τ'₁ : E)) * γ +
      algebraMap E K (((1 : E) ^ Nat.card F + 1) * (τ'₁ : E)) * γ ^ 2 ∈
      fourFamSubspace2 E γ τ'₂ := by
    rw [← h]
    exact mem_fourFamSubspace2.mpr ⟨1, rfl⟩
  rcases mem_fourFamSubspace2.mp hx with ⟨v, hv⟩
  obtain ⟨hv_eq, h1, _⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
  subst hv_eq
  apply Units.ext
  simpa [one_pow] using h1

/-- Subspaces in Family 3 are uniquely determined by $\tau'' \in E^\times$. -/
theorem fourFamSubspace3_inj {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {τ''₁ τ''₂ : Eˣ} (h : fourFamSubspace3 E γ τ''₁ = fourFamSubspace3 E γ τ''₂) :
    τ''₁ = τ''₂ := by
  have hx : algebraMap E K 1 +
      algebraMap E K (((1 : E) ^ Nat.card F + 1) * (τ''₁ : E)) * γ +
      algebraMap E K ((1 : E) ^ Nat.card F * (τ''₁ : E)) * γ ^ 2 ∈
      fourFamSubspace3 E γ τ''₂ := by
    rw [← h]
    exact mem_fourFamSubspace3.mpr ⟨1, rfl⟩
  rcases mem_fourFamSubspace3.mp hx with ⟨v, hv⟩
  obtain ⟨hv_eq, _, h2⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
  subst hv_eq
  apply Units.ext
  simpa [one_pow] using h2

private lemma fourFamSubspace1_ne_fourFamSubspace2 [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hk : 2 ≤ Module.finrank F E)
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (τ δ τ' : Eˣ) :
    fourFamSubspace1 E γ τ δ ≠ fourFamSubspace2 E γ τ' := by
  have _ : Finite E := Subtype.finite
  intro h
  have h1 : ∀ u : E, (u ^ Nat.card F + u) * (τ : E) = u ^ Nat.card F * (τ' : E) := by
    intro u
    have hx : algebraMap E K u +
        algebraMap E K ((u ^ Nat.card F + u) * (τ : E)) * γ +
        algebraMap E K ((u ^ Nat.card F + u) * (δ : E)) * γ ^ 2 ∈
        fourFamSubspace2 E γ τ' := h ▸ mem_fourFamSubspace1.mpr ⟨u, rfl⟩
    rcases mem_fourFamSubspace2.mp hx with ⟨v, hv⟩
    obtain ⟨hv_eq, hγ, _⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
    subst hv_eq
    exact hγ
  have hτ' : (τ' : E) = 2 * (τ : E) := by
    have h1_one := h1 1
    simp only [one_pow] at h1_one
    linear_combination -h1_one
  obtain ⟨u, _, hu_ne⟩ := exists_pow_natCard_ne (F := F) (E := E) hk
  apply hu_ne
  have hu := h1 u
  rw [hτ'] at hu
  have hdiff : (u ^ Nat.card F - u) * (τ : E) = 0 := by linear_combination -hu
  rcases mul_eq_zero.mp hdiff with hsub | hτ0
  · exact sub_eq_zero.mp hsub
  · exact absurd hτ0 (Units.ne_zero τ)

private lemma fourFamSubspace1_ne_fourFamSubspace3 [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hk : 2 ≤ Module.finrank F E)
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (τ δ τ'' : Eˣ) :
    fourFamSubspace1 E γ τ δ ≠ fourFamSubspace3 E γ τ'' := by
  have _ : Finite E := Subtype.finite
  intro h
  have h2 : ∀ u : E, (u ^ Nat.card F + u) * (δ : E) = u ^ Nat.card F * (τ'' : E) := by
    intro u
    have hx : algebraMap E K u +
        algebraMap E K ((u ^ Nat.card F + u) * (τ : E)) * γ +
        algebraMap E K ((u ^ Nat.card F + u) * (δ : E)) * γ ^ 2 ∈
        fourFamSubspace3 E γ τ'' := h ▸ mem_fourFamSubspace1.mpr ⟨u, rfl⟩
    rcases mem_fourFamSubspace3.mp hx with ⟨v, hv⟩
    obtain ⟨hv_eq, _, hγ2⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
    subst hv_eq
    exact hγ2
  have hτ'' : (τ'' : E) = 2 * (δ : E) := by
    have h2_one := h2 1
    simp only [one_pow] at h2_one
    linear_combination -h2_one
  obtain ⟨u, _, hu_ne⟩ := exists_pow_natCard_ne (F := F) (E := E) hk
  apply hu_ne
  have hu := h2 u
  rw [hτ''] at hu
  have hdiff : (u ^ Nat.card F - u) * (δ : E) = 0 := by linear_combination -hu
  rcases mul_eq_zero.mp hdiff with hsub | hδ0
  · exact sub_eq_zero.mp hsub
  · exact absurd hδ0 (Units.ne_zero δ)

private lemma fourFamSubspace1_ne_fourFamSubspace4 [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hk : 2 ≤ Module.finrank F E)
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (τ δ : Eˣ) :
    fourFamSubspace1 E γ τ δ ≠ fourFamSubspace4 E γ := by
  have _ : Finite E := Subtype.finite
  intro h
  have h1 : ∀ u : E, (u ^ Nat.card F + u) * (τ : E) = u ^ Nat.card F := by
    intro u
    have hx : algebraMap E K u +
        algebraMap E K ((u ^ Nat.card F + u) * (τ : E)) * γ +
        algebraMap E K ((u ^ Nat.card F + u) * (δ : E)) * γ ^ 2 ∈
        fourFamSubspace4 E γ := h ▸ mem_fourFamSubspace1.mpr ⟨u, rfl⟩
    rcases mem_fourFamSubspace4.mp hx with ⟨v, hv⟩
    obtain ⟨hv_eq, hγ, _⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
    subst hv_eq
    exact hγ
  have hτ : 2 * (τ : E) = 1 := by
    have h1_one := h1 1
    simp only [one_pow] at h1_one
    linear_combination h1_one
  obtain ⟨u, _, hu_ne⟩ := exists_pow_natCard_ne (F := F) (E := E) hk
  apply hu_ne
  have hu := h1 u
  have hdiff : (u ^ Nat.card F - u) * (τ : E) = 0 := by
    calc (u ^ Nat.card F - u) * (τ : E)
        = (2 * (τ : E)) * u ^ Nat.card F - (u ^ Nat.card F + u) * (τ : E) := by ring
      _ = 1 * u ^ Nat.card F - u ^ Nat.card F := by rw [hτ, hu]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hdiff with hsub | hτ0
  · exact sub_eq_zero.mp hsub
  · exact absurd hτ0 (Units.ne_zero τ)

private lemma fourFamSubspace2_ne_fourFamSubspace3 [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hk : 2 ≤ Module.finrank F E)
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (τ' τ'' : Eˣ) :
    fourFamSubspace2 E γ τ' ≠ fourFamSubspace3 E γ τ'' := by
  have _ : Finite E := Subtype.finite
  intro h
  have hrel : ∀ u : E, u ^ Nat.card F * (τ' : E) = (u ^ Nat.card F + u) * (τ'' : E) ∧
      (u ^ Nat.card F + u) * (τ' : E) = u ^ Nat.card F * (τ'' : E) := by
    intro u
    have hx : algebraMap E K u +
        algebraMap E K (u ^ Nat.card F * (τ' : E)) * γ +
        algebraMap E K ((u ^ Nat.card F + u) * (τ' : E)) * γ ^ 2 ∈
        fourFamSubspace3 E γ τ'' := h ▸ mem_fourFamSubspace2.mpr ⟨u, rfl⟩
    rcases mem_fourFamSubspace3.mp hx with ⟨v, hv⟩
    obtain ⟨hv_eq, hγ, hγ2⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
    subst hv_eq
    exact ⟨hγ, hγ2⟩
  obtain ⟨h1_a, h1_b⟩ := hrel 1
  simp only [one_pow] at h1_a h1_b
  have hthree : (3 : E) * (τ'' : E) = 0 := by linear_combination h1_b - 2 * h1_a
  have hchar3 : (3 : E) = 0 :=
    (mul_eq_zero.mp hthree).resolve_right (Units.ne_zero τ'')
  have hsum_τ : (τ' : E) + (τ'' : E) = 0 := by
    calc (τ' : E) + (τ'' : E) = 1 * (τ' : E) + (τ'' : E) := by ring
      _ = ((1 + 1) * (τ'' : E)) + (τ'' : E) := by rw [h1_a]
      _ = (3 : E) * (τ'' : E) := by ring
      _ = 0 := hthree
  obtain ⟨u, _, hu_ne⟩ := exists_pow_natCard_ne (F := F) (E := E) hk
  apply hu_ne
  obtain ⟨hu_a, _⟩ := hrel u
  have hdiff : (u ^ Nat.card F - u) * (τ'' : E) = 0 := by
    calc (u ^ Nat.card F - u) * (τ'' : E)
        = (3 : E) * (u ^ Nat.card F * (τ'' : E)) - u ^ Nat.card F * ((τ' : E) + (τ'' : E)) -
            ((u ^ Nat.card F + u) * (τ'' : E) - u ^ Nat.card F * (τ' : E)) := by ring
      _ = 0 := by rw [hchar3, hsum_τ, hu_a]; ring
  rcases mul_eq_zero.mp hdiff with hsub | hτ''0
  · exact sub_eq_zero.mp hsub
  · exact absurd hτ''0 (Units.ne_zero τ'')

private lemma fourFamSubspace2_ne_fourFamSubspace4 {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) (τ' : Eˣ) :
    fourFamSubspace2 E γ τ' ≠ fourFamSubspace4 E γ := by
  intro h
  have hx : algebraMap E K 1 +
      algebraMap E K ((1 : E) ^ Nat.card F * (τ' : E)) * γ +
      algebraMap E K (((1 : E) ^ Nat.card F + 1) * (τ' : E)) * γ ^ 2 ∈
      fourFamSubspace4 E γ := h ▸ mem_fourFamSubspace2.mpr ⟨1, rfl⟩
  rcases mem_fourFamSubspace4.mp hx with ⟨v, hv⟩
  obtain ⟨hv_eq, hγ, hγ2⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
  subst hv_eq
  simp only [one_pow] at hγ hγ2
  have hone : (1 : E) = 0 := by linear_combination hγ2 - 2 * hγ
  exact one_ne_zero hone

private lemma fourFamSubspace3_ne_fourFamSubspace4 {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) (τ'' : Eˣ) :
    fourFamSubspace3 E γ τ'' ≠ fourFamSubspace4 E γ := by
  intro h
  have hx : algebraMap E K 1 +
      algebraMap E K (((1 : E) ^ Nat.card F + 1) * (τ'' : E)) * γ +
      algebraMap E K ((1 : E) ^ Nat.card F * (τ'' : E)) * γ ^ 2 ∈
      fourFamSubspace4 E γ := h ▸ mem_fourFamSubspace3.mpr ⟨1, rfl⟩
  rcases mem_fourFamSubspace4.mp hx with ⟨v, hv⟩
  obtain ⟨hv_eq, hγ, hγ2⟩ := eq_coeffs_of_threeTerm_eq hlin hr hv.symm
  subst hv_eq
  simp only [one_pow] at hγ hγ2
  have hone : (1 : E) = 0 := by linear_combination hγ - 2 * hγ2
  exact one_ne_zero hone

/-- All $q^{2k}$ subspaces across and within the four families are pairwise distinct. -/
theorem fourFamSubspace_injective [Finite K] {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hk : 2 ≤ Module.finrank F E)
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) :
    Function.Injective (fourFamSubspace E γ) := by
  intro i j hij
  rcases i with ⟨τ₁, δ₁⟩ | τ'₁ | τ''₁ | ⟨⟩ <;> rcases j with ⟨τ₂, δ₂⟩ | τ'₂ | τ''₂ | ⟨⟩
  · obtain ⟨h1, h2⟩ := fourFamSubspace1_inj hk hlin hr hij
    subst h1
    subst h2
    rfl
  · exact absurd hij (fourFamSubspace1_ne_fourFamSubspace2 hk hlin hr τ₁ δ₁ τ'₂)
  · exact absurd hij (fourFamSubspace1_ne_fourFamSubspace3 hk hlin hr τ₁ δ₁ τ''₂)
  · exact absurd hij (fourFamSubspace1_ne_fourFamSubspace4 hk hlin hr τ₁ δ₁)
  · exact absurd hij.symm (fourFamSubspace1_ne_fourFamSubspace2 hk hlin hr τ₂ δ₂ τ'₁)
  · rw [fourFamSubspace2_inj hlin hr hij]
  · exact absurd hij (fourFamSubspace2_ne_fourFamSubspace3 hk hlin hr τ'₁ τ''₂)
  · exact absurd hij (fourFamSubspace2_ne_fourFamSubspace4 hlin hr τ'₁)
  · exact absurd hij.symm (fourFamSubspace1_ne_fourFamSubspace3 hk hlin hr τ₂ δ₂ τ''₁)
  · exact absurd hij.symm (fourFamSubspace2_ne_fourFamSubspace3 hk hlin hr τ'₂ τ''₁)
  · rw [fourFamSubspace3_inj hlin hr hij]
  · exact absurd hij (fourFamSubspace3_ne_fourFamSubspace4 hlin hr τ''₁)
  · exact absurd hij.symm (fourFamSubspace1_ne_fourFamSubspace4 hk hlin hr τ₂ δ₂)
  · exact absurd hij.symm (fourFamSubspace2_ne_fourFamSubspace4 hlin hr τ'₂)
  · exact absurd hij.symm (fourFamSubspace3_ne_fourFamSubspace4 hlin hr τ''₂)
  · rfl

end DimensionsAndDistinctness

section ProductRelations

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

omit [Finite F] in
private lemma threeTerm_mul_eq (E : IntermediateField F K) (γ : K)
    (a₀ a₁ a₂ b₀ b₁ b₂ : E) :
    (algebraMap E K a₀ + algebraMap E K a₁ * γ + algebraMap E K a₂ * γ ^ 2) *
    (algebraMap E K b₀ + algebraMap E K b₁ * γ + algebraMap E K b₂ * γ ^ 2) =
      algebraMap E K (a₀ * b₀) +
      algebraMap E K (a₀ * b₁ + a₁ * b₀) * γ +
      algebraMap E K (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * γ ^ 2 +
      algebraMap E K (a₁ * b₂ + a₂ * b₁) * γ ^ 3 +
      algebraMap E K (a₂ * b₂) * γ ^ 4 := by
  simp only [map_add, map_mul]
  ring

omit [Finite F] in
private lemma threeTerm_mul_coeffs_eq {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {a₀ a₁ a₂ b₀ b₁ b₂ a₀' a₁' a₂' b₀' b₁' b₂' : E}
    (h : (algebraMap E K a₀ + algebraMap E K a₁ * γ + algebraMap E K a₂ * γ ^ 2) *
         (algebraMap E K b₀ + algebraMap E K b₁ * γ + algebraMap E K b₂ * γ ^ 2) =
         (algebraMap E K a₀' + algebraMap E K a₁' * γ + algebraMap E K a₂' * γ ^ 2) *
         (algebraMap E K b₀' + algebraMap E K b₁' * γ + algebraMap E K b₂' * γ ^ 2)) :
    a₀ * b₀ = a₀' * b₀' ∧
    a₀ * b₁ + a₁ * b₀ = a₀' * b₁' + a₁' * b₀' ∧
    a₀ * b₂ + a₁ * b₁ + a₂ * b₀ = a₀' * b₂' + a₁' * b₁' + a₂' * b₀' ∧
    a₁ * b₂ + a₂ * b₁ = a₁' * b₂' + a₂' * b₁' ∧
    a₂ * b₂ = a₂' * b₂' := by
  rw [threeTerm_mul_eq, threeTerm_mul_eq] at h
  exact eq_of_linear_five_consecutive_powers_eq hlin hr h

private lemma exists_units_smul_of_mul_eq_and_mul_pow_eq {E : Type*} [Field E]
    [Algebra F E] {u v u' v' : E} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu'0 : u' ≠ 0)
    (h0 : u * v = u' * v') (hq : u * v ^ Nat.card F = u' * v' ^ Nat.card F) :
    ∃ r : Fˣ, r • u' = u := by
  let lam : E := u * u'⁻¹
  have hlam0 : lam ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hu'0)
  have hu_lam : u = lam * u' := by
    simp [lam, mul_assoc, inv_mul_cancel₀ hu'0]
  have hv'_lam : v' = lam * v := by
    apply mul_left_cancel₀ hu'0
    calc u' * v' = u * v := h0.symm
      _ = (lam * u') * v := by rw [hu_lam]
      _ = u' * (lam * v) := by ring
  have hvq0 : v ^ Nat.card F ≠ 0 := pow_ne_zero _ hv0
  have hlam_pow : lam ^ Nat.card F = lam := by
    apply mul_left_cancel₀ hu'0
    apply mul_right_cancel₀ hvq0
    calc (u' * lam ^ Nat.card F) * v ^ Nat.card F
        = u' * (lam * v) ^ Nat.card F := by rw [mul_pow]; ring
      _ = u' * v' ^ Nat.card F := by rw [← hv'_lam]
      _ = u * v ^ Nat.card F := hq.symm
      _ = (u' * lam) * v ^ Nat.card F := by rw [hu_lam]; ring
  obtain ⟨c, hc⟩ :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap lam).mp hlam_pow
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [hc.symm] at hlam0
  refine ⟨Units.mk0 c hc0, ?_⟩
  rw [Units.smul_def, Units.val_mk0, Algebra.smul_def, hc, hu_lam]

private lemma sidon_kernel_of_mul_eq_and_frobenius_sum_eq {E : Type*} [Field E]
    [Algebra F E] {u v u' v' : E} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu'0 : u' ≠ 0)
    (h0 : u * v = u' * v')
    (hsum : u ^ Nat.card F * v + u * v ^ Nat.card F =
      u' ^ Nat.card F * v' + u' * v' ^ Nat.card F) :
    (∃ r : Fˣ, r • u' = u) ∨ (∃ s : Fˣ, s • v = u') := by
  let q := Nat.card F
  let lam : E := u * u'⁻¹
  have hlam0 : lam ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hu'0)
  have hu_lam : u = lam * u' := by simp [lam, mul_assoc, inv_mul_cancel₀ hu'0]
  have hv'_lam : v' = lam * v := by
    apply mul_left_cancel₀ hu'0
    calc u' * v' = u * v := h0.symm
      _ = (lam * u') * v := by rw [hu_lam]
      _ = u' * (lam * v) := by ring
  have hu_pow : u ^ q = lam ^ q * u' ^ q := by rw [hu_lam, mul_pow]
  have hv'_pow : v' ^ q = lam ^ q * v ^ q := by rw [hv'_lam, mul_pow]
  have hfac : (lam - lam ^ q) * (u' * v ^ q - u' ^ q * v) = 0 := by
    have hsub : (u ^ q * v + u * v ^ q) - (u' ^ q * v' + u' * v' ^ q) = 0 :=
      sub_eq_zero.mpr hsum
    rw [hu_pow, hv'_pow, hu_lam, hv'_lam] at hsub
    clear_value q lam
    linear_combination hsub
  rcases mul_eq_zero.mp hfac with hlam_eq | hcross_eq
  · left
    have hlam_pow : lam ^ q = lam := (sub_eq_zero.mp hlam_eq).symm
    obtain ⟨c, hc⟩ :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap lam).mp hlam_pow
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp [hc.symm] at hlam0
    refine ⟨Units.mk0 c hc0, ?_⟩
    rw [Units.smul_def, Units.val_mk0, Algebra.smul_def, hc, hu_lam]
  · right
    have hcross : u' * v ^ q = u' ^ q * v := sub_eq_zero.mp hcross_eq
    let mu : E := u' * v⁻¹
    have hmu0 : mu ≠ 0 := mul_ne_zero hu'0 (inv_ne_zero hv0)
    have hu'_mu : u' = mu * v := by simp [mu, mul_assoc, inv_mul_cancel₀ hv0]
    have hvq0 : v ^ q ≠ 0 := pow_ne_zero _ hv0
    have hmu_pow : mu ^ q = mu := by
      apply mul_right_cancel₀ hv0
      apply mul_right_cancel₀ hvq0
      calc (mu ^ q * v) * v ^ q = (mu * v) ^ q * v := by rw [mul_pow]; ring
        _ = u' ^ q * v := by rw [← hu'_mu]
        _ = u' * v ^ q := hcross.symm
        _ = (mu * v) * v ^ q := by rw [hu'_mu]
    obtain ⟨c, hc⟩ :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap mu).mp hmu_pow
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp [hc.symm] at hmu0
    refine ⟨Units.mk0 c hc0, ?_⟩
    rw [Units.smul_def, Units.val_mk0, Algebra.smul_def, hc, hu'_mu]

private lemma isSidonSpace_threeTerm [Finite K] {E : IntermediateField F K} {γ : K}
    (L₁ L₂ : E →ₗ[F] E)
    (hrel : ∀ u v u' v' : E, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 →
      threeTermMap E γ L₁ L₂ u * threeTermMap E γ L₁ L₂ v =
        threeTermMap E γ L₁ L₂ u' * threeTermMap E γ L₁ L₂ v' →
      u * v = u' * v' ∧
        u ^ Nat.card F * v + u * v ^ Nat.card F =
          u' ^ Nat.card F * v' + u' * v' ^ Nat.card F) :
    IsSidonSpace F (LinearMap.range (threeTermMap E γ L₁ L₂)) := by
  have _ : Finite E := Subtype.finite
  rw [isSidonSpace_iff_exists_units_smul]
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ ⟨u', rfl⟩ _ ⟨v', rfl⟩ hu_ne hv_ne hu'_ne hv'_ne hmul
  have hu0 : u ≠ 0 := fun h ↦ hu_ne (by simp [h])
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (by simp [h])
  have hu'0 : u' ≠ 0 := fun h ↦ hu'_ne (by simp [h])
  have hv'0 : v' ≠ 0 := fun h ↦ hv'_ne (by simp [h])
  obtain ⟨h0, hsum⟩ := hrel u v u' v' hu0 hv0 hu'0 hv'0 hmul
  rcases sidon_kernel_of_mul_eq_and_frobenius_sum_eq hu0 hv0 hu'0 h0 hsum with
    ⟨r, hr⟩ | ⟨s, hs⟩
  · left
    have hrv : r • v = v' := by
      apply mul_left_cancel₀ hu'0
      calc u' * (r • v) = (algebraMap F E r * u') * v := by
            rw [Units.smul_def, Algebra.smul_def]; ring
        _ = (r • u') * v := by rw [Units.smul_def, Algebra.smul_def]
        _ = u * v := by rw [hr]
        _ = u' * v' := h0
    refine ⟨⟨r⁻¹, ?_⟩, ⟨r, ?_⟩⟩
    · rw [Units.smul_def, ← map_smul, ← Units.smul_def, ← hr, inv_smul_smul]
    · rw [Units.smul_def, ← map_smul, ← Units.smul_def, hrv]
  · right
    have hsu : s⁻¹ • u = v' := by
      apply mul_left_cancel₀ hu'0
      calc u' * (s⁻¹ • u) = (s • v) * (s⁻¹ • u) := by rw [hs]
        _ = (algebraMap F E (s : F) * algebraMap F E ((s⁻¹ : Fˣ) : F)) * (u * v) := by
          rw [Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
        _ = 1 * (u * v) := by rw [← map_mul, Units.mul_inv, map_one]
        _ = u' * v' := by rw [one_mul, h0]
    refine ⟨⟨s⁻¹, ?_⟩, ⟨s, ?_⟩⟩
    · rw [Units.smul_def, ← map_smul, ← Units.smul_def, hsu]
    · rw [Units.smul_def, ← map_smul, ← Units.smul_def, hs]

private lemma finrank_inf_cyclicShift_threeTerm_le_one [Finite K] {E : IntermediateField F K}
    {γ : K} (L₁₁ L₁₂ L₂₁ L₂₂ : E →ₗ[F] E)
    (hrel : ∀ u v u' v' : E, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 →
      threeTermMap E γ L₁₁ L₁₂ u * threeTermMap E γ L₂₁ L₂₂ v =
        threeTermMap E γ L₁₁ L₁₂ u' * threeTermMap E γ L₂₁ L₂₂ v' →
      u * v = u' * v' ∧ u * v ^ Nat.card F = u' * v' ^ Nat.card F) :
    ∀ α : Kˣ, Module.finrank F ↥(LinearMap.range (threeTermMap E γ L₁₁ L₁₂) ⊓
      cyclicShift (α : K) (LinearMap.range (threeTermMap E γ L₂₁ L₂₂))) ≤ 1 := by
  have _ : Finite E := Subtype.finite
  rw [finrank_inf_cyclicShift_le_one_iff]
  rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ _ ⟨v, rfl⟩ _ ⟨v', rfl⟩ hu_ne hu'_ne hv_ne hv'_ne hmul
  have hu0 : u ≠ 0 := fun h ↦ hu_ne (by simp [h])
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (by simp [h])
  have hu'0 : u' ≠ 0 := fun h ↦ hu'_ne (by simp [h])
  have hv'0 : v' ≠ 0 := fun h ↦ hv'_ne (by simp [h])
  obtain ⟨h0, hq⟩ := hrel u v u' v' hu0 hv0 hu'0 hv'0 hmul
  obtain ⟨r, hr⟩ := exists_units_smul_of_mul_eq_and_mul_pow_eq hu0 hv0 hu'0 h0 hq
  have hrv : r • v = v' := by
    apply mul_left_cancel₀ hu'0
    calc u' * (r • v) = (r • u') * v := by
          rw [Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
      _ = u * v := by rw [hr]
      _ = u' * v' := h0
  refine ⟨?_, ?_⟩
  · exact ((span_singleton_eq_iff_exists_units_smul hu_ne).mpr
      ⟨r, by rw [Units.smul_def, ← map_smul, ← Units.smul_def, hr]⟩).symm
  · exact (span_singleton_eq_iff_exists_units_smul hv'_ne).mpr
      ⟨r, by rw [Units.smul_def, ← map_smul, ← Units.smul_def, hrv]⟩

omit [Finite F] in
/-- **Product relations for Family 1**: equating products of nonzero elements
from $U_{\tau_1, \delta_1}$ and $U_{\tau_2, \delta_2}$ yields the four system equations of
Lemma 3.6. -/
theorem fourFamSubspace1_prod_rel {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {τ₁ δ₁ τ₂ δ₂ : Eˣ} {u v u' v' : E}
    (hmul : (algebraMap E K u + algebraMap E K ((u ^ Nat.card F + u) * (τ₁ : E)) * γ +
        algebraMap E K ((u ^ Nat.card F + u) * (δ₁ : E)) * γ ^ 2) *
      (algebraMap E K v + algebraMap E K ((v ^ Nat.card F + v) * (τ₂ : E)) * γ +
        algebraMap E K ((v ^ Nat.card F + v) * (δ₂ : E)) * γ ^ 2) =
      (algebraMap E K u' + algebraMap E K ((u' ^ Nat.card F + u') * (τ₁ : E)) * γ +
        algebraMap E K ((u' ^ Nat.card F + u') * (δ₁ : E)) * γ ^ 2) *
      (algebraMap E K v' + algebraMap E K ((v' ^ Nat.card F + v') * (τ₂ : E)) * γ +
        algebraMap E K ((v' ^ Nat.card F + v') * (δ₂ : E)) * γ ^ 2)) :
    u * v = u' * v' ∧
    (τ₁ : E) * u ^ Nat.card F * v + (τ₂ : E) * u * v ^ Nat.card F =
      (τ₁ : E) * u' ^ Nat.card F * v' + (τ₂ : E) * u' * v' ^ Nat.card F ∧
    (δ₁ : E) * u ^ Nat.card F * v + (δ₂ : E) * u * v ^ Nat.card F =
      (δ₁ : E) * u' ^ Nat.card F * v' + (δ₂ : E) * u' * v' ^ Nat.card F ∧
    u ^ Nat.card F * v + u * v ^ Nat.card F =
      u' ^ Nat.card F * v' + u' * v' ^ Nat.card F := by
  obtain ⟨c0, c1, c2, _, c4⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  have hpow : u ^ Nat.card F * v ^ Nat.card F = u' ^ Nat.card F * v' ^ Nat.card F := by
    rw [← mul_pow, ← mul_pow, c0]
  have hprod_sum : (u ^ Nat.card F + u) * (v ^ Nat.card F + v) =
      (u' ^ Nat.card F + u') * (v' ^ Nat.card F + v') := by
    apply mul_right_cancel₀ (mul_ne_zero (Units.ne_zero δ₁) (Units.ne_zero δ₂))
    linear_combination c4
  have hsum : u ^ Nat.card F * v + u * v ^ Nat.card F =
      u' ^ Nat.card F * v' + u' * v' ^ Nat.card F := by
    linear_combination hprod_sum - hpow - c0
  have hτ : (τ₁ : E) * u ^ Nat.card F * v + (τ₂ : E) * u * v ^ Nat.card F =
      (τ₁ : E) * u' ^ Nat.card F * v' + (τ₂ : E) * u' * v' ^ Nat.card F := by
    linear_combination c1 - ((τ₁ : E) + (τ₂ : E)) * c0
  have hδ : (δ₁ : E) * u ^ Nat.card F * v + (δ₂ : E) * u * v ^ Nat.card F =
      (δ₁ : E) * u' ^ Nat.card F * v' + (δ₂ : E) * u' * v' ^ Nat.card F := by
    linear_combination c2 - ((τ₁ : E) * (τ₂ : E)) * hprod_sum - ((δ₁ : E) + (δ₂ : E)) * c0
  exact ⟨c0, hτ, hδ, hsum⟩

/-- Each subspace in Family 1 is a Sidon space. -/
theorem isSidonSpace_fourFamSubspace1 [Finite K] {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) (τ δ : Eˣ) :
    IsSidonSpace F (fourFamSubspace1 E γ τ δ) := by
  refine isSidonSpace_threeTerm _ _ fun u v u' v' _ _ _ _ hmul ↦ ?_
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨h0, _, _, hsum⟩ := fourFamSubspace1_prod_rel hlin hr hmul
  exact ⟨h0, hsum⟩

/-- Cross-intersection bound for distinct subspaces in Family 1 (`\label{lem3.6}`, Cases 1–2). -/
theorem finrank_inf_cyclicShift_fourFamSubspace1_le_one [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {τ₁ δ₁ τ₂ δ₂ : Eˣ} (hne : (τ₁, δ₁) ≠ (τ₂, δ₂)) (α : Kˣ) :
    Module.finrank F ↥(fourFamSubspace1 E γ τ₁ δ₁ ⊓
      cyclicShift (α : K) (fourFamSubspace1 E γ τ₂ δ₂)) ≤ 1 := by
  refine finrank_inf_cyclicShift_threeTerm_le_one _ _ _ _ (fun u v u' v' _ _ _ _ hmul ↦ ?_) α
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨h0, hτ, hδ, hsum⟩ := fourFamSubspace1_prod_rel hlin hr hmul
  refine ⟨h0, ?_⟩
  by_cases hτ_eq : τ₁ = τ₂
  · subst hτ_eq
    have hδ_ne : (δ₂ : E) - (δ₁ : E) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hne (congrArg (τ₁, ·) (Units.ext h.symm))
    apply mul_left_cancel₀ hδ_ne
    linear_combination hδ - (δ₁ : E) * hsum
  · have hτ_ne : (τ₂ : E) - (τ₁ : E) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hτ_eq (Units.ext h.symm)
    apply mul_left_cancel₀ hτ_ne
    linear_combination hτ - (τ₁ : E) * hsum

/-- **Lemma 3.6**: the union $\mathcal{C}_1$ of cyclic orbits of the
$(q^k - 1)^2$ subspaces $U_{\tau, \delta}$ ($\tau, \delta \in E^\times$) is a cyclic
constant-dimension $k$ subspace code of cardinality $(q^k - 1)^2 \frac{q^n - 1}{q - 1}$ and
minimum subspace distance $2k - 2$. -/
theorem lemma3_6 [Finite K] {E : IntermediateField F K} {k r : ℕ}
    (hk : 2 ≤ k) (hE : Module.finrank F E = k)
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) :
    let C₁ := fourFamCode1 E γ
    IsCyclicSubspaceCode F K C₁ ∧
      SubspaceCode.IsConstantDimCode k C₁ ∧
      HasMinSubspaceDist (2 * k - 2) C₁ ∧
      C₁.ncard = (Nat.card F ^ k - 1) ^ 2 *
        ((Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1)) := by
  have _ : Finite E := Subtype.finite
  intro C₁
  obtain ⟨hcyc, hconst, _, hcard⟩ := multiOrbitCode_card_and_isMinDistCode hk
    (fun p : Eˣ × Eˣ ↦ fourFamSubspace1 E γ p.1 p.2)
    (fun p ↦ (finrank_fourFamSubspace1 hlin hr p.1 p.2).trans hE)
    (fun p ↦ isSidonSpace_fourFamSubspace1 hlin hr p.1 p.2)
    (fun p₁ p₂ hp α ↦ finrank_inf_cyclicShift_fourFamSubspace1_le_one hlin hr hp α)
  have hmin := multiOrbitCode_hasMinSubspaceDist hk
    (fun p : Eˣ × Eˣ ↦ fourFamSubspace1 E γ p.1 p.2)
    (fun p ↦ (finrank_fourFamSubspace1 hlin hr p.1 p.2).trans hE)
    (fun p ↦ isSidonSpace_fourFamSubspace1 hlin hr p.1 p.2)
    (fun p₁ p₂ hp α ↦ finrank_inf_cyclicShift_fourFamSubspace1_le_one hlin hr hp α)
  have hcard_idx : Nat.card (Eˣ × Eˣ) = (Nat.card F ^ k - 1) ^ 2 := by
    rw [Nat.card_prod, Nat.card_units, Module.natCard_eq_pow_finrank (K := F) (V := E), hE, sq]
  refine ⟨hcyc, hconst, hmin, ?_⟩
  rw [show C₁ = ⋃ p : Eˣ × Eˣ, cyclicOrbit F K (fourFamSubspace1 E γ p.1 p.2) from rfl,
    hcard, hcard_idx]

end ProductRelations

section RemainingFamiliesAndTheorem3_7

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

/-- Each subspace in Family 2 is a Sidon space. -/
theorem isSidonSpace_fourFamSubspace2 [Finite K] {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) (τ' : Eˣ) :
    IsSidonSpace F (fourFamSubspace2 E γ τ') := by
  refine isSidonSpace_threeTerm _ _ fun u v u' v' _ _ _ _ hmul ↦ ?_
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨c0, _, _, _, c4⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  have hpow : u ^ Nat.card F * v ^ Nat.card F = u' ^ Nat.card F * v' ^ Nat.card F := by
    rw [← mul_pow, ← mul_pow, c0]
  have hprod_sum : (u ^ Nat.card F + u) * (v ^ Nat.card F + v) =
      (u' ^ Nat.card F + u') * (v' ^ Nat.card F + v') := by
    apply mul_right_cancel₀ (mul_ne_zero (Units.ne_zero τ') (Units.ne_zero τ'))
    linear_combination c4
  exact ⟨c0, by linear_combination hprod_sum - hpow - c0⟩

/-- Each subspace in Family 3 is a Sidon space. -/
theorem isSidonSpace_fourFamSubspace3 [Finite K] {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) (τ'' : Eˣ) :
    IsSidonSpace F (fourFamSubspace3 E γ τ'') := by
  refine isSidonSpace_threeTerm _ _ fun u v u' v' _ _ _ _ hmul ↦ ?_
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨c0, _, _, c3, _⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  have hpow : u ^ Nat.card F * v ^ Nat.card F = u' ^ Nat.card F * v' ^ Nat.card F := by
    rw [← mul_pow, ← mul_pow, c0]
  have hγ3 : (u ^ Nat.card F + u) * v ^ Nat.card F + u ^ Nat.card F * (v ^ Nat.card F + v) =
      (u' ^ Nat.card F + u') * v' ^ Nat.card F + u' ^ Nat.card F * (v' ^ Nat.card F + v') := by
    apply mul_right_cancel₀ (mul_ne_zero (Units.ne_zero τ'') (Units.ne_zero τ''))
    linear_combination c3
  exact ⟨c0, by linear_combination hγ3 - 2 * hpow⟩

/-- The subspace in Family 4 is a Sidon space. -/
theorem isSidonSpace_fourFamSubspace4 [Finite K] {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) :
    IsSidonSpace F (fourFamSubspace4 E γ) := by
  refine isSidonSpace_threeTerm _ _ fun u v u' v' _ _ _ _ hmul ↦ ?_
  simp only [threeTermMap_apply, frobMap_apply] at hmul
  obtain ⟨c0, c1, _, _, _⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  exact ⟨c0, by linear_combination c1⟩

private lemma finrank_inf_cyclicShift_fourFamSubspace2_le_one [Finite K]
    {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {τ'₁ τ'₂ : Eˣ} (hne : τ'₁ ≠ τ'₂) (α : Kˣ) :
    Module.finrank F ↥(fourFamSubspace2 E γ τ'₁ ⊓
      cyclicShift (α : K) (fourFamSubspace2 E γ τ'₂)) ≤ 1 := by
  refine finrank_inf_cyclicShift_threeTerm_le_one _ _ _ _ (fun u v u' v' _ _ _ _ hmul ↦ ?_) α
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨c0, c1, _, _, c4⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  have hpow : u ^ Nat.card F * v ^ Nat.card F = u' ^ Nat.card F * v' ^ Nat.card F := by
    rw [← mul_pow, ← mul_pow, c0]
  have hprod_sum : (u ^ Nat.card F + u) * (v ^ Nat.card F + v) =
      (u' ^ Nat.card F + u') * (v' ^ Nat.card F + v') := by
    apply mul_right_cancel₀ (mul_ne_zero (Units.ne_zero τ'₁) (Units.ne_zero τ'₂))
    linear_combination c4
  have hsum : u ^ Nat.card F * v + u * v ^ Nat.card F =
      u' ^ Nat.card F * v' + u' * v' ^ Nat.card F := by
    linear_combination hprod_sum - hpow - c0
  have hτ_ne : (τ'₂ : E) - (τ'₁ : E) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (Units.ext h.symm)
  refine ⟨c0, mul_left_cancel₀ hτ_ne ?_⟩
  linear_combination c1 - (τ'₁ : E) * hsum

private lemma finrank_inf_cyclicShift_fourFamSubspace3_le_one [Finite K]
    {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {τ''₁ τ''₂ : Eˣ} (hne : τ''₁ ≠ τ''₂) (α : Kˣ) :
    Module.finrank F ↥(fourFamSubspace3 E γ τ''₁ ⊓
      cyclicShift (α : K) (fourFamSubspace3 E γ τ''₂)) ≤ 1 := by
  refine finrank_inf_cyclicShift_threeTerm_le_one _ _ _ _ (fun u v u' v' _ _ _ _ hmul ↦ ?_) α
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨c0, c1, _, c3, _⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  have hpow : u ^ Nat.card F * v ^ Nat.card F = u' ^ Nat.card F * v' ^ Nat.card F := by
    rw [← mul_pow, ← mul_pow, c0]
  have hγ3 : (u ^ Nat.card F + u) * v ^ Nat.card F + u ^ Nat.card F * (v ^ Nat.card F + v) =
      (u' ^ Nat.card F + u') * v' ^ Nat.card F + u' ^ Nat.card F * (v' ^ Nat.card F + v') := by
    apply mul_right_cancel₀ (mul_ne_zero (Units.ne_zero τ''₁) (Units.ne_zero τ''₂))
    linear_combination c3
  have hsum : u ^ Nat.card F * v + u * v ^ Nat.card F =
      u' ^ Nat.card F * v' + u' * v' ^ Nat.card F := by
    linear_combination hγ3 - 2 * hpow
  have hτ : (τ''₁ : E) * u ^ Nat.card F * v + (τ''₂ : E) * u * v ^ Nat.card F =
      (τ''₁ : E) * u' ^ Nat.card F * v' + (τ''₂ : E) * u' * v' ^ Nat.card F := by
    linear_combination c1 - ((τ''₁ : E) + (τ''₂ : E)) * c0
  have hτ_ne : (τ''₂ : E) - (τ''₁ : E) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (Units.ext h.symm)
  refine ⟨c0, mul_left_cancel₀ hτ_ne ?_⟩
  linear_combination hτ - (τ''₁ : E) * hsum

private lemma finrank_inf_cyclicShift_1_2_le_one [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (τ δ τ' : Eˣ) (α : Kˣ) :
    Module.finrank F ↥(fourFamSubspace1 E γ τ δ ⊓
      cyclicShift (α : K) (fourFamSubspace2 E γ τ')) ≤ 1 := by
  refine finrank_inf_cyclicShift_threeTerm_le_one _ _ _ _ (fun u v u' v' _ _ _ _ hmul ↦ ?_) α
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨c0, _, _, c3, c4⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  have hpow : u ^ Nat.card F * v ^ Nat.card F = u' ^ Nat.card F * v' ^ Nat.card F := by
    rw [← mul_pow, ← mul_pow, c0]
  have hprod_sum : (u ^ Nat.card F + u) * (v ^ Nat.card F + v) =
      (u' ^ Nat.card F + u') * (v' ^ Nat.card F + v') := by
    apply mul_right_cancel₀ (mul_ne_zero (Units.ne_zero δ) (Units.ne_zero τ'))
    linear_combination c4
  have hγ3 : (τ : E) * ((u ^ Nat.card F + u) * (v ^ Nat.card F + v)) +
      (δ : E) * ((u ^ Nat.card F + u) * v ^ Nat.card F) =
      (τ : E) * ((u' ^ Nat.card F + u') * (v' ^ Nat.card F + v')) +
      (δ : E) * ((u' ^ Nat.card F + u') * v' ^ Nat.card F) := by
    apply mul_right_cancel₀ (Units.ne_zero τ')
    linear_combination c3
  have hδ_eq : (u ^ Nat.card F + u) * v ^ Nat.card F =
      (u' ^ Nat.card F + u') * v' ^ Nat.card F := by
    apply mul_left_cancel₀ (Units.ne_zero δ)
    linear_combination hγ3 - (τ : E) * hprod_sum
  exact ⟨c0, by linear_combination hδ_eq - hpow⟩

private lemma finrank_inf_cyclicShift_frobAdd_mul_frob_le_one [Finite K]
    {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (L₁₁ L₂₁ : E →ₗ[F] E) (c₁ c₂ : E) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (α : Kˣ) :
    Module.finrank F ↥(LinearMap.range (threeTermMap E γ L₁₁
        ((LinearMap.mulRight F c₁).comp (frobMap F E + LinearMap.id))) ⊓
      cyclicShift (α : K) (LinearMap.range (threeTermMap E γ L₂₁
        ((LinearMap.mulRight F c₂).comp (frobMap F E))))) ≤ 1 := by
  refine finrank_inf_cyclicShift_threeTerm_le_one _ _ _ _ (fun u v u' v' _ _ _ _ hmul ↦ ?_) α
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨c0, _, _, _, c4⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  have hpow : u ^ Nat.card F * v ^ Nat.card F = u' ^ Nat.card F * v' ^ Nat.card F := by
    rw [← mul_pow, ← mul_pow, c0]
  have hγ4 : (u ^ Nat.card F + u) * v ^ Nat.card F =
      (u' ^ Nat.card F + u') * v' ^ Nat.card F := by
    apply mul_right_cancel₀ (mul_ne_zero hc₁ hc₂)
    linear_combination c4
  exact ⟨c0, by linear_combination hγ4 - hpow⟩

private lemma finrank_inf_cyclicShift_3_4_le_one [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (τ'' : Eˣ) (α : Kˣ) :
    Module.finrank F ↥(fourFamSubspace3 E γ τ'' ⊓
      cyclicShift (α : K) (fourFamSubspace4 E γ)) ≤ 1 := by
  refine finrank_inf_cyclicShift_threeTerm_le_one _ _ _ _ (fun u v u' v' _ _ _ _ hmul ↦ ?_) α
  simp only [threeTermMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.add_apply, frobMap_apply, LinearMap.id_apply] at hmul
  obtain ⟨c0, _, _, c3, _⟩ := threeTerm_mul_coeffs_eq hlin hr hmul
  have hpow : u ^ Nat.card F * v ^ Nat.card F = u' ^ Nat.card F * v' ^ Nat.card F := by
    rw [← mul_pow, ← mul_pow, c0]
  have hγ3 : (u ^ Nat.card F + u) * v ^ Nat.card F + u ^ Nat.card F * v ^ Nat.card F =
      (u' ^ Nat.card F + u') * v' ^ Nat.card F + u' ^ Nat.card F * v' ^ Nat.card F := by
    apply mul_right_cancel₀ (Units.ne_zero τ'')
    linear_combination c3
  exact ⟨c0, by linear_combination hγ3 - 2 * hpow⟩

omit [Finite F] in
private lemma finrank_inf_cyclicShift_symm {U V : Submodule F K} (α : Kˣ)
    (h : Module.finrank F ↥(U ⊓ cyclicShift ((α⁻¹ : Kˣ) : K) V) ≤ 1) :
    Module.finrank F ↥(V ⊓ cyclicShift (α : K) U) ≤ 1 := by
  rw [inf_comm]
  have h1 : Module.finrank F ↥(cyclicShift (α : K) U ⊓ cyclicShift ((1 : Kˣ) : K) V) =
      Module.finrank F ↥(U ⊓ cyclicShift (((α⁻¹ * 1 : Kˣ) : K)) V) :=
    finrank_inf_cyclicShift_eq U V
  rw [Units.val_one, cyclicShift_one, mul_one] at h1
  exact h1.le.trans h

/-- Every subspace in the four-family collection is a Sidon space. -/
theorem isSidonSpace_fourFamSubspace [Finite K] {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    (i : (Eˣ × Eˣ) ⊕ Eˣ ⊕ Eˣ ⊕ Unit) :
    IsSidonSpace F (fourFamSubspace E γ i) := by
  rcases i with ⟨τ, δ⟩ | τ' | τ'' | ⟨⟩
  · exact isSidonSpace_fourFamSubspace1 hlin hr τ δ
  · exact isSidonSpace_fourFamSubspace2 hlin hr τ'
  · exact isSidonSpace_fourFamSubspace3 hlin hr τ''
  · exact isSidonSpace_fourFamSubspace4 hlin hr

/-- Any two distinct subspaces $X, Y$ among the $q^{2k}$ subspaces of the four families satisfy
$\dim_F(X \cap \alpha Y) \le 1$ for every $\alpha \in K^\times$. -/
theorem fourFamSubspace_cross_finrank_le_one [Finite K] {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r)
    {i j : (Eˣ × Eˣ) ⊕ Eˣ ⊕ Eˣ ⊕ Unit} (hij : i ≠ j) (α : Kˣ) :
    Module.finrank F
      ↥(fourFamSubspace E γ i ⊓ cyclicShift (α : K) (fourFamSubspace E γ j)) ≤ 1 := by
  have hmul1 : (LinearMap.mulRight F (1 : E)).comp (frobMap F E) = frobMap F E := by
    ext; simp
  have h14 : ∀ (τ δ : Eˣ) (β : Kˣ), Module.finrank F ↥(fourFamSubspace1 E γ τ δ ⊓
      cyclicShift (β : K) (fourFamSubspace4 E γ)) ≤ 1 := by
    intro τ δ β
    have h := finrank_inf_cyclicShift_frobAdd_mul_frob_le_one hlin hr
      ((LinearMap.mulRight F (τ : E)).comp (frobMap F E + LinearMap.id)) (frobMap F E)
      (δ : E) 1 (Units.ne_zero δ) one_ne_zero β
    rw [hmul1] at h
    exact h
  have h24 : ∀ (τ' : Eˣ) (β : Kˣ), Module.finrank F ↥(fourFamSubspace2 E γ τ' ⊓
      cyclicShift (β : K) (fourFamSubspace4 E γ)) ≤ 1 := by
    intro τ' β
    have h := finrank_inf_cyclicShift_frobAdd_mul_frob_le_one hlin hr
      ((LinearMap.mulRight F (τ' : E)).comp (frobMap F E)) (frobMap F E)
      (τ' : E) 1 (Units.ne_zero τ') one_ne_zero β
    rw [hmul1] at h
    exact h
  rcases i with ⟨τ₁, δ₁⟩ | τ'₁ | τ''₁ | ⟨⟩ <;> rcases j with ⟨τ₂, δ₂⟩ | τ'₂ | τ''₂ | ⟨⟩
  · exact finrank_inf_cyclicShift_fourFamSubspace1_le_one hlin hr (fun h ↦ hij (congrArg _ h)) α
  · exact finrank_inf_cyclicShift_1_2_le_one hlin hr τ₁ δ₁ τ'₂ α
  · exact finrank_inf_cyclicShift_frobAdd_mul_frob_le_one hlin hr _ _
      (δ₁ : E) (τ''₂ : E) (Units.ne_zero δ₁) (Units.ne_zero τ''₂) α
  · exact h14 τ₁ δ₁ α
  · exact finrank_inf_cyclicShift_symm α (finrank_inf_cyclicShift_1_2_le_one hlin hr τ₂ δ₂ τ'₁ α⁻¹)
  · exact finrank_inf_cyclicShift_fourFamSubspace2_le_one hlin hr
      (fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inl) h)) α
  · exact finrank_inf_cyclicShift_frobAdd_mul_frob_le_one hlin hr _ _
      (τ'₁ : E) (τ''₂ : E) (Units.ne_zero τ'₁) (Units.ne_zero τ''₂) α
  · exact h24 τ'₁ α
  · exact finrank_inf_cyclicShift_symm α
      (finrank_inf_cyclicShift_frobAdd_mul_frob_le_one hlin hr _ _
        (δ₂ : E) (τ''₁ : E) (Units.ne_zero δ₂) (Units.ne_zero τ''₁) α⁻¹)
  · exact finrank_inf_cyclicShift_symm α
      (finrank_inf_cyclicShift_frobAdd_mul_frob_le_one hlin hr _ _
        (τ'₂ : E) (τ''₁ : E) (Units.ne_zero τ'₂) (Units.ne_zero τ''₁) α⁻¹)
  · exact finrank_inf_cyclicShift_fourFamSubspace3_le_one hlin hr
      (fun h ↦ hij (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) h)) α
  · exact finrank_inf_cyclicShift_3_4_le_one hlin hr τ''₁ α
  · exact finrank_inf_cyclicShift_symm α (h14 τ₂ δ₂ α⁻¹)
  · exact finrank_inf_cyclicShift_symm α (h24 τ'₂ α⁻¹)
  · exact finrank_inf_cyclicShift_symm α (finrank_inf_cyclicShift_3_4_le_one hlin hr τ''₂ α⁻¹)
  · exact absurd rfl hij

/-- **Theorem 3.7**: for a finite field tower $F \subseteq E \subseteq K$
with $|F| = q$, $[E : F] = k \ge 2$, $[K : E] = r > 4$, and $\gamma \in K$ with
$1, \gamma, \dots, \gamma^{r-1}$ $E$-linearly independent, the union $\mathcal{C}$ of the cyclic
orbits of all $q^{2k}$ subspaces in the four families is a cyclic constant-dimension $k$
subspace code of cardinality $q^{2k} \frac{q^n - 1}{q - 1}$ and minimum subspace distance
$2k - 2$. -/
theorem theorem3_7 [Finite K] {E : IntermediateField F K} {k r : ℕ}
    (hk : 2 ≤ k) (hE : Module.finrank F E = k)
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ))) (hr : 4 < r) :
    let C := fourFamCode E γ
    IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode k C ∧
      HasMinSubspaceDist (2 * k - 2) C ∧
      C.ncard = Nat.card F ^ (2 * k) *
        ((Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1)) := by
  have _ : Finite E := Subtype.finite
  intro C
  obtain ⟨hcyc, hconst, _, hcard⟩ := multiOrbitCode_card_and_isMinDistCode hk
    (fourFamSubspace E γ)
    (fun i ↦ (finrank_fourFamSubspace hlin hr i).trans hE)
    (fun i ↦ isSidonSpace_fourFamSubspace hlin hr i)
    (fun i j hij α ↦ fourFamSubspace_cross_finrank_le_one hlin hr hij α)
  have hmin := multiOrbitCode_hasMinSubspaceDist hk
    (fourFamSubspace E γ)
    (fun i ↦ (finrank_fourFamSubspace hlin hr i).trans hE)
    (fun i ↦ isSidonSpace_fourFamSubspace hlin hr i)
    (fun i j hij α ↦ fourFamSubspace_cross_finrank_le_one hlin hr hij α)
  have hcard_idx : Nat.card ((Eˣ × Eˣ) ⊕ Eˣ ⊕ Eˣ ⊕ Unit) = Nat.card F ^ (2 * k) := by
    simp only [Nat.card_sum, Nat.card_prod, Nat.card_units, Nat.card_unique,
      Module.natCard_eq_pow_finrank (K := F) (V := E), hE]
    have hpos : 1 ≤ Nat.card F ^ k := Nat.one_le_pow k (Nat.card F) Nat.card_pos
    set m := Nat.card F ^ k - 1
    have hpow_eq : Nat.card F ^ k = m + 1 := (Nat.sub_add_cancel hpos).symm
    rw [Nat.mul_comm 2 k, pow_mul, hpow_eq]
    ring
  refine ⟨hcyc, hconst, hmin, ?_⟩
  rw [show C = ⋃ i, cyclicOrbit F K (fourFamSubspace E γ i) from rfl, hcard, hcard_idx]

/-- **Existential realization of Theorem 3.7**: for every prime $p$ and
integers $m \ge 1$, $k \ge 2$, $r > 4$, there exist finite fields $F \subseteq K$ with
$|F| = p^m$, $\dim_F K = rk$, and a cyclic constant-dimension $k$ subspace code $\mathcal{C}$ in
$K$ with minimum distance $2k - 2$ and cardinality
$(p^m)^{2k} \frac{(p^m)^{rk} - 1}{p^m - 1}$. -/
theorem exists_theorem3_7_code (p : ℕ) [Fact p.Prime] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr : 4 < r) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod p) K)
      (F : IntermediateField (ZMod p) K) (C : Set (Submodule F K)),
      Nat.card F = p ^ m ∧ Module.finrank F K = r * k ∧
      IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode k C ∧
      HasMinSubspaceDist (2 * k - 2) C ∧
      C.ncard = (p ^ m) ^ (2 * k) * (((p ^ m) ^ (r * k) - 1) / (p ^ m - 1)) := by
  obtain ⟨K, _, _, _, F, E, hcard_F, hfin_E, hfin_EK, hfin_FK,
    γ, poly, hp_irr, hp_deg, hp_eval⟩ :=
    exists_fieldTower_and_irreducible_root p hm (k := k) (r := r) (by omega) (by omega)
  have _ : Finite F := Subtype.finite
  have _ : Finite E := Subtype.finite
  have hlin := linearIndependent_powers_of_root_irreducible hfin_EK ⟨poly, hp_irr, hp_deg, hp_eval⟩
  obtain ⟨hcyc, hconst, hmin, hcard⟩ := theorem3_7 hk hfin_E hlin hr
  rw [hcard_F, hfin_FK] at hcard
  exact ⟨K, inferInstance, inferInstance, inferInstance, F, fourFamCode E γ,
    hcard_F, hfin_FK, hcyc, hconst, hmin, hcard⟩

/-- **Lower bound on $A_q(rk, k, 2k - 2)$ from Theorem 3.7**: for any finite
field $F_0$ of cardinality $q = p^m$ ($m \ge 1$) and any $F_0$-vector space $V_0$ of dimension
$rk$ ($k \ge 2$, $r > 4$), $A_q(rk, k, 2k - 2) \ge q^{2k} \frac{q^{rk} - 1}{q - 1}$. -/
theorem theorem3_7_le_maxCodeCard (p : ℕ) [Fact p.Prime] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr : 4 < r)
    {F₀ V₀ : Type*} [Field F₀] [Finite F₀] [AddCommGroup V₀] [Module F₀ V₀]
    [FiniteDimensional F₀ V₀] (hF₀ : Nat.card F₀ = p ^ m)
    (hV₀ : Module.finrank F₀ V₀ = r * k) :
    (p ^ m) ^ (2 * k) * (((p ^ m) ^ (r * k) - 1) / (p ^ m - 1)) ≤
      SubspaceCode.maxCodeCard F₀ V₀ k (2 * k - 2) := by
  obtain ⟨K, _, _, _, F, C, hcard_F, hfin_FK, _, hconst, hmin, hcard⟩ :=
    exists_theorem3_7_code p hm hk hr
  have hle : C.ncard ≤ SubspaceCode.maxCodeCard F K k (2 * k - 2) :=
    hconst.ncard_le_maxCodeCard hmin.1
  rw [hcard, SubspaceCode.maxCodeCard_eq_of_card_eq_of_finrank_eq
    (hcard_F.trans hF₀.symm) (hfin_FK.trans hV₀.symm) k (2 * k - 2)] at hle
  exact hle

/-- **Example 3.8**: for $q = 2^4 = 16$, $k = 14$, $r = 5$, and
$n = rk = 70$, Theorem 3.7 yields a cyclic constant-dimension $14$ subspace code in a
$70$-dimensional $\mathbb{F}_{16}$-space with minimum distance $2k - 2 = 26$ and cardinality
$q^{2k} \frac{q^n - 1}{q - 1} = 2^{112} \frac{2^{280} - 1}{15}$. -/
theorem example3_8 :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod 2) K)
      (F : IntermediateField (ZMod 2) K) (C : Set (Submodule F K)),
      Nat.card F = 16 ∧ Module.finrank F K = 70 ∧
      IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode 14 C ∧
      HasMinSubspaceDist 26 C ∧
      C.ncard = 2 ^ 112 * ((2 ^ 280 - 1) / 15) := by
  obtain ⟨K, hKf, hKfin, hKalg, F, C, hcard_F, hfin_FK, hcyc, hconst, hmin, hcard⟩ :=
    exists_theorem3_7_code 2 (m := 4) (k := 14) (r := 5) (by omega) (by omega) (by omega)
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have h15 : (2 : ℕ) ^ 4 - 1 = 15 := by norm_num
  have h70 : 5 * 14 = 70 := by norm_num
  have h26 : 2 * 14 - 2 = 26 := by norm_num
  have h112 : (2 ^ 4) ^ (2 * 14) = 2 ^ 112 := by rw [← pow_mul]
  have h280 : (2 ^ 4) ^ (5 * 14) = 2 ^ 280 := by rw [← pow_mul]
  rw [h16] at hcard_F
  rw [h70] at hfin_FK
  rw [h26] at hmin
  rw [h112, h280, h15] at hcard
  exact ⟨K, hKf, hKfin, hKalg, F, C, hcard_F, hfin_FK, hcyc, hconst, hmin, hcard⟩

/-- Extremal cardinality bound from Example 3.8:
$A_{16}(70, 14, 26) \ge 2^{112} \frac{2^{280} - 1}{15}$. -/
theorem example3_8_le_maxCodeCard :
    2 ^ 112 * ((2 ^ 280 - 1) / 15) ≤
      SubspaceCode.maxCodeCard (GaloisField 2 4) (Fin 70 → GaloisField 2 4) 14 26 := by
  have h := theorem3_7_le_maxCodeCard 2 (m := 4) (k := 14) (r := 5)
    (by omega) (by omega) (by omega)
    (F₀ := GaloisField 2 4) (V₀ := Fin 70 → GaloisField 2 4)
    (by rw [GaloisField.card 2 4 (by omega)])
    (by simp)
  have h15 : (2 : ℕ) ^ 4 - 1 = 15 := by norm_num
  have h26 : 2 * 14 - 2 = 26 := by norm_num
  have h112 : (2 ^ 4) ^ (2 * 14) = 2 ^ 112 := by rw [← pow_mul]
  have h280 : (2 ^ 4) ^ (5 * 14) = 2 ^ 280 := by rw [← pow_mul]
  rw [h112, h280, h15, h26] at h
  exact h

end RemainingFamiliesAndTheorem3_7

end Papers.arxiv_2305_13913
