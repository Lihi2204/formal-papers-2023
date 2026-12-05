module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Selvi Kara, Augustine O'Keefe,
   "The MorseResolutions package for Macaulay2", arXiv:2307.03633v1,
   https://arxiv.org/abs/2307.03633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Minimality

/-!
# Mathematical Background for `MorseResolutions`

This module formalizes Section 2 of Chau, Kara, and O'Keefe ("The MorseResolutions package for
Macaulay2") on the canonical monomial-resolution foundations from `PaperLib`:

1. **Taylor complex and Taylor resolution (Section 2.1)**: `TaylorCell`, `cellLcm`,
   `cellIncidence`, free basis cardinality `taylorResolution_basis_card`, the simplicial
   differential formula `taylorResolution_diff_basisGen`, and exactness of
   `taylorGradedResolution`.
2. **Discrete Morse theory and Morse resolutions (Section 2.2)**: the Taylor digraph `G_I`,
   reversed Morse digraph `G_I^A`, homogeneous acyclic matchings (`def:acyclicmatch`),
   critical cells, Morse resolution (`thm:morseres`), and the gradient-path minimality criterion
   `morseResolution_isMinimal_of_gradientPath_cellLcm_ne`.
3. **Lyubeznik resolution (Section 2.3)**: sign/order convention (`m_1 > ⋯ > m_q` in the paper
   corresponds to descending order under Lean's `ord`, so `\min_{>}` is `ord`-minimum), the
   threshold `v_L(σ)` (`lyubeznikV`), minimal divisor `m_L(σ)` (`lyubeznikMinGen`), slices `A_p`
   (`lyubeznikSlice`), Batzies–Welker's theorem (`def:Lyuusingmatchings`), and
   `lyubeznikGradedResolution`.
4. **Barile–Macchia resolution and bridge-friendliness (Section 2.4)**: bridges, smallest
   bridges, a faithful arbitrary-maximal-cardinality trace `BMPhase12Trace` of Algorithm 2.6
   proving termination, pick-order independence (`bmPhase12Trace_unique`), and Step (3) recovery
   of `barileMacchiaMatching`, Chau–Kara Theorem 2.11, `IsBridgeFriendlyOrder`, and Chau–Kara
   Theorem 2.29 (`chau_kara_isMinimal_of_isBridgeFriendlyOrder`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_03633

open MvPolynomial

/-! ### 1. Taylor Resolutions (Section 2.1) -/

section TaylorBackground

universe u

/-- Universal LCM property of `cellLcm σ` for a Taylor cell `σ`. -/
theorem taylorComplex_cellLcm_universal {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {σ : TaylorCell I} {f : MvPolynomial V k} :
    (∀ m ∈ σ, (m : MvPolynomial V k) ∣ f) ↔ cellLcm σ ∣ f :=
  forall_mem_dvd_iff_cellLcm_dvd

/-- Deleting `m ∈ σ` produces the simplicial incidence sign `[σ : σ \ {m}] = (-1)^#{x ∈ σ \ {m}
| m < x}`. -/
theorem cellIncidence_erase_of_mem {V k : Type u} [CommRing k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    [DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I}
    {m : minimalMonomialGenFinset I} (hm : m ∈ σ) :
    cellIncidence ord σ (σ.erase m) =
      (-1 : ℤ) ^
        (@Finset.filter _ (fun x ↦ @LT.lt _ ord.toLT m x)
          (ord.toDecidableLT m) (σ.erase m)).card := by
  have hins : insert m (σ.erase m) = σ := Finset.insert_erase hm
  have h := cellIncidence_insert_of_notMem ord (Finset.notMem_erase m σ)
  rwa [hins] at h

/-- In homological degree `r`, the `r`-th free module of `taylorGradedResolution` has basis of
cardinality `(#𝒢(I)).choose r`. -/
theorem taylorResolution_basis_card {V k : Type u} [CommRing k] [Finite V]
    (I : Ideal (MvPolynomial V k)) (r : ℕ) :
    Fintype.card (TaylorBasisIdx I r) = (minimalMonomialGenFinset I).card.choose r :=
  card_taylorBasisIdx I r

/-- Differential formula for the Taylor resolution on a basis generator `σ` of cardinality `r + 1`,
summed over codimension-one faces `σ' ⊆ σ`. -/
theorem taylorResolution_diff_basisGen {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) (σ : TaylorBasisIdx I (r + 1)) :
    (taylorGradedResolution hI ord).d r (taylorBasisGen I (r + 1) σ) =
      ∑ σ' ∈ (Finset.univ : Finset (TaylorBasisIdx I r)).filter (fun τ ↦ τ.1 ⊆ σ.1),
        ((cellIncidence ord σ.1 σ'.1 : MvPolynomial V k) * cellLcmQuot σ.1 σ'.1) •
          taylorBasisGen I r σ' := by
  change taylorDiff I ord r (taylorBasisGen I (r + 1) σ) = _
  rw [taylorDiff_basisGen]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun σ' _ hnot ↦ ?_).symm
  rw [Finset.mem_filter] at hnot
  have hnot_sub : ¬ (σ'.1 ⊆ σ.1) := fun hsub ↦ hnot ⟨Finset.mem_univ σ', hsub⟩
  rw [cellIncidence_of_not_adj ord (fun h ↦ hnot_sub h.1), Int.cast_zero, zero_mul, zero_smul]

/-- The Taylor augmentation `ε` onto `MvPolynomial V k ⧸ I` is surjective. -/
theorem taylorResolution_surjective_aug {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Function.Surjective (taylorGradedResolution hI ord).π :=
  (taylorGradedResolution hI ord).surjective_π

/-- Exactness of `taylorGradedResolution` at homological degree `0`. -/
theorem taylorResolution_exact_zero {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Function.Exact ((taylorGradedResolution hI ord).d 0) (taylorGradedResolution hI ord).π :=
  (taylorGradedResolution hI ord).exact_d_π

/-- Exactness of `taylorGradedResolution` in all positive homological degrees `r + 1`. -/
theorem taylorResolution_exact_succ {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I)) (r : ℕ) :
    Function.Exact ((taylorGradedResolution hI ord).d (r + 1))
      ((taylorGradedResolution hI ord).d r) :=
  (taylorGradedResolution hI ord).exact_d_d r

end TaylorBackground

/-! ### 2. Discrete Morse Theory and Morse Resolutions (Section 2.2) -/

section MorseBackground

universe u

/-- Adjacency in `G_I = taylorDigraph I` matches `E_I = {(σ, σ') : σ' ⊆ σ, |σ'| = |σ| - 1}`. -/
theorem taylorDigraph_adj_iff_card_sub {V k : Type u} [CommRing k] [Finite V]
    (I : Ideal (MvPolynomial V k)) (σ σ' : TaylorCell I) :
    (taylorDigraph I).Adj σ σ' ↔ σ' ⊆ σ ∧ 1 ≤ σ.card ∧ σ'.card = σ.card - 1 := by
  rw [taylorDigraph_adj]
  exact ⟨fun ⟨hsub, hcard⟩ ↦ ⟨hsub, by omega, by omega⟩,
    fun ⟨hsub, h1, hcard⟩ ↦ ⟨hsub, by omega⟩⟩

/-- Adjacency in the reversed digraph `G_I^A = morseDigraph I A` matches
`(E_I \ A) ∪ {(σ', σ) | (σ, σ') ∈ A}`. -/
theorem morseDigraph_adj_iff_reversed {V k : Type u} [CommRing k] [Finite V]
    (I : Ideal (MvPolynomial V k)) (A : Set (TaylorCell I × TaylorCell I))
    (u v : TaylorCell I) :
    (morseDigraph I A).Adj u v ↔ ((taylorDigraph I).Adj u v ∧ (u, v) ∉ A) ∨ (v, u) ∈ A :=
  morseDigraph_adj I A u v

/-- A Taylor matching on `G_I` is a subset `A ⊆ E_I` whose distinct edges share no vertices. -/
theorem isTaylorMatching_iff_disjoint_endpoints {V k : Type u} [CommRing k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)} :
    IsTaylorMatching I A ↔
      (∀ e ∈ A, (taylorDigraph I).Adj e.1 e.2) ∧
        ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁ ≠ e₂ →
          Disjoint ({e₁.1, e₁.2} : Set (TaylorCell I)) {e₂.1, e₂.2} := by
  rw [isTaylorMatching_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun e₁ _ e₂ _ ↦ imp_congr_right fun _ ↦ ?_
  simp only [Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h11, h12, h21, h22⟩ x hx1 hx2 ↦ by
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      exacts [h11 h, h12 h, h21 h, h22 h],
    fun h ↦ ⟨fun h11 ↦ h (Or.inl rfl) (Or.inl h11),
      fun h12 ↦ h (Or.inl rfl) (Or.inr h12),
      fun h21 ↦ h (Or.inr rfl) (Or.inl h21),
      fun h22 ↦ h (Or.inr rfl) (Or.inr h22)⟩⟩

/-- An acyclic Taylor matching has no directed cycles of positive length in `G_I^A`. -/
theorem isAcyclicTaylorMatching_iff_no_cycles {V k : Type u} [CommRing k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)} :
    IsAcyclicTaylorMatching I A ↔
      IsTaylorMatching I A ∧
        ∀ (u : TaylorCell I) (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u u),
          P.length = 0 := by
  rw [isAcyclicTaylorMatching_iff, Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]

/-- A homogeneous matching preserves `cellLcm` on every matched edge. -/
theorem isHomogeneousTaylorMatching_iff_cellLcm {V k : Type u} [CommRing k] [Nontrivial k]
    [Finite V] {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)} :
    IsHomogeneousTaylorMatching I A ↔
      IsTaylorMatching I A ∧ ∀ e ∈ A, cellLcm e.1 = cellLcm e.2 :=
  isHomogeneousTaylorMatching_iff

/-- A cell `σ` is `A`-critical iff it does not appear as either endpoint of an edge in `A`. -/
theorem isCriticalCell_iff_not_mem_edges {V k : Type u} [CommRing k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)}
    {σ : TaylorCell I} :
    IsCriticalCell A σ ↔ ∀ e ∈ A, σ ∉ ({e.1, e.2} : Set (TaylorCell I)) := by
  simp only [isCriticalCell_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- In homological degree `i`, the Morse free module `(F_A)_i` has basis indexed by `A`-critical
cells of cardinality `i`, of total rank `morseRank I A i`. -/
theorem morseResolution_basis_card {V k : Type u} [CommRing k] [Finite V]
    (I : Ideal (MvPolynomial V k)) (A : Set (TaylorCell I × TaylorCell I)) (i : ℕ) :
    Fintype.card (MorseBasisIdx I A i) = morseRank I A i :=
  card_morseBasisIdx I A i

/-- Explicit gradient-path expansion of the Morse differential `∂_{n+1}^A` (`thm:morseres`). -/
theorem morseResolution_diff_basisGen {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A)
    (n : ℕ) (σ : MorseBasisIdx I A (n + 1)) :
    (morseGradedResolution hI ord hA).d n (morseBasisGen I A (n + 1) σ) =
      ∑ σ'' : MorseBasisIdx I A n,
        (((∑ σ' ∈ σ.1.powersetCard n, cellIncidence ord σ.1 σ' *
            let _ : Finite _ := finite_arrowWalk_of_isAcyclic hA.2.1 σ' σ''.1
            let _ := Fintype.ofFinite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ''.1)
            ∑ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ''.1,
              gradientPathMul ord A P : ℤ) : MvPolynomial V k) *
          cellLcmQuot σ.1 σ''.1) • morseBasisGen I A n σ'' := by
  change morseDiff ord hA n (morseBasisGen I A (n + 1) σ) = _
  rw [morseDiff_basisGen]
  refine Finset.sum_congr rfl fun σ'' _ ↦ ?_
  congr 3
  rw [morseGradCoeff_def, show σ.1.card - 1 = n by have := σ.2.1; omega]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [morseWalkSum_def]

/-- Surjectivity of the Morse quotient augmentation onto `MvPolynomial V k ⧸ I`. -/
theorem morseResolution_surjective_aug {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) :
    Function.Surjective (morseGradedResolution hI ord hA).π :=
  (morseGradedResolution hI ord hA).surjective_π

/-- Exactness of `morseGradedResolution` at homological degree `0`. -/
theorem morseResolution_exact_zero {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) :
    Function.Exact ((morseGradedResolution hI ord hA).d 0)
      (morseGradedResolution hI ord hA).π :=
  (morseGradedResolution hI ord hA).exact_d_π

/-- Exactness of `morseGradedResolution` in positive homological degrees `n + 1`. -/
theorem morseResolution_exact_succ {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) (n : ℕ) :
    Function.Exact ((morseGradedResolution hI ord hA).d (n + 1))
      ((morseGradedResolution hI ord hA).d n) :=
  (morseGradedResolution hI ord hA).exact_d_d n

/-- **Gradient-path minimality criterion (Theorem 2.2)**: `morseGradedResolution hI ord hA` is
minimal if no codimension-one face `σ' ⊆ σ` of an `A`-critical `(n + 1)`-cell admits a gradient
walk in `G_I^A` to an `A`-critical `n`-cell `τ` with `cellLcm σ = cellLcm τ`. -/
theorem morseResolution_isMinimal_of_gradientPath_cellLcm_ne {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A)
    (hne : ∀ (n : ℕ) (σ : MorseBasisIdx I A (n + 1)) (τ : MorseBasisIdx I A n)
      (σ' : TaylorCell I), σ' ⊆ σ.1 → σ'.card = n →
        Nonempty (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' τ.1) →
        cellLcm σ.1 ≠ cellLcm τ.1) :
    (morseGradedResolution hI ord hA).IsMinimal := by
  refine morseGradedResolution_isMinimal_of_no_gradient_walk hI ord hA fun n σ τ ⟨hlcm, hcoeff⟩ ↦ ?_
  have hcoeff_int : morseGradCoeff ord hA.2.1 σ.1 τ.1 ≠ 0 := fun h0 ↦
    hcoeff (by rw [h0, Int.cast_zero])
  rw [morseGradCoeff_def] at hcoeff_int
  obtain ⟨σ', hσ'_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_int
  have hws_ne : morseWalkSum ord hA.2.1 σ' τ.1 ≠ 0 := fun h0 ↦ hterm_ne (by rw [h0, mul_zero])
  rw [morseWalkSum_def] at hws_ne
  let _ : Finite _ := finite_arrowWalk_of_isAcyclic hA.2.1 σ' τ.1
  let _ := Fintype.ofFinite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' τ.1)
  obtain ⟨P, -, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hws_ne
  obtain ⟨hsub, hcard_σ'⟩ := Finset.mem_powersetCard.mp hσ'_mem
  exact hne n σ τ σ' hsub (by have := σ.2.1; omega) ⟨P⟩ hlcm

end MorseBackground

/-! ### 3. Lyubeznik Resolution (Section 2.3) -/

section LyubeznikBackground

universe u

/- Note on order convention: Section 2.3 of the paper writes the total order `(>)` on `𝒢(I)` with
   `m_1 > ⋯ > m_q`, whereas Lean's `ord : LinearOrder (minimalMonomialGenFinset I)` puts `m_q < ⋯
   < m_1`. Thus `lyubeznikDescList ord σ` is the paper's ordered list `m_1 > ⋯ > m_q`, `m_k > m`
   is `@LT.lt _ ord.toLT m m_k`, and `\min_{>}` is `ord`-minimum (`Finset.min'`). -/

/-- Characterization of `v_L(σ) = -∞` (`lyubeznikV ord σ = ⊥`): no generator strictly smaller than
`m_k` divides `lcm(m_1, …, m_k)` for any `k ∈ [1, σ.card]`. -/
theorem lyubeznikV_eq_bot_iff_paper {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) :
    lyubeznikV ord σ = ⊥ ↔
      ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ σ.card),
        ∀ m : minimalMonomialGenFinset I,
          @LT.lt _ ord.toLT m
            ((lyubeznikDescList ord σ)[r - 1]'(by rw [lyubeznikDescList_length]; omega)) →
          ¬ ((m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ r)) := by
  rw [lyubeznikV_eq_bot_iff, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h r hr1 hr2 m hlt hdvd
    exact h r ((mem_lyubeznikIndexSet_iff ord σ).mpr ⟨⟨hr1, hr2⟩, _, m, hlt, hdvd⟩)
  · intro h r hr
    obtain ⟨⟨hr1, hr2⟩, hrlen, m, hlt, hdvd⟩ := (mem_lyubeznikIndexSet_iff ord σ).mp hr
    exact h r hr1 hr2 m hlt hdvd

/-- Maximum-value characterization of `v_L(σ) = v` (`v : ℕ`). -/
theorem lyubeznikV_eq_coe_iff_max {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {v : ℕ} :
    lyubeznikV ord σ = (v : WithBot ℕ) ↔
      v ∈ lyubeznikIndexSet ord σ ∧ ∀ r ∈ lyubeznikIndexSet ord σ, r ≤ v :=
  lyubeznikV_eq_coe_iff ord σ

/-- Uniqueness characterization of `m_L(σ)` as the `ord`-minimum generator dividing the
`v_L(σ)`-prefix LCM. -/
theorem lyubeznikMinGen_eq_iff_min_dvd_prefix {V k : Type u} [CommRing k] [Nontrivial k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) {m : minimalMonomialGenFinset I} :
    lyubeznikMinGen ord σ h = m ↔
      ((m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ))) ∧
        ∀ u : minimalMonomialGenFinset I,
          (u : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ)) →
          @LE.le _ ord.toLE m u := by
  let _ := ord
  constructor
  · rintro rfl
    exact ⟨lyubeznikMinGen_dvd_prefix ord σ h,
      fun _ hu ↦ lyubeznikMinGen_le_of_dvd_prefix ord σ h hu⟩
  · rintro ⟨hm_dvd, hmin⟩
    exact le_antisymm (lyubeznikMinGen_le_of_dvd_prefix ord σ h hm_dvd)
      (hmin (lyubeznikMinGen ord σ h) (lyubeznikMinGen_dvd_prefix ord σ h))

/-- Slice membership `e ∈ A_p` matching `def:Lyuusingmatchings`. -/
theorem mem_lyubeznikSlice_iff_paper {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    {p : MvPolynomial V k} {e : TaylorCell I × TaylorCell I} :
    e ∈ lyubeznikSlice I ord p ↔
      ∃ (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥),
        cellLcm σ = p ∧
          (let _ := ord.toDecidableEq
           e = (insert (lyubeznikMinGen ord σ h) σ, σ.erase (lyubeznikMinGen ord σ h))) :=
  mem_lyubeznikSlice_iff

/-- `lyubeznikMatching I ord` is the union `⋃ p, A_p` over all monomials `p`. -/
theorem lyubeznikMatching_eq_iUnion_slice {V k : Type u} [CommRing k] [Nontrivial k] [Finite V]
    (I : Ideal (MvPolynomial V k)) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    lyubeznikMatching I ord = ⋃ p : MvPolynomial V k, lyubeznikSlice I ord p :=
  lyubeznikMatching_def I ord

/-- Batzies–Welker (`[BW02, Theorem 3.2]`): `lyubeznikMatching I ord` is a homogeneous acyclic
Taylor matching, so `lyubeznikGradedResolution hI ord` resolves `MvPolynomial V k ⧸ I`. -/
theorem lyubeznikMatching_isHomogeneousAcyclic {V k : Type u} [CommRing k] [Nontrivial k]
    [Finite V] (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsHomogeneousAcyclicMatching I (lyubeznikMatching I ord) :=
  isHomogeneousAcyclicMatching_lyubeznikMatching ord

/-- Exactness and surjectivity of the Lyubeznik graded free resolution. -/
theorem lyubeznikResolution_exact {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Function.Surjective (lyubeznikGradedResolution hI ord).π ∧
      Function.Exact ((lyubeznikGradedResolution hI ord).d 0)
        (lyubeznikGradedResolution hI ord).π ∧
      ∀ n : ℕ, Function.Exact ((lyubeznikGradedResolution hI ord).d (n + 1))
        ((lyubeznikGradedResolution hI ord).d n) :=
  ⟨(lyubeznikGradedResolution hI ord).surjective_π,
    (lyubeznikGradedResolution hI ord).exact_d_π,
    (lyubeznikGradedResolution hI ord).exact_d_d⟩

end LyubeznikBackground

/-! ### 4. Barile–Macchia Resolution, Algorithm 2.6, and Bridge-Friendliness (Section 2.4) -/

section BarileMacchiaBackground

universe u

/-- Divisibility and erasure characterization of a bridge `m` of `σ`. -/
theorem isCellBridge_iff_paper {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} [DecidableEq (minimalMonomialGenFinset I)]
    {σ : TaylorCell I} {m : minimalMonomialGenFinset I} :
    IsCellBridge I σ m ↔ m ∈ σ ∧ cellLcm (σ.erase m) = cellLcm σ :=
  isCellBridge_iff_erase

/-- `σ \ sb_>(σ)` in Algorithm 2.6: `σ.erase (smallestBridge ord σ h)` when `σ` has a bridge,
and `σ` (`σ \ ∅`) when `σ` has no bridges. -/
noncomputable def bmStepErase {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) : TaylorCell I :=
  let _ := ord.toDecidableEq
  let _ := Classical.propDecidable (cellBridges I σ).Nonempty
  if h : (cellBridges I σ).Nonempty then σ.erase (smallestBridge ord σ h) else σ

/-- Definitional unfolding of `bmStepErase`. -/
lemma bmStepErase_def {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) :
    bmStepErase ord σ =
      (let _ := ord.toDecidableEq
       let _ := Classical.propDecidable (cellBridges I σ).Nonempty
       if h : (cellBridges I σ).Nonempty then σ.erase (smallestBridge ord σ h) else σ) := by
  rfl

@[simp] theorem bmStepErase_of_nonempty {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : (cellBridges I σ).Nonempty) :
    bmStepErase ord σ =
      (let _ := ord.toDecidableEq; σ.erase (smallestBridge ord σ h)) := by
  rw [bmStepErase_def]; exact dite_eq_left h

@[simp] theorem bmStepErase_of_empty {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : cellBridges I σ = ∅) :
    bmStepErase ord σ = σ := by
  rw [bmStepErase_def]
  exact dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr h)

/-- Faithful nondeterministic execution trace of Steps (1)–(2) of Algorithm 2.6: starting from any
pool `Ω` and accumulator `A`, each step picks **any** maximal-cardinality cell `σ ∈ Ω`, removes
`{σ, σ \ sb_>(σ)}` from `Ω`, and adds `(σ, σ \ sb_>(σ))` to `A` if `sb_>(σ) ≠ ∅`, terminating
at `Ω = ∅`. -/
inductive BMPhase12Trace {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Set (TaylorCell I) → Set (TaylorCell I × TaylorCell I) →
    Set (TaylorCell I × TaylorCell I) → Prop
  | done (E : Set (TaylorCell I × TaylorCell I)) :
      BMPhase12Trace ord ∅ E E
  | step {Ω : Set (TaylorCell I)} {A E : Set (TaylorCell I × TaylorCell I)}
      (σ : TaylorCell I) (hσ : σ ∈ Ω) (hmax : ∀ τ ∈ Ω, τ.card ≤ σ.card)
      (hrest : BMPhase12Trace ord (Ω \ {σ, bmStepErase ord σ})
        (if h : (cellBridges I σ).Nonempty then
          let _ := ord.toDecidableEq
          insert (σ, σ.erase (smallestBridge ord σ h)) A
         else A) E) :
      BMPhase12Trace ord Ω A E

private lemma exists_bmPhase12Trace_aux {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    (n : ℕ) :
    ∀ (Ω : Set (TaylorCell I)) (A : Set (TaylorCell I × TaylorCell I)),
      (@Finset.filter (TaylorCell I) (· ∈ Ω) (Classical.decPred _) Finset.univ).card ≤ n →
      ∃ E : Set (TaylorCell I × TaylorCell I), BMPhase12Trace ord Ω A E := by
  induction n with
  | zero =>
    intro Ω A hle
    have hΩ : Ω = ∅ := by
      ext σ; simp only [Set.mem_empty_iff_false, iff_false]
      intro hσ
      have hmem : σ ∈ @Finset.filter (TaylorCell I) (· ∈ Ω) (Classical.decPred _) Finset.univ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨Finset.mem_univ σ, hσ⟩
      have hpos := Finset.card_pos.mpr ⟨σ, hmem⟩
      omega
    subst hΩ; exact ⟨A, .done A⟩
  | succ n ih =>
    intro Ω A hle
    let S : Finset (TaylorCell I) :=
      @Finset.filter (TaylorCell I) (· ∈ Ω) (Classical.decPred _) Finset.univ
    by_cases hne : S.Nonempty
    · obtain ⟨σ, hσ_S, hmax_S⟩ := Finset.exists_max_image S Finset.card hne
      have hσ : σ ∈ Ω := ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hσ_S).2
      have hmax : ∀ τ ∈ Ω, τ.card ≤ σ.card := fun τ hτ ↦
        hmax_S τ ((@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨Finset.mem_univ τ, hτ⟩)
      let Ω' : Set (TaylorCell I) := Ω \ {σ, bmStepErase ord σ}
      let S' : Finset (TaylorCell I) :=
        @Finset.filter (TaylorCell I) (· ∈ Ω') (Classical.decPred _) Finset.univ
      have hsub : S' ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨σ, hσ_S, fun hmem ↦ ?_⟩
          have hσ' := ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hmem).2
          exact hσ'.2 (Set.mem_insert σ _)
        · intro x hx
          have hx' := ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hx).2
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨Finset.mem_univ x, hx'.1⟩
      have hcard_lt :
          (@Finset.filter (TaylorCell I) (· ∈ Ω') (Classical.decPred _) Finset.univ).card <
            (@Finset.filter (TaylorCell I) (· ∈ Ω) (Classical.decPred _) Finset.univ).card :=
        Finset.card_lt_card hsub
      obtain ⟨E, hrest⟩ := ih Ω' _ (by omega)
      exact ⟨E, .step σ hσ hmax hrest⟩
    · have hΩ : Ω = ∅ := by
        ext σ; simp only [Set.mem_empty_iff_false, iff_false]
        intro hσ
        exact hne ⟨σ, (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨Finset.mem_univ σ, hσ⟩⟩
      subst hΩ; exact ⟨A, .done A⟩

/-- **Termination of Algorithm 2.6 Steps (1)–(2)**: from `Ω₀ = {σ | 3 ≤ σ.card}` and `A₀ = ∅`,
there exists a terminating `BMPhase12Trace`. -/
theorem exists_bmPhase12Trace {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    (I : Ideal (MvPolynomial V k)) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    ∃ E : Set (TaylorCell I × TaylorCell I),
      BMPhase12Trace ord {σ : TaylorCell I | 3 ≤ σ.card} ∅ E :=
  exists_bmPhase12Trace_aux ord _ _ _ le_rfl

private lemma bmPhase12Trace_invariant {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    {Ω : Set (TaylorCell I)} {A E : Set (TaylorCell I × TaylorCell I)}
    (htr : BMPhase12Trace ord Ω A E) :
    (∀ ξ ∈ Ω, 3 ≤ ξ.card) →
    A ⊆ bmTopDownPossibleEdges I ord →
    (∀ ξ η : TaylorCell I, 3 ≤ ξ.card → ξ ∉ Ω →
      (ξ, η) ∈ bmTopDownPossibleEdges I ord → (ξ, η) ∈ A) →
    (∀ e ∈ A, e.1 ∉ Ω ∧ e.2 ∉ Ω) →
    E = bmTopDownPossibleEdges I ord := by
  induction htr with
  | done E =>
    intro _ hsub hcov _
    refine Set.Subset.antisymm hsub ?_
    rintro ⟨ξ, η⟩ hP
    have h3 : 3 ≤ ξ.card :=
      ((mem_bmTopDownPossibleEdgesOn_iff ord Set.univ).mp
        (bmTopDownPossibleEdges_def I ord ▸ hP)).1
    exact hcov ξ η h3 (Set.notMem_empty ξ) hP
  | @step Ω A E σ hσ hmax hrest ih =>
    intro h1 h2 h3 h4
    have hnot_top : ¬ ∃ σ', (σ', σ) ∈ bmTopDownPossibleEdges I ord := by
      rintro ⟨σ', hσ'⟩
      have hP := (mem_bmTopDownPossibleEdgesOn_iff ord Set.univ).mp
        (bmTopDownPossibleEdges_def I ord ▸ hσ')
      have hadj := bmCandidateEdges_adj ord hP.2.1
      have hcard_σ' : σ.card + 1 = σ'.card := hadj.2
      have hnot_Ω : σ' ∉ Ω := fun hmem ↦ by have := hmax σ' hmem; omega
      exact (h4 (σ', σ) (h3 σ' σ hP.1 hnot_Ω hσ')).2 hσ
    have h1' : ∀ ξ ∈ Ω \ {σ, bmStepErase ord σ}, 3 ≤ ξ.card := fun ξ hξ ↦ h1 ξ hξ.1
    have h2' : (if h : (cellBridges I σ).Nonempty then
          let _ := ord.toDecidableEq
          insert (σ, σ.erase (smallestBridge ord σ h)) A
         else A) ⊆ bmTopDownPossibleEdges I ord := by
      split_ifs with h
      · rintro e (rfl | heA)
        · rw [bmTopDownPossibleEdges_def, mem_bmTopDownPossibleEdgesOn_iff]
          exact ⟨h1 σ hσ, (mem_bmCandidateEdges_pair_iff ord).mpr ⟨trivial, trivial, h, rfl⟩,
            hnot_top⟩
        · exact h2 heA
      · exact h2
    have h3' : ∀ ξ η : TaylorCell I, 3 ≤ ξ.card → ξ ∉ Ω \ {σ, bmStepErase ord σ} →
        (ξ, η) ∈ bmTopDownPossibleEdges I ord →
        (ξ, η) ∈ (if h : (cellBridges I σ).Nonempty then
          let _ := ord.toDecidableEq
          insert (σ, σ.erase (smallestBridge ord σ h)) A
         else A) := by
      intro ξ η hξ3 hξ_not hP
      by_cases hξ_Ω : ξ ∈ Ω
      · have hξ_eq : ξ = σ ∨ ξ = bmStepErase ord σ := by
          by_contra hnot
          exact hξ_not ⟨hξ_Ω, fun hmem ↦ by
            rcases hmem with rfl | hmem'
            · exact hnot (Or.inl rfl)
            · exact hnot (Or.inr (Set.mem_singleton_iff.mp hmem'))⟩
        have hcand := ((mem_bmTopDownPossibleEdgesOn_iff ord Set.univ).mp
          (bmTopDownPossibleEdges_def I ord ▸ hP)).2.1
        rcases hξ_eq with rfl | rfl
        · obtain ⟨-, -, h, heq⟩ := (mem_bmCandidateEdges_pair_iff ord).mp hcand
          rw [dite_eq_left h, Set.mem_insert_iff]
          exact Or.inl (Prod.ext rfl heq)
        · by_cases h : (cellBridges I σ).Nonempty
          · rw [bmStepErase_of_nonempty ord h] at hP
            have hσ_P : (σ, let _ := ord.toDecidableEq; σ.erase (smallestBridge ord σ h)) ∈
                bmTopDownPossibleEdges I ord := by
              rw [bmTopDownPossibleEdges_def, mem_bmTopDownPossibleEdgesOn_iff]
              exact ⟨h1 σ hσ, (mem_bmCandidateEdges_pair_iff ord).mpr ⟨trivial, trivial, h, rfl⟩,
                hnot_top⟩
            have hnot_p := ((mem_bmTopDownPossibleEdgesOn_iff ord Set.univ).mp
              (bmTopDownPossibleEdges_def I ord ▸ hP)).2.2
            exact False.elim (hnot_p ⟨σ, hσ_P⟩)
          · rw [bmStepErase_of_empty ord (Finset.not_nonempty_iff_eq_empty.mp h)] at hcand
            obtain ⟨-, -, hbr, -⟩ := (mem_bmCandidateEdges_pair_iff ord).mp hcand
            exact False.elim (h hbr)
      · have hA_mem := h3 ξ η hξ3 hξ_Ω hP
        split_ifs with h
        · exact Set.mem_insert_of_mem _ hA_mem
        · exact hA_mem
    have h4' : ∀ e ∈ (if h : (cellBridges I σ).Nonempty then
          let _ := ord.toDecidableEq
          insert (σ, σ.erase (smallestBridge ord σ h)) A
         else A),
        e.1 ∉ Ω \ {σ, bmStepErase ord σ} ∧ e.2 ∉ Ω \ {σ, bmStepErase ord σ} := by
      intro e he
      split_ifs at he with h
      · rcases he with rfl | heA
        · refine ⟨fun hm ↦ hm.2 (Set.mem_insert _ _), fun hm ↦ hm.2 ?_⟩
          exact Set.mem_insert_of_mem _ (bmStepErase_of_nonempty ord h ▸ Set.mem_singleton _)
        · exact ⟨fun hm ↦ (h4 e heA).1 hm.1, fun hm ↦ (h4 e heA).2 hm.1⟩
      · exact ⟨fun hm ↦ (h4 e he).1 hm.1, fun hm ↦ (h4 e he).2 hm.1⟩
    exact ih h1' h2' h3' h4'

/-- **Pick-order independence of Algorithm 2.6 Steps (1)–(2)**: every terminating trace from
`Ω₀ = {σ | 3 ≤ σ.card}` and `A₀ = ∅`, regardless of maximal-cardinality tie-breaking, outputs
the unique set `bmTopDownPossibleEdges I ord`. -/
theorem bmPhase12Trace_unique {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} {ord : LinearOrder (minimalMonomialGenFinset I)}
    {E : Set (TaylorCell I × TaylorCell I)}
    (htr : BMPhase12Trace ord {σ : TaylorCell I | 3 ≤ σ.card} ∅ E) :
    E = bmTopDownPossibleEdges I ord :=
  bmPhase12Trace_invariant ord htr (fun _ h ↦ h) (Set.empty_subset _)
    (fun _ _ h3 hnot _ ↦ False.elim (hnot h3)) (fun _ h ↦ False.elim h)

/-- For a proper ideal `I ≠ ⊤`, applying Step (3) (`bmStep3Filter`) to any output `E` of
Algorithm 2.6 Steps (1)–(2) yields `barileMacchiaMatching I ord`. -/
theorem bmAlgorithm_step3_eq_barileMacchiaMatching {V k : Type*} [CommRing k] [Nontrivial k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    {ord : LinearOrder (minimalMonomialGenFinset I)}
    {E : Set (TaylorCell I × TaylorCell I)}
    (htr : BMPhase12Trace ord {σ : TaylorCell I | 3 ≤ σ.card} ∅ E) :
    bmStep3Filter ord E = barileMacchiaMatching I ord := by
  rw [bmPhase12Trace_unique htr, bmStep3Filter_bmTopDownPossibleEdges hItop ord]

/-- **Chau–Kara Theorem 2.11** (`[chau2022barile, Theorem 2.11]`): `barileMacchiaMatching I ord` is
a homogeneous acyclic matching. -/
theorem barileMacchiaMatching_isHomogeneousAcyclic {V k : Type u} [CommRing k] [Nontrivial k]
    [Finite V] (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsHomogeneousAcyclicMatching I (barileMacchiaMatching I ord) :=
  isHomogeneousAcyclicMatching_barileMacchiaMatching I ord

/-- Exactness and surjectivity of the Barile–Macchia graded free resolution. -/
theorem barileMacchiaResolution_exact {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Function.Surjective (barileMacchiaGradedResolution hI ord).π ∧
      Function.Exact ((barileMacchiaGradedResolution hI ord).d 0)
        (barileMacchiaGradedResolution hI ord).π ∧
      ∀ n : ℕ, Function.Exact ((barileMacchiaGradedResolution hI ord).d (n + 1))
        ((barileMacchiaGradedResolution hI ord).d n) :=
  ⟨(barileMacchiaGradedResolution hI ord).surjective_π,
    (barileMacchiaGradedResolution hI ord).exact_d_π,
    (barileMacchiaGradedResolution hI ord).exact_d_d⟩

/-- Bridge-friendliness equivalence with
`barileMacchiaMatching I ord = bmTopDownPossibleEdges I ord`. -/
theorem isBridgeFriendlyOrder_iff_barileMacchiaMatching_eq_possibleEdges {V k : Type u}
    [CommRing k] [Nontrivial k] [Finite V] {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsBridgeFriendlyOrder I ord ↔ barileMacchiaMatching I ord = bmTopDownPossibleEdges I ord :=
  isBridgeFriendlyOrder_iff_barileMacchiaMatching_eq_bmTopDownPossibleEdges hItop ord

/-- Bridge-friendliness of `ord` expressed directly against any trace output `E` of Algorithm 2.6
Steps (1)–(2). -/
theorem isBridgeFriendlyOrder_iff_eq_bmPhase12Trace {V k : Type u} [CommRing k] [Nontrivial k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {E : Set (TaylorCell I × TaylorCell I)}
    (htr : BMPhase12Trace ord {σ : TaylorCell I | 3 ≤ σ.card} ∅ E) :
    IsBridgeFriendlyOrder I ord ↔ barileMacchiaMatching I ord = E := by
  rw [bmPhase12Trace_unique htr]
  exact isBridgeFriendlyOrder_iff_barileMacchiaMatching_eq_possibleEdges hItop ord

/-- **Chau–Kara Theorem 2.29** (`[chau2022barile, Theorem 2.29]`): if a proper monomial ideal
`I ≠ ⊤` is bridge-friendly with respect to `ord`, then `barileMacchiaGradedResolution hI ord` is
a minimal graded free resolution of `MvPolynomial V k ⧸ I`. -/
theorem chau_kara_isMinimal_of_isBridgeFriendlyOrder {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hItop : I ≠ ⊤)
    {ord : LinearOrder (minimalMonomialGenFinset I)} (hBF : IsBridgeFriendlyOrder I ord) :
    (barileMacchiaGradedResolution hI ord).IsMinimal := by
  classical
  rw [barileMacchiaGradedResolution_def]
  refine morseResolution_isMinimal_of_gradientPath_cellLcm_ne hI ord _
    fun n σ τ σ' hsub hcard' ⟨P⟩ hlcm ↦ ?_
  have hsd : (σ.1 \ σ').card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, σ.2.1, hcard']; omega
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hsd
  have hm_sdiff : m ∈ σ.1 \ σ' := hm_eq ▸ Finset.mem_singleton_self m
  have hm_σ : m ∈ σ.1 := (Finset.mem_sdiff.mp hm_sdiff).1
  have hm_not : m ∉ σ' := (Finset.mem_sdiff.mp hm_sdiff).2
  have hσ'_er : σ' = σ.1.erase m := by
    ext z
    have hmem : z ∈ σ.1 \ σ' ↔ z = m := by rw [hm_eq, Finset.mem_singleton]
    rw [Finset.mem_erase]
    exact ⟨fun hz ↦ ⟨fun hzm ↦ hm_not (hzm ▸ hz), hsub hz⟩,
      fun ⟨hzm, hzσ⟩ ↦ by_contra fun hznot ↦ hzm (hmem.mp (Finset.mem_sdiff.mpr ⟨hzσ, hznot⟩))⟩
  have hlcm_eq : cellLcm (σ.1.erase m) = cellLcm σ.1 := by
    rw [← hσ'_er, cellLcm_eq_cellLcm_iff]
    have h1 : cellLcmExp τ.1 ≤ cellLcmExp σ' :=
      cellLcmExp_le_of_arrowWalk
        (isHomogeneousAcyclicMatching_barileMacchiaMatching I ord).isHomogeneousTaylorMatching P
    have h2 : cellLcmExp σ' ≤ cellLcmExp σ.1 := cellLcmExp_mono hsub
    have h3 : cellLcmExp σ.1 = cellLcmExp τ.1 := cellLcm_eq_cellLcm_iff.mp hlcm
    exact le_antisymm h2 (h3 ▸ h1)
  have hm_br : m ∈ cellBridges I σ.1 :=
    mem_cellBridges_iff.mpr (isCellBridge_iff_erase.mpr ⟨hm_σ, hlcm_eq⟩)
  have h3 : 3 ≤ σ.1.card := three_le_card_of_cellBridges_nonempty hItop ⟨m, hm_br⟩
  have hemp : cellBridges I σ.1 = ∅ :=
    cellBridges_eq_empty_of_isCriticalCell_of_isBridgeFriendlyOrder hBF σ.2.2 h3
  rw [hemp] at hm_br
  exact Finset.notMem_empty m hm_br

/-- When `I ≠ ⊤` is bridge-friendly with respect to `ord`, its total Betti numbers equal the
Barile–Macchia Morse ranks in all homological degrees. -/
theorem barileMacchia_totalBetti_eq_morseRank_of_isBridgeFriendlyOrder {V k : Type u} [Field k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hItop : I ≠ ⊤)
    {ord : LinearOrder (minimalMonomialGenFinset I)} (hBF : IsBridgeFriendlyOrder I ord)
    (i : ℕ) :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) i =
      morseRank I (barileMacchiaMatching I ord) i :=
  mvPolyTotalBetti_quotient_eq_morseRank_sameUniv hI ord
    (isHomogeneousAcyclicMatching_barileMacchiaMatching I ord)
    (by
      have hmin := chau_kara_isMinimal_of_isBridgeFriendlyOrder hI hItop hBF
      rwa [barileMacchiaGradedResolution_def] at hmin) i

end BarileMacchiaBackground

end Papers.arxiv_2307_03633
