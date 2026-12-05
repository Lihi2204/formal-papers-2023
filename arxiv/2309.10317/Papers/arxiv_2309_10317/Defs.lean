module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Hong Wang, "Projective
   dimension and regularity of edge ideals of some vertex-weighted oriented unicyclic graphs",
   arXiv:2309.10317v1, https://arxiv.org/abs/2309.10317v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.RingTheory.GradedResolution.BettiSplitting
public import PaperLib.RingTheory.GradedResolution.DisjointSum
public import PaperLib.RingTheory.GradedResolution.MinimalResolution
public import PaperLib.RingTheory.GradedResolution.Polarization
public import PaperLib.RingTheory.MvPolynomial.WeightedEdgeIdeal

/-!
# Shared Definitions, Monomial Colon Calculus, and Paper Preliminaries

This module sets up the shared definitions, digraph structural predicates, monomial colon and
squarefree polarization lemmas, and Section 2 preliminaries for the formalization of
arXiv:2309.10317 inside `Papers.arxiv_2309_10317`, built on canonical `PaperLib` and
`TauCeti` carriers (`Digraph`, `SimpleGraph.IsUnicyclic`, `MvPolynomial.weightedEdgeIdeal`,
`MvPolynomial.polarizeIdeal`, `TauCeti.polyReg`, `TauCeti.polyPd`, `TauCeti.IsBettiSplitting`).

## Source correspondence (`main.tex`)

* Section 2 (Definition 2.1, Lemma 2.2, Corollary 2.3, Lemmas 2.4–2.7, Definition 2.8,
  Lemmas 2.10–2.11): re-exported/proved on canonical `TauCeti` graded objects;
  `lem_1_bettiSplitting` gives the full linear-resolution criterion alongside
  `lem_1_bettiSplitting_principal`.
* Section 3 (Definition 3.1): digraph union `digraphUnion` and structural predicates
  `IsDirectedCycle`, `IsAttachedUnicyclic`, `IsOrientedUnicyclic`.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2309_10317

universe u

/-! ### 1. Monomial colon and squarefree family calculus -/

section SquarefreeCalculus

/-- Coordinate-by-coordinate exponent of a finite set of variables `S : Finset V`. -/
@[expose] noncomputable def finsetExp {V : Type*} (S : Finset V) : V →₀ ℕ :=
  S.sum fun v ↦ Finsupp.single v 1

theorem finsetExp_def {V : Type*} (S : Finset V) :
    finsetExp S = S.sum fun v ↦ Finsupp.single v 1 := rfl

@[simp]
theorem finsetExp_apply {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    finsetExp S v = if v ∈ S then 1 else 0 := by
  have hsum : finsetExp S v = ∑ u ∈ S, Finsupp.single u 1 v :=
    map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) (fun u ↦ Finsupp.single u 1) S
  rw [hsum]
  split_ifs with hv
  · rw [Finset.sum_eq_single v
      (fun u _ huv ↦ Finsupp.single_eq_of_ne huv.symm)
      (fun h ↦ (h hv).elim)]
    exact Finsupp.single_eq_same
  · exact Finset.sum_eq_zero fun u hu ↦ Finsupp.single_eq_of_ne (fun huv ↦ hv (huv ▸ hu))

@[simp]
theorem finsetExp_degree {V : Type*} (S : Finset V) : (finsetExp S).degree = S.card := by
  classical
  have hsupp : (finsetExp S).support = S := by
    ext v; simp [Finsupp.mem_support_iff, finsetExp_apply]
  rw [Finsupp.degree_apply, hsupp]
  calc ∑ v ∈ S, finsetExp S v = ∑ _v ∈ S, 1 :=
        Finset.sum_congr rfl fun v hv ↦ by simp [finsetExp_apply, hv]
    _ = S.card := by simp

theorem finsetExp_sdiff {V : Type*} [DecidableEq V] (A B : Finset V) :
    finsetExp A - finsetExp B = finsetExp (A \ B) := by
  ext v
  simp only [Finsupp.tsub_apply, finsetExp_apply, Finset.mem_sdiff]
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp [ha, hb]

theorem finsetExp_le_iff_subset {V : Type*} (A B : Finset V) :
    finsetExp A ≤ finsetExp B ↔ A ⊆ B := by
  classical
  refine ⟨fun h v hv ↦ ?_, fun h v ↦ ?_⟩
  · have := h v
    simp only [finsetExp_apply, hv, ↓reduceIte] at this
    by_contra hnot
    simp [hnot] at this
  · simp only [finsetExp_apply]
    split_ifs with ha hb <;> first | omega | exact absurd (h ha) hb

theorem monomial_finsetExp_eq_squarefree {V R : Type*} [CommSemiring R] (S : Finset V) :
    MvPolynomial.monomial (finsetExp S) (1 : R) = MvPolynomial.squarefreeMonomial R S := by
  rw [MvPolynomial.squarefreeMonomial_eq_monomial]; rfl

/-- Over `[Nontrivial R]`, colon of a monic monomial ideal by a single monic monomial shifts
every generator exponent by coordinatewise subtraction `(· - γ)`. -/
theorem colon_span_monomial_image_singleton {V R : Type*} [CommSemiring R] [Nontrivial R]
    (S : Set (V →₀ ℕ)) (γ : V →₀ ℕ) :
    (Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' S)).colon
        ({MvPolynomial.monomial γ (1 : R)} : Set (MvPolynomial V R)) =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial (α - γ) (1 : R)) '' S) := by
  let I : Ideal (MvPolynomial V R) :=
    Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' S)
  let J : Ideal (MvPolynomial V R) :=
    Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial (α - γ) (1 : R)) '' S)
  have hI_mon : MvPolynomial.IsMonomialIdeal I := MvPolynomial.isMonomialIdeal_span_monomial_image S
  have hCol_mon : MvPolynomial.IsMonomialIdeal (I.colon {MvPolynomial.monomial γ 1}) :=
    hI_mon.isMonomialIdeal_colon_singleton_monomial γ
  have hJ_eq : J = Ideal.span ((fun δ : V →₀ ℕ ↦ MvPolynomial.monomial δ (1 : R)) ''
      ((fun α : V →₀ ℕ ↦ α - γ) '' S)) := by
    dsimp [J]; rw [Set.image_image]
  have hJ_mon : MvPolynomial.IsMonomialIdeal J :=
    hJ_eq ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  refine (hCol_mon.ext_iff hJ_mon).mpr fun δ ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, mul_one,
    add_comm]
  have hsupp₁ : (MvPolynomial.monomial (γ + δ) (1 : R)).support = {γ + δ} := by
    classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  have hsupp₂ : (MvPolynomial.monomial δ (1 : R)).support = {δ} := by
    classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
  change MvPolynomial.monomial (γ + δ) 1 ∈ I ↔ MvPolynomial.monomial δ 1 ∈ J
  rw [show I = Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : R)) '' S) from rfl,
    MvPolynomial.mem_ideal_span_monomial_image, hsupp₁, hJ_eq,
    MvPolynomial.mem_ideal_span_monomial_image, hsupp₂]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun α ↦ and_congr_right fun _ ↦
    forall_congr' fun v ↦ by
      rw [Finsupp.add_apply, Finsupp.tsub_apply, tsub_le_iff_right, add_comm]

private theorem squarefreeFamilyIdeal_eq_span {V k : Type u} [Field k] {r : ℕ}
    (m : Fin r → Finset V) :
    TauCeti.squarefreeFamilyIdeal (k := k) m =
      Ideal.span (Set.range fun t : Fin r ↦ MvPolynomial.squarefreeMonomial k (m t)) := rfl

/-- Exact colon of a `squarefreeFamilyIdeal` by a single squarefree monomial deletes `U` from
every generator's variable set. -/
theorem squarefreeFamilyIdeal_colon_squarefreeMonomial {V k : Type u} [Field k] [DecidableEq V]
    {r : ℕ} (m : Fin r → Finset V) (U : Finset V) :
    (TauCeti.squarefreeFamilyIdeal (k := k) m).colon
        ({MvPolynomial.squarefreeMonomial k U} : Set (MvPolynomial V k)) =
      TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ m t \ U) := by
  have hspan (m' : Fin r → Finset V) :
      TauCeti.squarefreeFamilyIdeal (k := k) m' =
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
          Set.range fun t : Fin r ↦ finsetExp (m' t)) := by
    rw [squarefreeFamilyIdeal_eq_span]; congr 1; ext f
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact exists_congr fun t ↦ by rw [monomial_finsetExp_eq_squarefree]
  rw [hspan m, ← monomial_finsetExp_eq_squarefree, colon_span_monomial_image_singleton, hspan]
  congr 1; ext f
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, finsetExp_sdiff]

/-- Modular intersection of a `squarefreeFamilyIdeal` with a principal squarefree monomial ideal. -/
theorem squarefreeFamilyIdeal_inf_span_squarefreeMonomial {V k : Type u} [Field k] [DecidableEq V]
    {r : ℕ} (m : Fin r → Finset V) (U : Finset V) :
    TauCeti.squarefreeFamilyIdeal (k := k) m ⊓
        Ideal.span {MvPolynomial.squarefreeMonomial k U} =
      Ideal.span {MvPolynomial.squarefreeMonomial k U} *
        TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ m t \ U) := by
  rw [← monomial_finsetExp_eq_squarefree,
    (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m).inf_span_monomial (finsetExp U),
    monomial_finsetExp_eq_squarefree, squarefreeFamilyIdeal_colon_squarefreeMonomial]

/-- Dropping redundant (superset) generators preserves `squarefreeFamilyIdeal`. -/
theorem squarefreeFamilyIdeal_eq_of_cover {V k : Type u} [Field k]
    {r₁ r₂ : ℕ} (m₁ : Fin r₁ → Finset V) (m₂ : Fin r₂ → Finset V)
    (h12 : ∀ t₁ : Fin r₁, ∃ t₂ : Fin r₂, m₂ t₂ ⊆ m₁ t₁)
    (h21 : ∀ t₂ : Fin r₂, ∃ t₁ : Fin r₁, m₁ t₁ ⊆ m₂ t₂) :
    TauCeti.squarefreeFamilyIdeal (k := k) m₁ = TauCeti.squarefreeFamilyIdeal (k := k) m₂ := by
  classical
  have hsub {a b : ℕ} (ma : Fin a → Finset V) (mb : Fin b → Finset V)
      (h : ∀ ta : Fin a, ∃ tb : Fin b, mb tb ⊆ ma ta) :
      TauCeti.squarefreeFamilyIdeal (k := k) ma ≤ TauCeti.squarefreeFamilyIdeal (k := k) mb := by
    rw [squarefreeFamilyIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨ta, rfl⟩
    obtain ⟨tb, htb⟩ := h ta
    dsimp only
    rw [← monomial_finsetExp_eq_squarefree]
    exact MvPolynomial.monomial_one_mem_of_le ((finsetExp_le_iff_subset _ _).mpr htb)
      (by rw [monomial_finsetExp_eq_squarefree]; exact Ideal.subset_span ⟨tb, rfl⟩)
  exact le_antisymm (hsub m₁ m₂ h12) (hsub m₂ m₁ h21)

end SquarefreeCalculus

/-! ### 2. Polarization of weighted edge ideals -/

section PolarizeWeightedEdge

/-- The polarized variable finset associated to a single directed arc `(u, v)` under bound `b`:
`{⟨u, 0⟩} ∪ {⟨v, j⟩ | j.val < w v}`. -/
@[expose] noncomputable def arcPolarFinset {V : Type*} [DecidableEq V] (b w : V → ℕ) (u v : V) :
    Finset (MvPolynomial.PolarVar b) :=
  let hv0 : 0 < max 1 (b u) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (b u))
  insert ⟨u, ⟨0, hv0⟩⟩
    ((Finset.univ : Finset (Fin (max 1 (b v)))).filter (fun j ↦ j.val < w v) |>.map
      ⟨fun j ↦ ⟨v, j⟩, fun _ _ h ↦ by cases h; rfl⟩)

theorem mem_arcPolarFinset_iff {V : Type*} [DecidableEq V] {b w : V → ℕ} {u v : V}
    {p : MvPolynomial.PolarVar b} :
    p ∈ arcPolarFinset b w u v ↔
      (p.1 = u ∧ p.2.val = 0) ∨ (p.1 = v ∧ p.2.val < w v) := by
  rcases p with ⟨x, j⟩
  simp only [arcPolarFinset, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨j', hj', heq⟩)
    · cases h; exact Or.inl ⟨rfl, rfl⟩
    · cases heq; exact Or.inr ⟨rfl, hj'⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · left; congr 1; exact Fin.ext hj
    · right; exact ⟨j, hj, rfl⟩

theorem finsetExp_arcPolarFinset_eq {V : Type*} [DecidableEq V] {b w : V → ℕ} {u v : V}
    (hne : u ≠ v) :
    finsetExp (arcPolarFinset b w u v) =
      MvPolynomial.polarizeExponent b (MvPolynomial.weightedEdgeExponent w u v) := by
  ext ⟨x, j⟩
  simp only [finsetExp_apply, mem_arcPolarFinset_iff, MvPolynomial.polarizeExponent_apply,
    MvPolynomial.weightedEdgeExponent_apply]
  by_cases hxu : x = u
  · subst hxu
    have hxv : v ≠ x := hne.symm
    have hfalse : ¬ (x = v ∧ j.val < w v) := fun h ↦ hne h.1
    simp only [true_and, hxv, ↓reduceIte, add_zero, hfalse, or_false]
    split_ifs <;> first | rfl | omega
  · by_cases hxv : x = v
    · subst hxv
      simp only [hxu, false_and, true_and, false_or, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    · have hux : u ≠ x := fun h ↦ hxu h.symm
      have hvx : v ≠ x := fun h ↦ hxv h.symm
      simp only [hxu, hxv, hux, hvx, false_and, or_self, ↓reduceIte, add_zero]
      split_ifs <;> first | rfl | omega

/-- `polarizeIdeal k b (weightedEdgeIdeal k D w)` equals the `squarefreeFamilyIdeal` indexed by
any equivalence `e : Fin r ≃ {p : V × V // D.Adj p.1 p.2}`. -/
theorem polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily {V k : Type u} [Field k] [DecidableEq V]
    {D : Digraph V} (hor : D.IsLoopless) (b w : V → ℕ)
    {r : ℕ} (e : Fin r ≃ {p : V × V // D.Adj p.1 p.2}) :
    MvPolynomial.polarizeIdeal k b (MvPolynomial.weightedEdgeIdeal k D w) =
      TauCeti.squarefreeFamilyIdeal (k := k)
        (fun t ↦ arcPolarFinset b w (e t).1.1 (e t).1.2) := by
  rw [MvPolynomial.weightedEdgeIdeal_eq_span_monomial, MvPolynomial.polarizeIdeal_span_monomial,
    squarefreeFamilyIdeal_eq_span]
  congr 1; ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨α, ⟨u, v, huv, rfl⟩, rfl⟩
    let t : Fin r := e.symm ⟨(u, v), huv⟩
    refine ⟨t, ?_⟩
    have het : (e t).1 = (u, v) := by simp [t]
    have hne : u ≠ v := hor.ne_of_adj huv
    rw [← monomial_finsetExp_eq_squarefree, het, finsetExp_arcPolarFinset_eq hne]
  · rintro ⟨t, rfl⟩
    let p := (e t).1
    have hp : D.Adj p.1 p.2 := (e t).2
    have hne : p.1 ≠ p.2 := hor.ne_of_adj hp
    refine ⟨MvPolynomial.weightedEdgeExponent w p.1 p.2, ⟨p.1, p.2, hp, rfl⟩, ?_⟩
    rw [← monomial_finsetExp_eq_squarefree, finsetExp_arcPolarFinset_eq hne]

end PolarizeWeightedEdge

/-! ### 3. Section 2 paper preliminaries on graded invariants -/

section Section2Preliminaries

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- **Lemma 2.2** (`lem:1`, Francisco–Hà–Van Tuyl Corollary 2.7): if `J` and `K` are monomial
ideals such that every minimal generator of `J` is divisible by `x_v` and not in `K`, every
minimal generator of `K` avoids `x_v`, and `J` has a `d₀`-linear resolution, then `J ⊔ K` is a
Betti splitting into `J` and `K`. -/
theorem lem_1_bettiSplitting {V k : Type u} [Field k] [Finite V]
    {J K : Ideal (MvPolynomial V k)}
    (hJmon : MvPolynomial.IsMonomialIdeal J) (hKmon : MvPolynomial.IsMonomialIdeal K)
    {v : V} {d₀ : ℤ}
    (hJvar : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, 1 ≤ α v)
    (hJnotK : ∀ α ∈ MvPolynomial.minimalMonomialExponents J, MvPolynomial.monomial α (1 : k) ∉ K)
    (hKvar : ∀ β ∈ MvPolynomial.minimalMonomialExponents K, β v = 0)
    (hJlin : ∀ (i : ℕ) (j : ℤ),
      TauCeti.polyBetti (TauCeti.ofIdealObj V k J
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hJmon)) i j ≠ 0 →
        j = d₀ + i) :
    TauCeti.IsBettiSplitting (J ⊔ K) J K
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k (hJmon.sup hKmon))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hJmon)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hKmon) :=
  TauCeti.isBettiSplitting_of_monomial_var_linear hJmon hKmon hJvar hJnotK hKvar hJlin

/-- **Lemma 2.2** (principal-monomial specialization of `lem_1_bettiSplitting`): a single
monomial generator divisible by `x_v` splits off from any monomial ideal `K` whose minimal
generators avoid `x_v`. -/
theorem lem_1_bettiSplitting_principal {V k : Type u} [Field k] [Finite V]
    {K : Ideal (MvPolynomial V k)} (hK : MvPolynomial.IsMonomialIdeal K)
    {α : V →₀ ℕ} (hαK : MvPolynomial.monomial α (1 : k) ∉ K) {v : V} (hαv : 1 ≤ α v)
    (hKv : ∀ β ∈ MvPolynomial.minimalMonomialExponents K, β v = 0) :
    TauCeti.IsBettiSplitting
      (Ideal.span {MvPolynomial.monomial α (1 : k)} ⊔ K)
      (Ideal.span {MvPolynomial.monomial α (1 : k)}) K
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        ((TauCeti.isMonomialIdeal_span_singleton_monomial (k := k) α).sup hK))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_span_singleton_monomial (k := k) α))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hK) :=
  TauCeti.isBettiSplitting_of_principal_monomial_var hK hαK hαv hKv

/-- **Corollary 2.3** (`cor:1`): regularity and projective dimension formulas from a Betti
splitting. -/
theorem cor_1_bettiSplitting_reg_pd {V k : Type u} [Field k] [Finite V]
    {I J K : Ideal (MvPolynomial V k)}
    {hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)}
    {hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade V k)}
    {hK : K.IsHomogeneous (TauCeti.mvPolynomialGrade V k)}
    (h : TauCeti.IsBettiSplitting I J K hI hJ hK) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) =
        max (max (TauCeti.polyReg (TauCeti.ofIdealObj V k J hJ))
            (TauCeti.polyReg (TauCeti.ofIdealObj V k K hK)))
          (TauCeti.polyReg (TauCeti.ofIdealObj V k (J ⊓ K) (hJ.inf hK)) + (-1 : ℤ)) ∧
      TauCeti.polyPd (TauCeti.ofIdealObj V k I hI) =
        max (max (TauCeti.polyPd (TauCeti.ofIdealObj V k J hJ))
            (TauCeti.polyPd (TauCeti.ofIdealObj V k K hK)))
          (TauCeti.polyPd (TauCeti.ofIdealObj V k (J ⊓ K) (hJ.inf hK)) + 1) :=
  ⟨h.polyReg_eq, h.polyPd_eq⟩

/-- **Lemma 2.4** (`lem:2`, Hà–Trung Lemma 1.3): ideal/quotient projective dimension and
regularity shift for nonzero proper homogeneous ideals. -/
theorem lem_2_ideal_quotient_shift {V k : Type u} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k I hI) + 1 =
        TauCeti.polyPd (TauCeti.quotientIdealObj V k I hI) ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj V k I hI) + 1 =
        TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) :=
  ⟨TauCeti.polyPd_ofIdealObj_add_one hI hIbot hItop,
    TauCeti.polyReg_quotientIdealObj_add_one hI hIbot hItop⟩

/-- **Lemma 2.5** (`lem:3`, Hà–Van Tuyl Lemmas 2.2 & 3.2): disjoint-variable quotient sum
formulas. -/
theorem lem_3_disjointSum_quotient {V₁ V₂ k : Type u} [Field k] [Finite V₁] [Finite V₂]
    (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ k))
    (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V₂ k)) :
    TauCeti.polyPd (TauCeti.quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
          (TauCeti.isHomogeneous_map_rename Sum.inr hI₂))) =
        TauCeti.polyPd (TauCeti.quotientIdealObj V₁ k I₁ hI₁) +
          TauCeti.polyPd (TauCeti.quotientIdealObj V₂ k I₂ hI₂) ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
          (TauCeti.isHomogeneous_map_rename Sum.inr hI₂))) =
        TauCeti.polyReg (TauCeti.quotientIdealObj V₁ k I₁ hI₁) +
          TauCeti.polyReg (TauCeti.quotientIdealObj V₂ k I₂ hI₂) :=
  ⟨TauCeti.polyPd_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂,
    TauCeti.polyReg_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂⟩

/-- **Lemma 2.6** (`lem:4`, Zhu Lemma 3.1): disjoint-variable ideal sum formulas. -/
theorem lem_4_disjointSum_ideal {V₁ V₂ k : Type u} [Field k] [Finite V₁] [Finite V₂]
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ k))
    (hI₁bot : I₁ ≠ ⊥) (hI₁top : I₁ ≠ ⊤)
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V₂ k))
    (hI₂bot : I₂ ≠ ⊥) (hI₂top : I₂ ≠ ⊤) :
    TauCeti.polyPd (TauCeti.ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
          (TauCeti.isHomogeneous_map_rename Sum.inr hI₂))) =
        TauCeti.polyPd (TauCeti.ofIdealObj V₁ k I₁ hI₁) +
          TauCeti.polyPd (TauCeti.ofIdealObj V₂ k I₂ hI₂) + 1 ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
          (TauCeti.isHomogeneous_map_rename Sum.inr hI₂))) + 1 =
        TauCeti.polyReg (TauCeti.ofIdealObj V₁ k I₁ hI₁) +
          TauCeti.polyReg (TauCeti.ofIdealObj V₂ k I₂ hI₂) :=
  ⟨TauCeti.polyPd_ofIdealObj_disjointSum hI₁ hI₁bot hI₁top hI₂ hI₂bot hI₂top,
    TauCeti.polyReg_ofIdealObj_disjointSum hI₁ hI₁bot hI₁top hI₂ hI₂bot hI₂top⟩

/-- **Lemma 2.7** (`lem:5`): multiplication by a monic monomial `monomial γ 1` shifts
`polyReg` by `γ.degree` and preserves `polyPd`. -/
theorem lem_5_mul_monomial {V k : Type u} [Field k] [Finite V]
    (γ : V →₀ ℕ) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hJ : (Ideal.span {MvPolynomial.monomial γ (1 : k)}).IsHomogeneous
      (TauCeti.mvPolynomialGrade V k))
    (hJI : (Ideal.span {MvPolynomial.monomial γ (1 : k)} * I).IsHomogeneous
      (TauCeti.mvPolynomialGrade V k)) :
    TauCeti.polyReg
        (TauCeti.ofIdealObj V k (Ideal.span {MvPolynomial.monomial γ (1 : k)}) hJ) =
        (γ.degree : WithBot ℤ) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj V k
        (Ideal.span {MvPolynomial.monomial γ (1 : k)} * I) hJI) =
        TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) + (γ.degree : WithBot ℤ) ∧
      TauCeti.polyPd (TauCeti.ofIdealObj V k
        (Ideal.span {MvPolynomial.monomial γ (1 : k)} * I) hJI) =
        TauCeti.polyPd (TauCeti.ofIdealObj V k I hI) := by
  have hu : MvPolynomial.monomial γ (1 : k) ∈ TauCeti.mvPolynomialGrade V k (γ.degree : ℤ) :=
    TauCeti.monomial_mem_mvPolynomialGrade V k γ 1
  have hu0 : MvPolynomial.monomial γ (1 : k) ≠ 0 :=
    MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  exact ⟨TauCeti.polyReg_ofIdealObj_span_singleton hu hu0 hJ,
    TauCeti.polyReg_ofIdealObj_mul_singleton hu hu0 hI hJI,
    TauCeti.polyPd_ofIdealObj_mul_singleton hu hu0 hI hJI⟩

/-- **Lemma 2.10** (`lem:6`, Herzog–Hibi Corollary 1.6.3): polarization invariance of graded Betti
numbers, regularity, and projective dimension. -/
theorem lem_6_polarization_invariance {V k : Type u} [Field k] [Finite V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v, α v ≤ max 1 (b v)) :
    (∀ (i : ℕ) (j : ℤ),
      TauCeti.polyBetti (TauCeti.ofIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (TauCeti.isHomogeneous_polarizeIdeal b I)) i j =
      TauCeti.polyBetti (TauCeti.ofIdealObj V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) i j) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (TauCeti.isHomogeneous_polarizeIdeal b I)) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) ∧
      TauCeti.polyPd (TauCeti.ofIdealObj (MvPolynomial.PolarVar b) k
        (MvPolynomial.polarizeIdeal k b I) (TauCeti.isHomogeneous_polarizeIdeal b I)) =
      TauCeti.polyPd (TauCeti.ofIdealObj V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) :=
  ⟨TauCeti.polyBetti_ofIdealObj_polarizeIdeal b hI hb,
    TauCeti.polyReg_ofIdealObj_polarizeIdeal b hI hb,
    TauCeti.polyPd_ofIdealObj_polarizeIdeal b hI hb⟩

/-- **Lemma 2.11** (`lem:7`, Hà–Trung Lemmas 1.1 & 1.2): short-exact-sequence regularity and
projective dimension middle bounds. -/
theorem lem_7_ses_bounds {V k : Type u} [Field k] [Finite V]
    {S : CategoryTheory.ShortComplex (TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k))}
    [Module.Finite (MvPolynomial V k) S.X₁] [Module.Finite (MvPolynomial V k) S.X₂]
    [Module.Finite (MvPolynomial V k) S.X₃] (hS : S.ShortExact) :
    TauCeti.polyReg S.X₂ ≤ max (TauCeti.polyReg S.X₁) (TauCeti.polyReg S.X₃) ∧
      TauCeti.polyPd S.X₂ ≤ max (TauCeti.polyPd S.X₁) (TauCeti.polyPd S.X₃) :=
  ⟨TauCeti.polyReg_X₂_le hS, TauCeti.polyPd_X₂_le hS⟩

end Section2Preliminaries

/-! ### 4. Digraph union (`def:2`) and unicyclic structural predicates -/

section UnicyclicStructures

/-- **Definition 3.1** (`def:2`): union of a finite family of digraphs on a shared vertex type
`V` (or ambient extension of subdigraphs on subsets of `V`). -/
@[expose] def digraphUnion {V ι : Type*} (D : ι → Digraph V) : Digraph V where
  Adj u v := ∃ i, (D i).Adj u v

theorem digraphUnion_def {V ι : Type*} (D : ι → Digraph V) :
    digraphUnion D = ⟨fun u v ↦ ∃ i, (D i).Adj u v⟩ := rfl

@[simp]
theorem digraphUnion_adj {V ι : Type*} (D : ι → Digraph V) (u v : V) :
    (digraphUnion D).Adj u v ↔ ∃ i, (D i).Adj u v := Iff.rfl

theorem isOriented_digraphUnion {V ι : Type*} {D : ι → Digraph V}
    (hcompat : ∀ i j u v, (D i).Adj u v → ¬ (D j).Adj v u) :
    (digraphUnion D).IsOriented := fun _ _ ⟨i, hij⟩ ⟨j, hji⟩ ↦ hcompat i j _ _ hij hji

/-- A finite digraph `D` on `V` is a **directed cycle** (the paper's "oriented cycle" per
`main.tex:717-718`: each vertex dominates its successor in the cyclic sequence) if `|V| ≥ 3` and
`D` is isomorphic to `x_0 → x_1 → ⋯ → x_{n-1} → x_0`. -/
@[expose] def IsDirectedCycle {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  3 ≤ Fintype.card V ∧
    ∃ e : V ≃ ZMod (Fintype.card V), ∀ u v : V, D.Adj u v ↔ e v = e u + 1

theorem isDirectedCycle_def {V : Type*} [Fintype V] (D : Digraph V) :
    IsDirectedCycle D =
      (3 ≤ Fintype.card V ∧
        ∃ e : V ≃ ZMod (Fintype.card V), ∀ u v : V, D.Adj u v ↔ e v = e u + 1) := rfl

theorem IsDirectedCycle.isOriented {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsDirectedCycle D) : D.IsOriented := by
  rcases h with ⟨h3, e, he⟩
  intro u v huv hvu
  have h1 : e v = e u + 1 := (he u v).mp huv
  have h2 : e u = e v + 1 := (he v u).mp hvu
  have hzero : ((2 : ℕ) : ZMod (Fintype.card V)) = 0 := by
    have heq : e u = e u + ((2 : ℕ) : ZMod (Fintype.card V)) := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← add_assoc, ← h1, ← h2]
    exact add_left_cancel (a := e u) (by simpa [add_zero] using heq.symm)
  have hne : ((2 : ℕ) : ZMod (Fintype.card V)) ≠ 0 := fun hz ↦ by
    have : NeZero (Fintype.card V) := ⟨by omega⟩
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  exact hne hzero

theorem IsDirectedCycle.isLoopless {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsDirectedCycle D) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- Deleting all arcs with both endpoints inside `C : Finset V` from `D`. -/
@[expose] def deleteSetArcs {V : Type*} (D : Digraph V) (C : Finset V) : Digraph V where
  Adj u v := D.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C)

theorem deleteSetArcs_def {V : Type*} (D : Digraph V) (C : Finset V) :
    deleteSetArcs D C = ⟨fun u v ↦ D.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C)⟩ := rfl

@[simp]
theorem deleteSetArcs_adj {V : Type*} (D : Digraph V) (C : Finset V) (u v : V) :
    (deleteSetArcs D C).Adj u v ↔ D.Adj u v ∧ ¬ (u ∈ C ∧ v ∈ C) := Iff.rfl

/-- **Connected vertex-weighted oriented unicyclic structure** of `thm:3`: `D` contains a directed
cycle on `C : Finset V` (`|C| ≥ 3`) and removing the cycle's arcs leaves a rooted forest `F` whose
sources are precisely `C`. -/
@[expose] def IsAttachedUnicyclic {V : Type*} (D : Digraph V) (C : Finset V) : Prop :=
  3 ≤ C.card ∧
    (∃ e : C ≃ ZMod C.card, ∀ u v : C, D.Adj u.1 v.1 ↔ e v = e u + 1) ∧
    (deleteSetArcs D C).IsRootedForest ∧
    (∀ c ∈ C, (deleteSetArcs D C).IsSource c) ∧
    (∀ v : V, v ∉ C → ¬ (deleteSetArcs D C).IsSource v)

theorem isAttachedUnicyclic_def {V : Type*} (D : Digraph V) (C : Finset V) :
    IsAttachedUnicyclic D C =
      (3 ≤ C.card ∧
        (∃ e : C ≃ ZMod C.card, ∀ u v : C, D.Adj u.1 v.1 ↔ e v = e u + 1) ∧
        (deleteSetArcs D C).IsRootedForest ∧
        (∀ c ∈ C, (deleteSetArcs D C).IsSource c) ∧
        (∀ v : V, v ∉ C → ¬ (deleteSetArcs D C).IsSource v)) := rfl

/-- **General oriented unicyclic graph structure** of `thm:4` and `cor:3`: among the weakly
connected components `D.WCC`, one component satisfies `IsAttachedUnicyclic` and all remaining
components are nontrivial rooted trees (at least one arc). -/
@[expose] def IsOrientedUnicyclic {V : Type*} (D : Digraph V) : Prop :=
  ∃ W₀ : D.WCC,
    (∃ C : Finset W₀.carrier, IsAttachedUnicyclic (D.induce W₀.carrier) C) ∧
    ∀ W : D.WCC, W ≠ W₀ →
      (D.induce W.carrier).IsRootedTree ∧
        ∃ u v : W.carrier, (D.induce W.carrier).Adj u v

theorem isOrientedUnicyclic_def {V : Type*} (D : Digraph V) :
    IsOrientedUnicyclic D =
      (∃ W₀ : D.WCC,
        (∃ C : Finset W₀.carrier, IsAttachedUnicyclic (D.induce W₀.carrier) C) ∧
        ∀ W : D.WCC, W ≠ W₀ →
          (D.induce W.carrier).IsRootedTree ∧
            ∃ u v : W.carrier, (D.induce W.carrier).Adj u v) := rfl

end UnicyclicStructures

end Papers.arxiv_2309_10317
