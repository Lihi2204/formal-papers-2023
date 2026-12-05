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

public import Papers.arxiv_2309_10317.MainResults

/-!
# Squarefree Betti-Splitting and Block-Decomposition Helpers for Concrete Graphs

This module provides reusable squarefree Betti-splitting, disjoint-block Künneth evaluation, and
decidable arc-list digraph enumeration lemmas inside `Papers.arxiv_2309_10317` used to certify
the worked examples (Examples 2.9, 3.7, 3.8, 3.9) and non-vacuity witnesses.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2309_10317

universe u

section ExampleCalculus

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem squarefreeFamilyIdeal_eq_span {V k : Type u} [Field k] {r : ℕ}
    (m : Fin r → Finset V) :
    TauCeti.squarefreeFamilyIdeal (k := k) m =
      Ideal.span (Set.range fun t : Fin r ↦ MvPolynomial.squarefreeMonomial k (m t)) := rfl

private theorem polyReg_of_ideal_eq_ex {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyReg_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private theorem polyPd_of_ideal_eq_ex {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyPd (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyPd_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

/-- Computable `Finset` representation of `arcPolarFinset` for `decide` proofs. -/
@[expose] def arcPolarFinsetComp {V : Type*} [DecidableEq V] (b w : V → ℕ) (u v : V) :
    Finset (MvPolynomial.PolarVar b) :=
  let hv0 : 0 < max 1 (b u) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (b u))
  insert ⟨u, ⟨0, hv0⟩⟩
    ((Finset.univ : Finset (Fin (max 1 (b v)))).filter (fun j ↦ j.val < w v) |>.map
      ⟨fun j ↦ ⟨v, j⟩, fun _ _ h ↦ by cases h; rfl⟩)

/-- Equality between `arcPolarFinset` and its computable counterpart `arcPolarFinsetComp`. -/
theorem arcPolarFinset_eq_comp {V : Type*} [DecidableEq V] (b w : V → ℕ) (u v : V) :
    arcPolarFinset b w u v = arcPolarFinsetComp b w u v := by
  ext ⟨x, j⟩
  rw [mem_arcPolarFinset_iff]
  simp only [arcPolarFinsetComp, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · left; congr 1; exact Fin.ext hj
    · right; exact ⟨j, hj, rfl⟩
  · rintro (h | ⟨j', hj', heq⟩)
    · cases h; exact Or.inl ⟨rfl, rfl⟩
    · cases heq; exact Or.inr ⟨rfl, hj'⟩

private def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv a := by simp

/-- Lift an adjacency relation matching `Fin n` cyclic shift via `e₀ : α ≃ Fin n` to `ZMod m`. -/
theorem exists_zmodEquiv_adj {α : Type*} {R : α → α → Prop} {n m : ℕ} [NeZero n]
    (hnm : m = n) (h3 : 3 ≤ n) (e₀ : α ≃ Fin n)
    (hadj : ∀ i j : Fin n, R (e₀.symm i) (e₀.symm j) ↔ j = i + 1) :
    ∃ e : α ≃ ZMod m, ∀ u v : α, R u v ↔ e v = e u + 1 := by
  let e : α ≃ ZMod m :=
    (e₀.trans (finZModEquiv n)).trans (ZMod.ringEquivCongr hnm.symm).toEquiv
  refine ⟨e, fun u v ↦ ?_⟩
  have h1 : R u v ↔ R (e₀.symm (e₀ u)) (e₀.symm (e₀ v)) := by simp
  rw [h1, hadj]
  have hfin1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hadd : (e u : ZMod m) + 1 =
      (ZMod.ringEquivCongr hnm.symm) (finZModEquiv n (e₀ u + 1)) := by
    simp only [e, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
    rw [← map_one (ZMod.ringEquivCongr hnm.symm), ← map_add (ZMod.ringEquivCongr hnm.symm)]
    congr 1
    simp only [finZModEquiv, Equiv.coe_fn_mk, Fin.val_add, hfin1]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  rw [hadd]
  change _ ↔ (ZMod.ringEquivCongr hnm.symm) (finZModEquiv n (e₀ v)) =
    (ZMod.ringEquivCongr hnm.symm) (finZModEquiv n (e₀ u + 1))
  rw [EquivLike.apply_eq_iff_eq, (finZModEquiv n).apply_eq_iff_eq]

/-- Boolean adjacency predicate induced by an indexed arc list on `Fin n`. -/
@[expose] def arcsAdjBool {n r : ℕ} (arcs : Fin r → Fin n × Fin n) (u v : Fin n) : Bool :=
  (List.finRange r).any fun t ↦ decide (arcs t = (u, v))

theorem arcsAdjBool_iff {n r : ℕ} (arcs : Fin r → Fin n × Fin n) (u v : Fin n) :
    arcsAdjBool arcs u v = true ↔ ∃ t : Fin r, arcs t = (u, v) := by
  simp [arcsAdjBool, List.any_eq_true]

theorem arcsAdjBool_arcCount {n r : ℕ} {D : Digraph (Fin n)} (arcs : Fin r → Fin n × Fin n)
    (hinj : Function.Injective arcs)
    (hadj : ∀ u v : Fin n, D.Adj u v ↔ arcsAdjBool arcs u v = true) :
    D.arcCount = r := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  refine (Finset.card_bij (fun t _ ↦ arcs t) (fun t _ ↦ ?_) (fun _ _ _ _ h ↦ hinj h)
    (fun p hp ↦ ?_)).symm.trans (Fintype.card_fin r)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hadj _ _).mpr ((arcsAdjBool_iff arcs _ _).mpr ⟨t, rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨t, ht⟩ := (arcsAdjBool_iff arcs p.1 p.2).mp ((hadj p.1 p.2).mp hp)
    exact ⟨t, Finset.mem_univ t, ht⟩

/-- Equivalence between `Fin r` and `{p // D.Adj p.1 p.2}` for an injective arc list. -/
noncomputable def arcsEquiv {n r : ℕ} {D : Digraph (Fin n)} (arcs : Fin r → Fin n × Fin n)
    (hinj : Function.Injective arcs)
    (hadj : ∀ u v : Fin n, D.Adj u v ↔ arcsAdjBool arcs u v = true) :
    Fin r ≃ {p : Fin n × Fin n // D.Adj p.1 p.2} where
  toFun t := ⟨arcs t, (hadj _ _).mpr ((arcsAdjBool_iff arcs _ _).mpr ⟨t, rfl⟩)⟩
  invFun p := by
    classical
    exact Classical.choose ((arcsAdjBool_iff arcs p.1.1 p.1.2).mp ((hadj _ _).mp p.2))
  left_inv t := by
    classical
    exact hinj (Classical.choose_spec ((arcsAdjBool_iff arcs (arcs t).1 (arcs t).2).mp
      ((hadj _ _).mp ((hadj _ _).mpr ((arcsAdjBool_iff arcs _ _).mpr ⟨t, rfl⟩)))))
  right_inv p := by
    classical
    rcases p with ⟨⟨u, v⟩, huv⟩
    exact Subtype.ext (Classical.choose_spec ((arcsAdjBool_iff arcs u v).mp ((hadj u v).mp huv)))

/-- Projection of `arcsEquiv arcs hinj hadj t` onto its underlying arc pair equals `arcs t`. -/
@[simp]
theorem arcsEquiv_apply_fst {n r : ℕ} {D : Digraph (Fin n)} (arcs : Fin r → Fin n × Fin n)
    (hinj : Function.Injective arcs)
    (hadj : ∀ u v : Fin n, D.Adj u v ↔ arcsAdjBool arcs u v = true) (t : Fin r) :
    (arcsEquiv arcs hinj hadj t).1 = arcs t := by
  dsimp [arcsEquiv]

/-- Express the weighted edge ideal of an arc-enumerated digraph as the span of its arc monomials.
-/
theorem weightedEdgeIdeal_eq_span_arcs {n r : ℕ} {k : Type u} [CommSemiring k]
    {D : Digraph (Fin n)} (arcs : Fin r → Fin n × Fin n) (w : Fin n → ℕ)
    (hadj : ∀ u v : Fin n, D.Adj u v ↔ arcsAdjBool arcs u v = true) :
    MvPolynomial.weightedEdgeIdeal k D w =
      Ideal.span (Set.range fun t : Fin r ↦
        MvPolynomial.weightedEdgeMonomial k w (arcs t).1 (arcs t).2) := by
  rw [MvPolynomial.weightedEdgeIdeal_def]
  congr 1; ext m
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    obtain ⟨t, ht⟩ := (arcsAdjBool_iff arcs u v).mp ((hadj u v).mp huv)
    exact ⟨t, by rw [ht]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(arcs t).1, (arcs t).2, (hadj _ _).mpr ((arcsAdjBool_iff arcs _ _).mpr ⟨t, rfl⟩), rfl⟩

/-- Bound every minimal monomial exponent of `weightedEdgeIdeal k D w` by `max 1 (w v)`. -/
theorem weightedEdge_minimalExponents_le {V k : Type u} [Field k]
    {D : Digraph V} (hor : D.IsOriented) {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) :
    ∀ α ∈ MvPolynomial.minimalMonomialExponents (MvPolynomial.weightedEdgeIdeal k D w),
      ∀ v : V, α v ≤ max 1 (w v) := by
  classical
  rw [MvPolynomial.minimalMonomialExponents_weightedEdgeIdeal k hor hw]
  rintro α ⟨u, v, huv, rfl⟩ z
  have hne : u ≠ v := hor.isLoopless.ne_of_adj huv
  rw [MvPolynomial.weightedEdgeExponent_apply]
  by_cases huz : u = z <;> by_cases hvz : v = z
  · exact absurd (huz.trans hvz.symm) hne
  · simp only [huz, hvz, ↓reduceIte, add_zero, le_max_iff, le_refl, true_or]
  · simp only [huz, hvz, ↓reduceIte, zero_add, le_max_iff, le_refl, or_true]
  · simp [huz, hvz]

/-- Any finite simple graph with at most two edges is acyclic. -/
theorem isAcyclic_of_card_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card G.edgeSet ≤ 2) : G.IsAcyclic := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite G.edgeSet
  classical
  intro a c hc
  have h3 : 3 ≤ c.edges.length := by simpa using hc.three_le_length
  have hnodup := hc.edges_nodup
  have hsub : c.edges.toFinset ⊆ G.edgeSet.toFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact Set.mem_toFinset.mpr (c.edges_subset_edgeSet he)
  have hlen : c.edges.length = c.edges.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
  have hle := Finset.card_le_card hsub
  have hcard' : G.edgeSet.toFinset.card ≤ 2 := by
    rwa [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]
  omega

/-- A nonempty finite family of squarefree monomials generates a nonzero ideal. -/
theorem squarefreeFamilyIdeal_ne_bot {V k : Type u} [Field k] {r : ℕ} (hr : 1 ≤ r)
    (m : Fin r → Finset V) : TauCeti.squarefreeFamilyIdeal (k := k) m ≠ ⊥ := by
  intro hbot
  have hmem : MvPolynomial.monomial (finsetExp (m ⟨0, hr⟩)) (1 : k) ∈
      TauCeti.squarefreeFamilyIdeal (k := k) m := by
    rw [monomial_finsetExp_eq_squarefree, squarefreeFamilyIdeal_eq_span]
    exact Ideal.subset_span ⟨⟨0, hr⟩, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero hmem

/-- A family of nonempty finite variable sets generates a proper squarefree monomial ideal. -/
theorem squarefreeFamilyIdeal_ne_top {V k : Type u} [Field k] {r : ℕ}
    (m : Fin r → Finset V) (hne : ∀ t, (m t).Nonempty) :
    TauCeti.squarefreeFamilyIdeal (k := k) m ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial V k) ∈ TauCeti.squarefreeFamilyIdeal (k := k) m :=
    htop ▸ Submodule.mem_top
  rw [squarefreeFamilyIdeal_eq_span] at h1
  have hle : Ideal.span (Set.range fun t : Fin r ↦ MvPolynomial.squarefreeMonomial k (m t)) ≤
      RingHom.ker (MvPolynomial.constantCoeff (σ := V) (R := k)) := by
    rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.squarefreeMonomial_def, map_prod]
    obtain ⟨v, hv⟩ := hne t
    exact Finset.prod_eq_zero hv (MvPolynomial.constantCoeff_X (R := k) v)
  have hker : MvPolynomial.constantCoeff (1 : MvPolynomial V k) = 0 :=
    RingHom.mem_ker.mp (hle h1)
  simp at hker

/-- Regularity and projective dimension of a single-generator squarefree monomial ideal. -/
theorem squarefreeFamilyIdeal_one_reg_pd {V k : Type u} [Field k] [Finite V]
    (m : Fin 1 → Finset V) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m))) =
      (((m 0).card : ℤ) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m))) = 0 := by
  have heq : TauCeti.squarefreeFamilyIdeal (k := k) m =
      Ideal.span {MvPolynomial.monomial (finsetExp (m 0)) (1 : k)} := by
    rw [squarefreeFamilyIdeal_eq_span]
    congr 1; ext f
    simp [Fin.exists_fin_one, monomial_finsetExp_eq_squarefree, eq_comm]
  have hu : MvPolynomial.monomial (finsetExp (m 0)) (1 : k) ∈
      TauCeti.mvPolynomialGrade V k ((finsetExp (m 0)).degree : ℤ) :=
    TauCeti.monomial_mem_mvPolynomialGrade V k (finsetExp (m 0)) 1
  have hu0 : MvPolynomial.monomial (finsetExp (m 0)) (1 : k) ≠ 0 :=
    MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (TauCeti.isMonomialIdeal_span_singleton_monomial (k := k) (finsetExp (m 0)))
  refine ⟨?_, ?_⟩
  · rw [polyReg_of_ideal_eq_ex _ hhom heq, TauCeti.polyReg_ofIdealObj_span_singleton hu hu0 hhom,
      finsetExp_degree]
  · rw [polyPd_of_ideal_eq_ex _ hhom heq, TauCeti.polyPd_ofIdealObj_span_singleton hu hu0 hhom]

/-- Regularity and projective dimension for a squarefree family where every generator has a
private variable. -/
theorem squarefreeFamilyIdeal_privateVar_reg_pd {V k : Type u} [Field k] [Finite V]
    [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (m : Fin r → Finset V) (p : Fin r → V)
    (hpm : ∀ t, p t ∈ m t) (hpriv : ∀ s t, s ≠ t → p t ∉ m s) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m))) =
      ((((Finset.univ.biUnion m).card : ℤ) - (r : ℤ) + 1 : ℤ) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m))) =
      ((r - 1 : ℕ) : WithBot ℕ) := by
  have ⟨hpd, hreg⟩ := TauCeti.polyPd_and_polyReg_ofIdealObj_privateVarSquarefree (k := k)
    hr m p hpm hpriv
  exact ⟨hreg, hpd⟩

/-- Split off one generator `U` as a principal ideal `sup` summand from `squarefreeFamilyIdeal`.
-/
theorem squarefreeFamilyIdeal_eq_singleton_sup {V k : Type u} [Field k] {r_all r : ℕ}
    (m_all : Fin r_all → Finset V) (U : Finset V) (m : Fin r → Finset V)
    (h1 : ∀ t, m_all t = U ∨ ∃ s, m_all t = m s)
    (h2 : (∃ t, m_all t = U) ∧ ∀ s, ∃ t, m_all t = m s) :
    TauCeti.squarefreeFamilyIdeal (k := k) m_all =
      Ideal.span {MvPolynomial.monomial (finsetExp U) (1 : k)} ⊔
        TauCeti.squarefreeFamilyIdeal (k := k) m := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [squarefreeFamilyIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    dsimp only
    rcases h1 t with ht | ⟨s, hs⟩
    · rw [ht, ← monomial_finsetExp_eq_squarefree]
      exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · rw [hs]
      exact Ideal.mem_sup_right
        (by rw [squarefreeFamilyIdeal_eq_span]; exact Ideal.subset_span ⟨s, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ rfl
    obtain ⟨t, ht⟩ := h2.1
    rw [monomial_finsetExp_eq_squarefree, ← ht, squarefreeFamilyIdeal_eq_span]
    exact Ideal.subset_span ⟨t, rfl⟩
  · rw [squarefreeFamilyIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    dsimp only
    obtain ⟨t, ht⟩ := h2.2 s
    rw [← ht, squarefreeFamilyIdeal_eq_span]
    exact Ideal.subset_span ⟨t, rfl⟩

/-- Exact Betti-splitting update (`lem:1`, `cor:1`, `lem:5`) when splitting off a principal
squarefree generator `U` via a private variable `p ∈ U`. -/
theorem squarefreeFamilyIdeal_split_var {V k : Type u} [Field k] [Finite V] [DecidableEq V]
    {r_all r : ℕ} (m_all : Fin r_all → Finset V) (U : Finset V) (m : Fin r → Finset V)
    (hsplit_eq : TauCeti.squarefreeFamilyIdeal (k := k) m_all =
      Ideal.span {MvPolynomial.monomial (finsetExp U) (1 : k)} ⊔
        TauCeti.squarefreeFamilyIdeal (k := k) m)
    (p : V) (hpU : p ∈ U) (hp_not : ∀ t, p ∉ m t) (hU_not : ∀ t, ¬ m t ⊆ U)
    {rJ rL : ℤ} {pJ pL : ℕ}
    (hrJ : TauCeti.polyReg (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m))) = (rJ : WithBot ℤ))
    (hpJ : TauCeti.polyPd (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m))) = (pJ : WithBot ℕ))
    (hrL : TauCeti.polyReg (TauCeti.ofIdealObj V k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ m t \ U))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (rL : WithBot ℤ))
    (hpL : TauCeti.polyPd (TauCeti.ofIdealObj V k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ m t \ U))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (pL : WithBot ℕ)) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m_all)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m_all))) =
      ((max (max (U.card : ℤ) rJ) (rL + (U.card : ℤ) - 1) : ℤ) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m_all)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m_all))) =
      ((max pJ (pL + 1) : ℕ) : WithBot ℕ) := by
  let K : Ideal (MvPolynomial V k) := Ideal.span {MvPolynomial.monomial (finsetExp U) (1 : k)}
  let J : Ideal (MvPolynomial V k) := TauCeti.squarefreeFamilyIdeal (k := k) m
  let L : Ideal (MvPolynomial V k) := TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ m t \ U)
  have hJ_span : J = Ideal.span ((fun α ↦ MvPolynomial.monomial α (1 : k)) ''
      Set.range fun t ↦ finsetExp (m t)) := by
    rw [show J = TauCeti.squarefreeFamilyIdeal (k := k) m from rfl, squarefreeFamilyIdeal_eq_span]
    congr 1; ext f
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact exists_congr fun t ↦ by rw [monomial_finsetExp_eq_squarefree]
  have hαJ : MvPolynomial.monomial (finsetExp U) (1 : k) ∉ J := by
    intro hmem
    rw [hJ_span, MvPolynomial.mem_ideal_span_monomial_image] at hmem
    obtain ⟨_, ⟨t, rfl⟩, hle⟩ := hmem (finsetExp U) (by simp)
    exact hU_not t ((finsetExp_le_iff_subset _ _).mp hle)
  have hJp : ∀ β ∈ MvPolynomial.minimalMonomialExponents J, β p = 0 := fun β hβ ↦ by
    obtain ⟨t, ht⟩ := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
      hJ_span hβ
    rw [← ht, finsetExp_apply]
    exact ite_eq_right_iff.mpr fun hmem ↦ (hp_not t hmem).elim
  have hαp : 1 ≤ finsetExp U p := by simp [finsetExp_apply, hpU]
  have hJmon : MvPolynomial.IsMonomialIdeal J := TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m
  have hsplit := lem_1_bettiSplitting_principal (k := k) hJmon hαJ hαp hJp
  obtain ⟨hcor_reg, hcor_pd⟩ := cor_1_bettiSplitting_reg_pd hsplit
  have hKhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (TauCeti.isMonomialIdeal_span_singleton_monomial (finsetExp U))
  have hJhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hJmon
  have hLhom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal (fun t ↦ m t \ U))
  have hKLhom : (K * L).IsHomogeneous (TauCeti.mvPolynomialGrade V k) := hKhom.mul hLhom
  have hKJ_eq : K ⊓ J = K * L := by
    rw [inf_comm]
    simpa [K, J, L, monomial_finsetExp_eq_squarefree] using
      squarefreeFamilyIdeal_inf_span_squarefreeMonomial (k := k) m U
  have ⟨hreg_K, hreg_KL, hpd_KL⟩ := lem_5_mul_monomial (k := k) (finsetExp U) hLhom hKhom hKLhom
  have hreg_KJ : TauCeti.polyReg (TauCeti.ofIdealObj V k (K ⊓ J) (hKhom.inf hJhom)) =
      ((rL + (U.card : ℤ) : ℤ) : WithBot ℤ) := by
    rw [polyReg_of_ideal_eq_ex (hKhom.inf hJhom) hKLhom hKJ_eq, hreg_KL, hrL, finsetExp_degree]
    change (rL : WithBot ℤ) + (((U.card : ℤ)) : WithBot ℤ) = _
    rw [← WithBot.coe_add]
  have hpd_KJ : TauCeti.polyPd (TauCeti.ofIdealObj V k (K ⊓ J) (hKhom.inf hJhom)) =
      (pL : WithBot ℕ) := by
    rw [polyPd_of_ideal_eq_ex (hKhom.inf hJhom) hKLhom hKJ_eq, hpd_KL, hpL]
  have hK0 : TauCeti.polyPd (TauCeti.ofIdealObj V k K hKhom) = 0 := by
    have hu : MvPolynomial.monomial (finsetExp U) (1 : k) ∈
        TauCeti.mvPolynomialGrade V k ((finsetExp U).degree : ℤ) :=
      TauCeti.monomial_mem_mvPolynomialGrade V k (finsetExp U) 1
    have hu0 : MvPolynomial.monomial (finsetExp U) (1 : k) ≠ 0 :=
      MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
    exact TauCeti.polyPd_ofIdealObj_span_singleton hu hu0 hKhom
  refine ⟨?_, ?_⟩
  · rw [polyReg_of_ideal_eq_ex _ (hKhom.sup hJhom) hsplit_eq, hcor_reg, hreg_K, hrJ, hreg_KJ,
      finsetExp_degree]
    change max (max (((U.card : ℤ) : WithBot ℤ)) (rJ : WithBot ℤ))
        (((rL + (U.card : ℤ) : ℤ) : WithBot ℤ) + ((-1 : ℤ) : WithBot ℤ)) = _
    rw [← WithBot.coe_add, ← WithBot.coe_max, ← WithBot.coe_max, WithBot.coe_eq_coe]
    ring_nf
  · rw [polyPd_of_ideal_eq_ex _ (hKhom.sup hJhom) hsplit_eq, hcor_pd, hK0, hpJ, hpd_KJ]
    have h0le : ((0 : ℕ) : WithBot ℕ) ≤ (pJ : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have h1eq : (pL : WithBot ℕ) + (1 : WithBot ℕ) = ((pL + 1 : ℕ) : WithBot ℕ) := by
      rw [← Nat.cast_one, ← Nat.cast_add]
    change max (max ((0 : ℕ) : WithBot ℕ) (pJ : WithBot ℕ)) ((pL : WithBot ℕ) + 1) = _
    rw [max_eq_right h0le, h1eq]
    rcases le_total pJ (pL + 1) with hle | hle
    · have hle' : (pJ : WithBot ℕ) ≤ ((pL + 1 : ℕ) : WithBot ℕ) := WithBot.coe_le_coe.mpr hle
      rw [max_eq_right hle', max_eq_right hle]
    · have hle' : ((pL + 1 : ℕ) : WithBot ℕ) ≤ (pJ : WithBot ℕ) := WithBot.coe_le_coe.mpr hle
      rw [max_eq_left hle', max_eq_left hle]

private noncomputable def blocksEquiv {V : Type u} {κ : ℕ}
    (S : Fin (κ + 1) → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    (Σ i : Fin (κ + 1), {v : V // v ∈ S i}) ⊕ {v : V // ∀ i, v ∉ S i} ≃ V where
  toFun
    | Sum.inl ⟨_, x⟩ => x.1
    | Sum.inr x => x.1
  invFun v := by
    classical
    exact if h : ∃ i, v ∈ S i then
      Sum.inl ⟨Classical.choose h, ⟨v, Classical.choose_spec h⟩⟩
    else Sum.inr ⟨v, fun i hi ↦ h ⟨i, hi⟩⟩
  left_inv s := by
    classical
    rcases s with ⟨i, ⟨v, hv⟩⟩ | ⟨v, hv⟩
    · have hex : ∃ i', v ∈ S i' := ⟨i, hv⟩
      simp only [hex, ↓reduceDIte]
      have hmem : v ∈ S (Classical.choose hex) := Classical.choose_spec hex
      have heq : Classical.choose hex = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) hmem hv
      congr 1
      subst heq
      rfl
    · have hnex : ¬ ∃ i, v ∈ S i := fun ⟨i, hi⟩ ↦ hv i hi
      simp [hnex]
  right_inv v := by
    classical
    by_cases h : ∃ i, v ∈ S i <;> simp [h]

private lemma withBotInt_coe_sum_ex {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∑ i ∈ s, ((f i : ℤ) : WithBot ℤ) = ((∑ i ∈ s, f i : ℤ) : WithBot ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← WithBot.coe_add]

private lemma withBotNat_coe_sum_ex {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, ((f i : ℕ) : WithBot ℕ) = ((∑ i ∈ s, f i : ℕ) : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← Nat.cast_add]

/-- Regularity and projective dimension of a pairwise variable-disjoint sum of homogeneous ideals
over `Fin (κ + 1)` blocks (`lem:4`). -/
theorem disjointSum_blocks_reg_pd {V k : Type u} [Field k] [Finite V]
    {κ : ℕ} (S : Fin (κ + 1) → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (I_blk : ∀ i : Fin (κ + 1), Ideal (MvPolynomial {v : V // v ∈ S i} k))
    (hI_hom : ∀ i, (I_blk i).IsHomogeneous (TauCeti.mvPolynomialGrade _ k))
    (hI_bot : ∀ i, I_blk i ≠ ⊥) (hI_top : ∀ i, I_blk i ≠ ⊤)
    (r_blk : Fin (κ + 1) → ℤ) (p_blk : Fin (κ + 1) → ℕ)
    (hr_blk : ∀ i, TauCeti.polyReg (TauCeti.ofIdealObj _ k (I_blk i) (hI_hom i)) =
      (r_blk i : WithBot ℤ))
    (hp_blk : ∀ i, TauCeti.polyPd (TauCeti.ofIdealObj _ k (I_blk i) (hI_hom i)) =
      (p_blk i : WithBot ℕ))
    (I_tot : Ideal (MvPolynomial V k))
    (hI_tot_hom : I_tot.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hI_tot_eq : I_tot = ⨆ i : Fin (κ + 1),
      Ideal.map (MvPolynomial.rename Subtype.val).toRingHom (I_blk i)) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I_tot hI_tot_hom) =
      ((((∑ i : Fin (κ + 1), r_blk i) - (κ : ℤ) : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k I_tot hI_tot_hom) =
      (((∑ i : Fin (κ + 1), p_blk i) + κ : ℕ) : WithBot ℕ) := by
  let blkV : Fin (κ + 1) → Type u := fun i ↦ {v : V // v ∈ S i}
  let S_sig : Ideal (MvPolynomial (Σ i : Fin (κ + 1), blkV i) k) :=
    ⨆ i : Fin (κ + 1), Ideal.map (MvPolynomial.rename (@Sigma.mk (Fin (κ + 1)) blkV i)).toRingHom
      (I_blk i)
  have hS_hom : S_sig.IsHomogeneous (TauCeti.mvPolynomialGrade (Σ i : Fin (κ + 1), blkV i) k) :=
    Ideal.IsHomogeneous.iSup fun i ↦
      TauCeti.isHomogeneous_map_rename (@Sigma.mk (Fin (κ + 1)) blkV i) (hI_hom i)
  have ⟨⟨hSbot, _⟩, hreg_sig, hpd_sig⟩ :=
    disjointSum_fin_succ κ blkV I_blk hI_hom hI_bot hI_top
  change S_sig ≠ ⊥ at hSbot
  change TauCeti.polyReg (TauCeti.ofIdealObj (Σ i, blkV i) k S_sig hS_hom) +
        ((κ : ℤ) : WithBot ℤ) =
      ∑ i : Fin (κ + 1), TauCeti.polyReg (TauCeti.ofIdealObj (blkV i) k (I_blk i) (hI_hom i))
    at hreg_sig
  change TauCeti.polyPd (TauCeti.ofIdealObj (Σ i, blkV i) k S_sig hS_hom) =
    (∑ i : Fin (κ + 1), TauCeti.polyPd (TauCeti.ofIdealObj (blkV i) k (I_blk i) (hI_hom i))) +
      ((κ : ℕ) : WithBot ℕ) at hpd_sig
  let e := blocksEquiv S hdisj
  have hmap : Ideal.map (MvPolynomial.rename (R := k) e).toRingHom
      (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom S_sig) = I_tot := by
    rw [hI_tot_eq]
    dsimp [S_sig]
    rw [Ideal.map_iSup, Ideal.map_iSup]
    refine iSup_congr fun i ↦ ?_
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro x; simp [e, blocksEquiv]
  have hreg_inl := TauCeti.polyReg_ofIdealObj_rename_inl (V₂ := {v : V // ∀ i, v ∉ S i})
    S_sig hS_hom
  have hpd_inl := TauCeti.polyPd_ofIdealObj_rename_inl (V₂ := {v : V // ∀ i, v ∉ S i})
    S_sig hS_hom
  have hreg_e := TauCeti.polyReg_ofIdealObj_renameEquiv e _
    (TauCeti.isHomogeneous_map_rename Sum.inl hS_hom)
  have hpd_e := TauCeti.polyPd_ofIdealObj_renameEquiv e _
    (TauCeti.isHomogeneous_map_rename Sum.inl hS_hom)
  have hreg_tot : TauCeti.polyReg (TauCeti.ofIdealObj V k I_tot hI_tot_hom) =
      TauCeti.polyReg (TauCeti.ofIdealObj (Σ i, blkV i) k S_sig hS_hom) := by
    rw [polyReg_of_ideal_eq_ex hI_tot_hom
      (TauCeti.isHomogeneous_map_rename e (TauCeti.isHomogeneous_map_rename Sum.inl hS_hom))
      hmap.symm, hreg_e, hreg_inl]
  have hpd_tot : TauCeti.polyPd (TauCeti.ofIdealObj V k I_tot hI_tot_hom) =
      TauCeti.polyPd (TauCeti.ofIdealObj (Σ i, blkV i) k S_sig hS_hom) := by
    rw [polyPd_of_ideal_eq_ex hI_tot_hom
      (TauCeti.isHomogeneous_map_rename e (TauCeti.isHomogeneous_map_rename Sum.inl hS_hom))
      hmap.symm, hpd_e, hpd_inl]
  refine ⟨?_, ?_⟩
  · have hsum : ∑ i : Fin (κ + 1), TauCeti.polyReg (TauCeti.ofIdealObj _ k (I_blk i) (hI_hom i)) =
        ((∑ i : Fin (κ + 1), r_blk i : ℤ) : WithBot ℤ) := by
      simp_rw [hr_blk, withBotInt_coe_sum_ex]
    have hne_bot : TauCeti.polyReg (TauCeti.ofIdealObj (Σ i, blkV i) k S_sig hS_hom) ≠ ⊥ := by
      intro hb
      have hsub := (TauCeti.polyReg_eq_bot_iff _).mp hb
      apply hSbot
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val (@Subsingleton.elim (↥S_sig) hsub ⟨x, hx⟩ 0)
    cases hr : TauCeti.polyReg (TauCeti.ofIdealObj (Σ i, blkV i) k S_sig hS_hom) with
    | bot => exact absurd hr hne_bot
    | coe r =>
        rw [hreg_tot, hr]
        rw [hr, hsum, ← WithBot.coe_add, WithBot.coe_eq_coe] at hreg_sig
        rw [WithBot.coe_eq_coe]; omega
  · have hsum : ∑ i : Fin (κ + 1), TauCeti.polyPd (TauCeti.ofIdealObj _ k (I_blk i) (hI_hom i)) =
        ((∑ i : Fin (κ + 1), p_blk i : ℕ) : WithBot ℕ) := by
      simp_rw [hp_blk, withBotNat_coe_sum_ex]
    rw [hpd_tot, hpd_sig, hsum, ← Nat.cast_add]

/-- Restriction of a variable set `A` into a subtype block `{v : V // v ∈ S}`. -/
@[expose] def restrictFinset {V : Type*} [DecidableEq V] (S A : Finset V) :
    Finset {v : V // v ∈ S} :=
  Finset.univ.filter fun x ↦ x.1 ∈ A

/-- Cardinality of `restrictFinset S A` equals `A.card` when `A ⊆ S`. -/
theorem card_restrictFinset {V : Type*} [DecidableEq V] {S A : Finset V}
    (hsub : A ⊆ S) : (restrictFinset S A).card = A.card := by
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
  · simp only [restrictFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx
  · exact ⟨⟨v, hsub hv⟩, by simp [restrictFinset, hv], rfl⟩

/-- Cardinality of the union of restricted generator sets equals the ambient union cardinality. -/
theorem restrictFinset_biUnion_card {V : Type*} [DecidableEq V] {r : ℕ}
    (S : Finset V) (m : Fin r → Finset V) (hm : ∀ t, m t ⊆ S) :
    (Finset.univ.biUnion (fun t ↦ restrictFinset S (m t))).card =
      (Finset.univ.biUnion m).card := by
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, restrictFinset,
      Finset.mem_filter] at hx ⊢
    exact hx
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    obtain ⟨t, hvt⟩ := hv
    exact ⟨⟨v, hm t hvt⟩, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
      by simp [restrictFinset, hvt]⟩, rfl⟩

private lemma map_rename_subtype_squarefreeFamily {V k : Type u} [Field k]
    [DecidableEq V] (S : Finset V) {r : ℕ} (m : Fin r → Finset V) (hm : ∀ t, m t ⊆ S) :
    Ideal.map (MvPolynomial.rename Subtype.val).toRingHom
        (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ restrictFinset S (m t))) =
      TauCeti.squarefreeFamilyIdeal (k := k) m := by
  rw [squarefreeFamilyIdeal_eq_span, Ideal.map_span, squarefreeFamilyIdeal_eq_span]
  congr 1; ext f
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun t ↦ ?_
  have hprod : MvPolynomial.rename (R := k) Subtype.val
      (MvPolynomial.squarefreeMonomial k (restrictFinset S (m t))) =
      MvPolynomial.squarefreeMonomial k (m t) := by
    rw [MvPolynomial.squarefreeMonomial_def, MvPolynomial.squarefreeMonomial_def, map_prod]
    simp_rw [MvPolynomial.rename_X]
    refine Finset.prod_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [restrictFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    · exact ⟨⟨v, hm t hv⟩, by simp [restrictFinset, hv], rfl⟩
  rw [show (MvPolynomial.rename (Subtype.val : {v : V // v ∈ S} → V)).toRingHom
      (MvPolynomial.squarefreeMonomial k (restrictFinset S (m t))) =
      MvPolynomial.rename (R := k) Subtype.val
        (MvPolynomial.squarefreeMonomial k (restrictFinset S (m t))) from rfl, hprod]

/-- Evaluate `polyReg` and `polyPd` of a squarefree family partitioned into pairwise disjoint
variable blocks `S i`. -/
theorem squarefreeFamilyIdeal_disjointBlocks_reg_pd {V k : Type u} [Field k] [Finite V]
    [DecidableEq V] {κ r_tot : ℕ} (S : Fin (κ + 1) → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (r_blk : Fin (κ + 1) → ℕ) (hr_pos : ∀ i, 1 ≤ r_blk i)
    (m_blk : ∀ i : Fin (κ + 1), Fin (r_blk i) → Finset V)
    (hm_sub : ∀ i t, m_blk i t ⊆ S i) (hm_ne : ∀ i t, (m_blk i t).Nonempty)
    (m_tot : Fin r_tot → Finset V)
    (h1 : ∀ t, ∃ i s, m_tot t = m_blk i s) (h2 : ∀ i s, ∃ t, m_tot t = m_blk i s)
    (reg_b : Fin (κ + 1) → ℤ) (pd_b : Fin (κ + 1) → ℕ)
    (hreg_b : ∀ i, TauCeti.polyReg (TauCeti.ofIdealObj {v : V // v ∈ S i} k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ restrictFinset (S i) (m_blk i t)))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (reg_b i : WithBot ℤ))
    (hpd_b : ∀ i, TauCeti.polyPd (TauCeti.ofIdealObj {v : V // v ∈ S i} k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ restrictFinset (S i) (m_blk i t)))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = (pd_b i : WithBot ℕ)) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m_tot)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m_tot))) =
      ((((∑ i : Fin (κ + 1), reg_b i) - (κ : ℤ) : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (TauCeti.squarefreeFamilyIdeal (k := k) m_tot)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m_tot))) =
      (((∑ i : Fin (κ + 1), pd_b i) + κ : ℕ) : WithBot ℕ) := by
  let I_blk : ∀ i : Fin (κ + 1), Ideal (MvPolynomial {v : V // v ∈ S i} k) := fun i ↦
    TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ restrictFinset (S i) (m_blk i t))
  have hI_hom : ∀ i, (I_blk i).IsHomogeneous (TauCeti.mvPolynomialGrade _ k) := fun i ↦
    TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _)
  have hI_bot : ∀ i, I_blk i ≠ ⊥ := fun i ↦ squarefreeFamilyIdeal_ne_bot (hr_pos i) _
  have hI_top : ∀ i, I_blk i ≠ ⊤ := fun i ↦
    squarefreeFamilyIdeal_ne_top _ fun t ↦ by
      obtain ⟨v, hv⟩ := hm_ne i t
      exact ⟨⟨v, hm_sub i t hv⟩, by simp [restrictFinset, hv]⟩
  have heq : TauCeti.squarefreeFamilyIdeal (k := k) m_tot =
      ⨆ i : Fin (κ + 1), Ideal.map (MvPolynomial.rename Subtype.val).toRingHom (I_blk i) := by
    have hmap_eq : ∀ i, Ideal.map (MvPolynomial.rename Subtype.val).toRingHom (I_blk i) =
        TauCeti.squarefreeFamilyIdeal (k := k) (m_blk i) :=
      fun i ↦ map_rename_subtype_squarefreeFamily (S i) (m_blk i) (hm_sub i)
    simp_rw [hmap_eq]
    refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
    · rw [squarefreeFamilyIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨t, rfl⟩
      dsimp only
      obtain ⟨i, s, his⟩ := h1 t
      rw [his]
      exact Submodule.mem_iSup_of_mem i
        (by rw [squarefreeFamilyIdeal_eq_span]; exact Ideal.subset_span ⟨s, rfl⟩)
    · rw [squarefreeFamilyIdeal_eq_span, Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      dsimp only
      obtain ⟨t, ht⟩ := h2 i s
      rw [← ht, squarefreeFamilyIdeal_eq_span]
      exact Ideal.subset_span ⟨t, rfl⟩
  exact disjointSum_blocks_reg_pd S hdisj I_blk hI_hom hI_bot hI_top reg_b pd_b hreg_b hpd_b
    (TauCeti.squarefreeFamilyIdeal (k := k) m_tot)
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
      (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal m_tot)) heq

/-- Evaluate `polyReg` and `polyPd` on a single-generator block restricted to `S`. -/
theorem restrictFinset_one_reg_pd {V k : Type u} [Field k] [DecidableEq V]
    (S : Finset V) (m : Fin 1 → Finset V) (hm : m 0 ⊆ S) {c : ℕ} (hc : (m 0).card = c) :
    TauCeti.polyReg (TauCeti.ofIdealObj {v : V // v ∈ S} k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ restrictFinset S (m t)))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = ((c : ℤ) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj {v : V // v ∈ S} k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ restrictFinset S (m t)))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) = ((0 : ℕ) : WithBot ℕ) := by
  have ⟨hreg, hpd⟩ := squarefreeFamilyIdeal_one_reg_pd (k := k) (fun t ↦ restrictFinset S (m t))
  rw [card_restrictFinset hm, hc] at hreg
  exact ⟨hreg, hpd⟩

/-- Evaluate `polyReg` and `polyPd` on a private-variable squarefree block restricted to `S`. -/
theorem restrictFinset_privateVar_reg_pd {V k : Type u} [Field k] [DecidableEq V]
    (S : Finset V) {r : ℕ} (hr : 1 ≤ r) (m : Fin r → Finset V) (hm : ∀ t, m t ⊆ S)
    (p : Fin r → V) (hpm : ∀ t, p t ∈ m t) (hpriv : ∀ s t, s ≠ t → p t ∉ m s)
    {c : ℕ} (hc : (Finset.univ.biUnion m).card = c) :
    TauCeti.polyReg (TauCeti.ofIdealObj {v : V // v ∈ S} k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ restrictFinset S (m t)))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) =
      ((((c : ℤ) - (r : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj {v : V // v ∈ S} k
      (TauCeti.squarefreeFamilyIdeal (k := k) (fun t ↦ restrictFinset S (m t)))
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal _ k
        (TauCeti.isMonomialIdeal_squarefreeFamilyIdeal _))) =
      ((r - 1 : ℕ) : WithBot ℕ) := by
  let p' : Fin r → {v : V // v ∈ S} := fun t ↦ ⟨p t, hm t (hpm t)⟩
  have hpm' : ∀ t, p' t ∈ restrictFinset S (m t) := fun t ↦ by
    simp [p', restrictFinset, hpm t]
  have hpriv' : ∀ s t, s ≠ t → p' t ∉ restrictFinset S (m s) := fun s t hst hmem ↦ by
    simp only [p', restrictFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hpriv s t hst hmem
  have ⟨hreg, hpd⟩ := squarefreeFamilyIdeal_privateVar_reg_pd (k := k) hr
    (fun t ↦ restrictFinset S (m t)) p' hpm' hpriv'
  rw [restrictFinset_biUnion_card S m hm, hc] at hreg
  exact ⟨hreg, hpd⟩

/-- Pushing forward a homogeneous ideal along an injective variable map preserves `polyReg` and
`polyPd`. -/
theorem one_block_injective_reg_pd {V₁ V k : Type u} [Field k] [Finite V₁] [Finite V]
    (f : V₁ → V) (hf : Function.Injective f)
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ k))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : Ideal.map (MvPolynomial.rename f).toRingHom I₁ = I) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) =
      TauCeti.polyReg (TauCeti.ofIdealObj V₁ k I₁ hI₁) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k I hI) =
      TauCeti.polyPd (TauCeti.ofIdealObj V₁ k I₁ hI₁) := by
  classical
  let V_rest : Type u := {v : V // ∀ x : V₁, f x ≠ v}
  let e : V₁ ⊕ V_rest ≃ V :=
    { toFun := Sum.elim f Subtype.val
      invFun := fun v ↦
        if h : ∃ x : V₁, f x = v then Sum.inl (Classical.choose h)
        else Sum.inr ⟨v, fun x hx ↦ h ⟨x, hx⟩⟩
      left_inv := fun s ↦ by
        rcases s with x | ⟨v, hv⟩
        · have hex : ∃ y, f y = f x := ⟨x, rfl⟩
          simp only [Sum.elim_inl, hex, ↓reduceDIte]
          congr 1
          exact hf (Classical.choose_spec hex)
        · have hnex : ¬ ∃ y, f y = v := fun ⟨y, hy⟩ ↦ hv y hy
          simp [hnex]
      right_inv := fun v ↦ by
        by_cases h : ∃ x : V₁, f x = v
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact Classical.choose_spec h
        · simp [h] }
  have hmap : Ideal.map (MvPolynomial.rename (R := k) e).toRingHom
      (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁) = I := by
    rw [← heq, Ideal.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro x; simp [e]
  have hreg_inl := TauCeti.polyReg_ofIdealObj_rename_inl (V₂ := V_rest) I₁ hI₁
  have hpd_inl := TauCeti.polyPd_ofIdealObj_rename_inl (V₂ := V_rest) I₁ hI₁
  have hreg_e := TauCeti.polyReg_ofIdealObj_renameEquiv e _
    (TauCeti.isHomogeneous_map_rename Sum.inl hI₁)
  have hpd_e := TauCeti.polyPd_ofIdealObj_renameEquiv e _
    (TauCeti.isHomogeneous_map_rename Sum.inl hI₁)
  refine ⟨?_, ?_⟩
  · rw [polyReg_of_ideal_eq_ex hI
      (TauCeti.isHomogeneous_map_rename e (TauCeti.isHomogeneous_map_rename Sum.inl hI₁))
      hmap.symm, hreg_e, hreg_inl]
  · rw [polyPd_of_ideal_eq_ex hI
      (TauCeti.isHomogeneous_map_rename e (TauCeti.isHomogeneous_map_rename Sum.inl hI₁))
      hmap.symm, hpd_e, hpd_inl]

/-- Binary Künneth sum (`lem:4`) for two homogeneous ideals pushed along disjoint injective
variable maps. -/
theorem two_blocks_injective_reg_pd {V₁ V₂ V k : Type u} [Field k] [Finite V₁] [Finite V₂]
    [Finite V] (f₁ : V₁ → V) (hf₁ : Function.Injective f₁)
    (f₂ : V₂ → V) (hf₂ : Function.Injective f₂) (hdisj : ∀ x y, f₁ x ≠ f₂ y)
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ k))
    (hI₁bot : I₁ ≠ ⊥) (hI₁top : I₁ ≠ ⊤)
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V₂ k))
    (hI₂bot : I₂ ≠ ⊥) (hI₂top : I₂ ≠ ⊤)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : Ideal.map (MvPolynomial.rename f₁).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename f₂).toRingHom I₂ = I) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I hI) + 1 =
      TauCeti.polyReg (TauCeti.ofIdealObj V₁ k I₁ hI₁) +
        TauCeti.polyReg (TauCeti.ofIdealObj V₂ k I₂ hI₂) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k I hI) =
      TauCeti.polyPd (TauCeti.ofIdealObj V₁ k I₁ hI₁) +
        TauCeti.polyPd (TauCeti.ofIdealObj V₂ k I₂ hI₂) + 1 := by
  let g : V₁ ⊕ V₂ → V := Sum.elim f₁ f₂
  have hg : Function.Injective g := by
    rintro (x₁ | y₁) (x₂ | y₂) heq'
    · exact congrArg Sum.inl (hf₁ heq')
    · exact absurd heq' (hdisj x₁ y₂)
    · exact absurd heq'.symm (hdisj x₂ y₁)
    · exact congrArg Sum.inr (hf₂ heq')
  let J := Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
    Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
  have hJhom : J.IsHomogeneous (TauCeti.mvPolynomialGrade (V₁ ⊕ V₂) k) :=
    (TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
      (TauCeti.isHomogeneous_map_rename Sum.inr hI₂)
  have hmap : Ideal.map (MvPolynomial.rename g).toRingHom J = I := by
    rw [← heq]
    dsimp [J]
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map]
    congr 1
    · congr 1; apply MvPolynomial.ringHom_ext <;> intro x <;> simp [g]
    · congr 1; apply MvPolynomial.ringHom_ext <;> intro x <;> simp [g]
  have ⟨hreg_g, hpd_g⟩ := one_block_injective_reg_pd g hg hJhom hI hmap
  have ⟨hpd_sum, hreg_sum⟩ := lem_4_disjointSum_ideal (k := k) hI₁ hI₁bot hI₁top hI₂ hI₂bot hI₂top
  exact ⟨hreg_g.symm ▸ hreg_sum, hpd_g.symm ▸ hpd_sum⟩

end ExampleCalculus

end Papers.arxiv_2309_10317
