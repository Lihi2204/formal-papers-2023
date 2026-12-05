module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Best
public import PaperLib.LinearAlgebra.NonnegativeTensor.TraceFormula
public import Papers.arxiv_2302_10496.HypergraphMoments
public import Papers.arxiv_2302_10496.PowerDefs
public import Papers.arxiv_2302_10496.WalkDefs

/-!
# Eulerian Digraphs of Power Hypergraphs and Parity-Closed Walk Reduction

This module formalizes Section 4.1 and the motif-level power spectral moment formula of
`arXiv:2302.10496` on canonical `SimpleGraph`, `Hypergraph`, and `DirectedMultigraph` carriers:

1. **Eulerian walks on weakly connected balanced multi-digraphs**:
   `multiArcWalkCount_pos_of_isBalanced_weaklyConnected`.
2. **Arc multiplicities in `𝔇_d(H^{(k)})`**: `powerEulerianArcMults`,
   `powerEulerian_arcMult_eq_of_mem_hyperedge`, `powerEulerian_arcMult_zero_of_not_same_hyperedge`,
   and `powerEulerian_core_arcMult` (Lemma 4.1).
3. **Restriction `D*` and lift `D* ↦ D`**: `restrictArcMult`, `liftArcMult`,
   `baseEulerianArcMults`, `liftArcMult_restrictArcMult`,
   `restrictArcMult_injOn_powerEulerianArcMults`, and Eulerianness of `D*` (Lemma 4.2).

All results in this module hold under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2302_10496

open scoped Finset

/-! ### 1. Eulerian Walk Existence for Weakly Connected Balanced Multi-Digraphs -/

/-- Cut balance for a balanced arc-multiplicity matrix: the total multiplicity leaving any
vertex subset `S` equals the total multiplicity entering `S`. -/
private theorem cut_balance_of_isBalanced {V : Type*} [Fintype V] [DecidableEq V]
    {m : V → V → ℕ} (hbal : (DirectedMultigraph.ofArcMult m).IsBalanced) (S : Finset V) :
    ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, m u v = ∑ u ∈ Finset.univ \ S, ∑ v ∈ S, m u v := by
  have hrow : ∑ u ∈ S, ∑ v : V, m u v = ∑ u ∈ S, ∑ v : V, m v u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact ((DirectedMultigraph.isBalanced_ofArcMult_iff m).mp hbal u).symm
  have hsplit1 : ∀ u : V, ∑ v : V, m u v =
      (∑ v ∈ S, m u v) + ∑ v ∈ Finset.univ \ S, m u v := fun u ↦ by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hsplit2 : ∀ u : V, ∑ v : V, m v u =
      (∑ v ∈ S, m v u) + ∑ v ∈ Finset.univ \ S, m v u := fun u ↦ by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  simp_rw [hsplit1, hsplit2, Finset.sum_add_distrib] at hrow
  have hdiag : ∑ u ∈ S, ∑ v ∈ S, m u v = ∑ u ∈ S, ∑ v ∈ S, m v u := Finset.sum_comm
  rw [hdiag] at hrow
  have hcancel := Nat.add_left_cancel hrow
  rw [hcancel]
  exact Finset.sum_comm

/-- Monotonicity of `ReachesIn` in the edge set. -/
private theorem reachesIn_mono {V E : Type*} {G : DirectedMultigraph V E} {T₁ T₂ : Finset E}
    (hsub : T₁ ⊆ T₂) {u v : V} (h : G.ReachesIn T₁ u v) : G.ReachesIn T₂ u v := by
  rw [DirectedMultigraph.reachesIn_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, hs, ht⟩
    exact ih.tail ⟨e, hsub he, hs, ht⟩

/-- A weakly connected balanced multi-digraph admits an in-arborescence rooted at any vertex. -/
private theorem exists_isInArborescence_of_weaklyConnected {V : Type*} [Fintype V] [DecidableEq V]
    {m : V → V → ℕ} (hbal : (DirectedMultigraph.ofArcMult m).IsBalanced)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, ∃ v ∉ S, 0 < m u v + m v u) (r : V) :
    ∃ T : Finset (Σ p : V × V, Fin (m p.1 p.2)),
      (DirectedMultigraph.ofArcMult m).IsInArborescence r T := by
  let G := DirectedMultigraph.ofArcMult m
  have hstep : ∀ (n : ℕ) (R : Finset V), r ∈ R → #(Finset.univ \ R) = n →
      (∃ T : Finset (Σ p : V × V, Fin (m p.1 p.2)),
        (∀ e ∈ T, G.src e ∈ R ∧ G.src e ≠ r) ∧
        (∀ v ∈ R, v ≠ r → ∃! e, e ∈ T ∧ G.src e = v) ∧
        (∀ v ∈ R, G.ReachesIn T v r)) →
      ∃ T, G.IsInArborescence r T := by
    intro n
    induction n with
    | zero =>
      intro R _ hcard ⟨T, hsrc, huniq, hreach⟩
      have hR : R = Finset.univ := by
        have hemp : Finset.univ \ R = ∅ := Finset.card_eq_zero.mp hcard
        ext v
        simp only [Finset.mem_univ, iff_true]
        by_contra hv
        have : v ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hemp] at this
        exact Finset.notMem_empty v this
      subst hR
      refine ⟨T, (DirectedMultigraph.isInArborescence_def G r T).mpr
        ⟨fun e he ↦ (hsrc e he).2, fun v hv ↦ huniq v (Finset.mem_univ v) hv,
          fun v ↦ hreach v (Finset.mem_univ v)⟩⟩
    | succ k ih =>
      intro R hr hcard ⟨T, hsrc, huniq, hreach⟩
      have hne : R ≠ Finset.univ := by
        intro h
        subst h
        simp at hcard
      obtain ⟨u₀, hu₀, v₀, hv₀, hpos₀⟩ := hconn R ⟨r, hr⟩ hne
      have hcut_pos : 0 < ∑ x ∈ Finset.univ \ R, ∑ y ∈ R, m x y := by
        have hcb := cut_balance_of_isBalanced hbal R
        have hv₀' : v₀ ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀⟩
        have hle1 : m u₀ v₀ ≤ ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, m u v :=
          (Finset.single_le_sum (f := fun v ↦ m u₀ v) (fun _ _ ↦ Nat.zero_le _) hv₀').trans
            (Finset.single_le_sum (f := fun u ↦ ∑ v ∈ Finset.univ \ R, m u v)
              (fun _ _ ↦ Nat.zero_le _) hu₀)
        have hle2 : m v₀ u₀ ≤ ∑ x ∈ Finset.univ \ R, ∑ y ∈ R, m x y :=
          (Finset.single_le_sum (f := fun y ↦ m v₀ y) (fun _ _ ↦ Nat.zero_le _) hu₀).trans
            (Finset.single_le_sum (f := fun x ↦ ∑ y ∈ R, m x y)
              (fun _ _ ↦ Nat.zero_le _) hv₀')
        omega
      obtain ⟨x, hx, hsum_x⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcut_pos.ne'
      obtain ⟨y, hy, hxy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_x
      have hx_not : x ∉ R := (Finset.mem_sdiff.mp hx).2
      have hxy : 0 < m x y := Nat.pos_of_ne_zero hxy_ne
      let e₀ : Σ p : V × V, Fin (m p.1 p.2) := ⟨(x, y), ⟨0, hxy⟩⟩
      have he₀_src : G.src e₀ = x := rfl
      have he₀_tgt : G.tgt e₀ = y := rfl
      have hxr : x ≠ r := fun h ↦ hx_not (h ▸ hr)
      have hcard' : #(Finset.univ \ insert x R) = k := by
        have hsdiff : Finset.univ \ insert x R = (Finset.univ \ R).erase x := by
          ext z; simp [eq_comm]
        rw [hsdiff, Finset.card_erase_of_mem hx, hcard]
        omega
      refine ih (insert x R) (Finset.mem_insert_of_mem hr) hcard' ⟨insert e₀ T, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heT
        · exact ⟨Finset.mem_insert_self x R, hxr⟩
        · exact ⟨Finset.mem_insert_of_mem (hsrc e heT).1, (hsrc e heT).2⟩
      · intro v hv hvr
        rcases Finset.mem_insert.mp hv with hvx | hvR
        · rw [hvx]
          refine ⟨e₀, ⟨Finset.mem_insert_self e₀ T, he₀_src⟩, fun e ⟨he', hse⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp he' with hee₀ | heT
          · exact hee₀
          · exact absurd (hse ▸ (hsrc e heT).1) hx_not
        · obtain ⟨e₁, ⟨he₁T, hse₁⟩, huniq₁⟩ := huniq v hvR hvr
          refine ⟨e₁, ⟨Finset.mem_insert_of_mem he₁T, hse₁⟩, fun e ⟨he', hse⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp he' with hee₀ | heT
          · rw [hee₀] at hse
            exact absurd (he₀_src ▸ hse ▸ hvR) hx_not
          · exact huniq₁ e ⟨heT, hse⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with hvx | hvR
        · rw [hvx]
          have h1 : G.ReachesIn (insert e₀ T) x y := by
            simpa [he₀_src, he₀_tgt] using
              DirectedMultigraph.ReachesIn.single (G := G) (Finset.mem_insert_self e₀ T)
          exact h1.trans (reachesIn_mono (Finset.subset_insert e₀ T) (hreach y hy))
        · exact reachesIn_mono (Finset.subset_insert e₀ T) (hreach v hvR)
  refine hstep #(Finset.univ \ {r}) {r} (Finset.mem_singleton_self r) rfl ⟨∅, ?_, ?_, ?_⟩
  · intro e he; exact absurd he (Finset.notMem_empty e)
  · intro v hv hvr; exact absurd (Finset.mem_singleton.mp hv) hvr
  · intro v hv
    simpa [Finset.mem_singleton.mp hv] using DirectedMultigraph.ReachesIn.refl G ∅ r

/-- Any balanced, weakly connected arc-multiplicity matrix on a finite nonempty vertex type with
positive outdegrees admits at least one multi-arc Eulerian closed walk. -/
theorem multiArcWalkCount_pos_of_isBalanced_weaklyConnected {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {m : V → V → ℕ} (hbal : (DirectedMultigraph.ofArcMult m).IsBalanced)
    (hpos : ∀ v : V, 0 < (DirectedMultigraph.ofArcMult m).outdeg v)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, ∃ v ∉ S, 0 < m u v + m v u) :
    0 < DirectedMultigraph.multiArcWalkCount m := by
  let G := DirectedMultigraph.ofArcMult m
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨T, hT⟩ := exists_isInArborescence_of_weaklyConnected hbal hconn r
  have htree : 0 < G.spanningTreeCount := by
    rw [hbal.spanningTreeCount_eq_arborescenceCount r, DirectedMultigraph.arborescenceCount_def]
    exact Finset.card_pos.mpr ⟨T, by classical exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
  have hedge : 0 < Fintype.card (Σ p : V × V, Fin (m p.1 p.2)) := by
    have h0 := hpos r
    rw [DirectedMultigraph.outdeg_ofArcMult] at h0
    rw [DirectedMultigraph.card_edge_ofArcMult]
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun u ↦ ∑ v : V, m u v) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ r))
  have hfact : 0 < ∏ v : V, (G.outdeg v - 1).factorial :=
    Finset.prod_pos fun v _ ↦ Nat.factorial_pos _
  have hmul := hbal.card_multiEulerianWalk_mul_arcMultFactorialProd_eq hpos
  have hprod_pos : 0 < Fintype.card G.MultiEulerianWalk * G.arcMultFactorialProd := by
    rw [hmul]
    exact Nat.mul_pos (Nat.mul_pos hedge htree) hfact
  rw [DirectedMultigraph.multiArcWalkCount_def]
  exact Nat.pos_of_mul_pos_right hprod_pos

/-! ### 2. Summation Helpers, `𝔇_d(H^{(k)})`, and Lemma 4.1 -/

/-- Splitting a sum over `PowerVert H k` into original vertices `W` and core vertices
`H.edgeSet × Fin (k - 2)`. -/
theorem sum_powerVert {W : Type*} [Fintype W] (H : SimpleGraph W) (k : ℕ)
    [Fintype H.edgeSet] (f : PowerVert H k → ℕ) :
    ∑ x : PowerVert H k, f x =
      (∑ i : W, f (Sum.inl i)) + ∑ p : H.edgeSet × Fin (k - 2), f (Sum.inr p) := by
  let instSum : Fintype (PowerVert H k) :=
    @instFintypeSum W (H.edgeSet × Fin (k - 2)) _ inferInstance
  have h : @Finset.sum (PowerVert H k) ℕ _ (@Finset.univ (PowerVert H k) instSum) f =
      (∑ i : W, f (Sum.inl i)) + ∑ p : H.edgeSet × Fin (k - 2), f (Sum.inr p) :=
    @Fintype.sum_sum_type W (H.edgeSet × Fin (k - 2)) ℕ _ _ inferInstance f
  rw [Subsingleton.elim (instFintypePowerVert H k) instSum]
  exact h

/-- Sum of a constant over all indices of `Fin (k - 2)` other than a fixed index `t`. -/
theorem sum_ite_ne_self_fin {k : ℕ} (hk : 3 ≤ k) (t : Fin (k - 2)) (c : ℕ) :
    (∑ t' : Fin (k - 2), if t' = t then 0 else c) = (k - 3) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hfilt : (Finset.univ.filter fun t' : Fin (k - 2) ↦ ¬ t' = t) = Finset.univ.erase t := by
    ext x; simp [and_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
  have : k - 2 - 1 = k - 3 := by omega
  rw [this]

/-- Summing a function supported on `H.Adj` over all ordered vertex pairs equals summing its
symmetrization over `H.edgeSet`. -/
theorem sum_adj_eq_sum_edgeSet {W : Type*} [Fintype W]
    (H : SimpleGraph W) [Fintype H.edgeSet] (f : W → W → ℕ)
    (hsupp : ∀ i j : W, ¬ H.Adj i j → f i j = 0) :
    ∑ i : W, ∑ j : W, f i j =
      ∑ e : H.edgeSet, Sym2.lift ⟨fun i j ↦ f i j + f j i, fun _ _ ↦ add_comm _ _⟩ e.1 := by
  classical
  rw [← Fintype.sum_prod_type']
  set E : Finset (W × W) := Finset.univ.filter fun p : W × W ↦ H.Adj p.1 p.2
  have hE : ∑ p : W × W, f p.1 p.2 = ∑ p ∈ E, f p.1 p.2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    exact hsupp p.1 p.2 (by simpa [E] using hp)
  rw [hE]
  let g : W × W → Option H.edgeSet := fun p ↦
    if h : H.Adj p.1 p.2 then some ⟨s(p.1, p.2), H.mem_edgeSet.mpr h⟩ else none
  have hmaps : ∀ p ∈ E, g p ∈ Finset.univ.image some := fun p hp ↦ by
    have hadj : H.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_image.mpr ⟨⟨s(p.1, p.2), H.mem_edgeSet.mpr hadj⟩, Finset.mem_univ _, ?_⟩
    dsimp only [g]
    split_ifs
    rfl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.Adj a b := H.mem_edgeSet.mp he
    have hne : (a, b) ≠ (b, a) := fun h ↦ H.ne_of_adj hab (congrArg Prod.fst h)
    have hfib : (E.filter fun p ↦ g p = some ⟨s(a, b), he⟩) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, hg⟩
        dsimp only [g] at hg
        split_ifs at hg
        have hs : s(x, y) = s(a, b) := congrArg Subtype.val (Option.some.inj hg)
        exact Sym2.eq_iff.mp hs
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · subst hx; subst hy
          exact ⟨hab, by simp [g, hab]⟩
        · subst hx; subst hy
          refine ⟨hab.symm, ?_⟩
          simp only [g, hab.symm, ↓reduceDIte]
          exact congrArg some (Subtype.ext Sym2.eq_swap)
    rw [hfib, Finset.sum_pair hne]
    rfl

/-- Helper: the other endpoint of `s(i, j)` relative to `i` is `j`. -/
theorem sym2_other_mk_left {W : Type*} (i j : W) :
    Sym2.Mem.other (Sym2.mem_mk_left i j) = j := by
  have h := Sym2.other_spec (Sym2.mem_mk_left i j)
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

/-- The finite set `𝔇_d(H^{(k)})` of labeled Eulerian arc-multiplicity matrices of the `k`-power
hypergraph `H^{(k)}`. -/
noncomputable def powerEulerianArcMults {W : Type*} [Fintype W] (H : SimpleGraph W) (k d : ℕ) :
    Finset (PowerVert H k → PowerVert H k → ℕ) :=
  eulerianArcMults (powerHypergraph H k) k d

/-- Unapplied definition of `powerEulerianArcMults`. -/
theorem powerEulerianArcMults_def {W : Type*} [Fintype W] (H : SimpleGraph W) (k d : ℕ) :
    powerEulerianArcMults H k d = eulerianArcMults (powerHypergraph H k) k d := by
  rfl

/-- Membership characterization for `powerEulerianArcMults`. -/
@[simp]
theorem mem_powerEulerianArcMults_iff {W : Type*} [Fintype W] (H : SimpleGraph W) (k d : ℕ)
    (m : PowerVert H k → PowerVert H k → ℕ) :
    m ∈ powerEulerianArcMults H k d ↔ m ∈ eulerianArcMults (powerHypergraph H k) k d := by
  rfl

/-- Two distinct vertices in `PowerVert H k` belong to at most one power hyperedge. -/
private theorem unique_edge_of_mem_powerHyperedge_ne {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {e₁ e₂ : H.edgeSet} {v u : PowerVert H k} (hvu : v ≠ u)
    (hv₁ : v ∈ powerHyperedge H k e₁) (hu₁ : u ∈ powerHyperedge H k e₁)
    (hv₂ : v ∈ powerHyperedge H k e₂) (hu₂ : u ∈ powerHyperedge H k e₂) : e₁ = e₂ := by
  by_contra hne
  obtain ⟨a, rfl, ha₁, ha₂⟩ := mem_powerHyperedge_inter_of_ne hne ⟨hv₁, hv₂⟩
  obtain ⟨b, rfl, hb₁, hb₂⟩ := mem_powerHyperedge_inter_of_ne hne ⟨hu₁, hu₂⟩
  have hab : a ≠ b := fun h ↦ hvu (congrArg Sum.inl h)
  apply hne
  apply Subtype.ext
  have h1 : e₁.1 = s(a, b) := by
    rcases e₁ with ⟨e₁, _⟩
    induction e₁ using Sym2.ind with
    | _ x y =>
      simp only [Sym2.mem_iff] at ha₁ hb₁
      rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab
  have h2 : e₂.1 = s(a, b) := by
    rcases e₂ with ⟨e₂, _⟩
    induction e₂ using Sym2.ind with
    | _ x y =>
      simp only [Sym2.mem_iff] at ha₂ hb₂
      rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab
  exact h1.trans h2.symm

/-- Any rooted tuple whose range is a power hyperedge (`2 ≤ k`) is injective. -/
theorem rootedIdx_injective_of_range_eq_powerHyperedge {W : Type*} {H : SimpleGraph W}
    {k : ℕ} (hk : 2 ≤ k) {e : H.edgeSet} {r : PowerVert H k}
    {tail : Fin (k - 1) → PowerVert H k}
    (hrange : Set.range (Hypermatrix.rootedIdx r tail) = powerHyperedge H k e) :
    Function.Injective (Hypermatrix.rootedIdx r tail) := by
  let f : Fin k → powerHyperedgeFinset H k e := fun i ↦
    ⟨Hypermatrix.rootedIdx r tail i,
      (mem_powerHyperedgeFinset_iff H k e _).mpr (hrange ▸ Set.mem_range_self i)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Set.range (Hypermatrix.rootedIdx r tail) :=
      hrange.symm ▸ (mem_powerHyperedgeFinset_iff H k e y).mp hy
    rcases hy' with ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  have hcard : Fintype.card (Fin k) = Fintype.card (powerHyperedgeFinset H k e) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_powerHyperedgeFinset H hk e]
  have hinj : Function.Injective f := ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, hcard⟩).1
  intro i j hij
  exact hinj (Subtype.ext hij)

/-- For a tuple with range `powerHyperedge H k e`, the multiplicity of `u` in `tail` is `1` when
`u ∈ powerHyperedge H k e \ {r}` and `0` otherwise. -/
theorem tail_hit_card_of_range_eq_powerHyperedge {W : Type*}
    {H : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k) {e : H.edgeSet} {r u : PowerVert H k}
    {tail : Fin (k - 1) → PowerVert H k}
    (hrange : Set.range (Hypermatrix.rootedIdx r tail) = powerHyperedge H k e) :
    @Finset.card _ (@Finset.filter _ (fun t : Fin (k - 1) ↦ tail t = u)
      (Classical.decPred _) Finset.univ) =
      by classical exact if u ∈ powerHyperedge H k e ∧ u ≠ r then 1 else 0 := by
  classical
  have hinj := rootedIdx_injective_of_range_eq_powerHyperedge hk hrange
  have h0 : Hypermatrix.rootedIdx r tail ⟨0, by omega⟩ = r := by
    simp [Hypermatrix.rootedIdx_apply]
  have hsucc : ∀ t : Fin (k - 1),
      Hypermatrix.rootedIdx r tail ⟨t.1 + 1, by omega⟩ = tail t := fun t ↦ by
    simp [Hypermatrix.rootedIdx_apply]
  split_ifs with h
  · rcases h with ⟨hu, hur⟩
    have hu' : u ∈ Set.range (Hypermatrix.rootedIdx r tail) := hrange.symm ▸ hu
    rcases hu' with ⟨idx, hidx⟩
    have hidx0 : idx.1 ≠ 0 := by
      intro h0'
      have hidx_eq : idx = ⟨0, by omega⟩ := Fin.ext h0'
      rw [hidx_eq, h0] at hidx
      exact hur hidx.symm
    let t₀ : Fin (k - 1) := ⟨idx.1 - 1, by omega⟩
    have ht₀ : tail t₀ = u := by
      have heq : (⟨t₀.1 + 1, by omega⟩ : Fin k) = idx := Fin.ext (by simp [t₀]; omega)
      rw [← hsucc t₀, heq, hidx]
    have hfilt : @Finset.filter _ (fun t : Fin (k - 1) ↦ tail t = u)
        (Classical.decPred _) Finset.univ = {t₀} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ht
        have heq := hinj ((hsucc t).trans (ht.trans (ht₀.symm.trans (hsucc t₀).symm)))
        exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
      · rintro rfl; exact ht₀
    rw [hfilt, Finset.card_singleton]
  · have hemp : @Finset.filter _ (fun t : Fin (k - 1) ↦ tail t = u)
        (Classical.decPred _) Finset.univ = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ht
      apply h
      refine ⟨hrange ▸ ⟨⟨t.1 + 1, by omega⟩, (hsucc t).trans ht⟩, ?_⟩
      intro hur
      have heq := hinj ((hsucc t).trans (ht.trans (hur.trans h0.symm)))
      have := congrArg Fin.val heq
      simp at this
    rw [hemp, Finset.card_empty]

/-- For a covering rooted family `L` of `H^{(k)}` (`2 ≤ k`) and distinct `v, u` in the same
hyperedge `e`, `rootedTupleArcMult L v u` counts tuples in `L.1 v` spanning `e`. -/
theorem rootedTupleArcMult_eq_countP_of_mem_powerHyperedge {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k d : ℕ} (hk : 2 ≤ k)
    {L : Hypermatrix.RootedTupleFamily (PowerVert H k) k d}
    (hL : IsCoveringRootedFamily (powerHypergraph H k) k d L)
    {e : H.edgeSet} {v u : PowerVert H k} (hvu : v ≠ u)
    (hv : v ∈ powerHyperedge H k e) (hu : u ∈ powerHyperedge H k e) :
    Hypermatrix.rootedTupleArcMult L v u =
      ((L.1 v).map fun tail ↦
        by classical exact if Set.range (Hypermatrix.rootedIdx v tail) =
          powerHyperedge H k e then 1 else 0).sum := by
  classical
  have hL' := (isCoveringRootedFamily_iff (powerHypergraph H k) k d L).mp hL
  rw [Hypermatrix.rootedTupleArcMult_def]
  congr 1
  refine List.map_congr_left fun tail htail ↦ ?_
  obtain ⟨e', he'⟩ := (mem_edgeSet_powerHypergraph_iff H k _).mp (hL'.1 v tail htail)
  rw [tail_hit_card_of_range_eq_powerHyperedge hk he'.symm]
  have hv' : v ∈ powerHyperedge H k e' :=
    he' ▸ ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply]⟩
  by_cases hee : e' = e
  · subst hee
    simp [hu, hvu.symm, he'.symm]
  · have hnot : u ∉ powerHyperedge H k e' := fun hu' ↦
      hee (unique_edge_of_mem_powerHyperedge_ne hvu hv' hu' hv hu)
    have hneq : Set.range (Hypermatrix.rootedIdx v tail) ≠ powerHyperedge H k e := fun h ↦
      hee (powerHyperedge_injective H k (he'.trans h))
    simp [hnot, hneq]

/-- In a covering rooted family `L` of `H^{(k)}` (`2 ≤ k`), arcs between equal vertices or
vertices not sharing a hyperedge have multiplicity `0`. -/
theorem rootedTupleArcMult_eq_zero_of_no_common_hyperedge {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k d : ℕ} (hk : 2 ≤ k)
    {L : Hypermatrix.RootedTupleFamily (PowerVert H k) k d}
    (hL : IsCoveringRootedFamily (powerHypergraph H k) k d L)
    {v u : PowerVert H k}
    (h : v = u ∨ ∀ e : H.edgeSet, ¬ (v ∈ powerHyperedge H k e ∧ u ∈ powerHyperedge H k e)) :
    Hypermatrix.rootedTupleArcMult L v u = 0 := by
  classical
  have hL' := (isCoveringRootedFamily_iff (powerHypergraph H k) k d L).mp hL
  rw [Hypermatrix.rootedTupleArcMult_def]
  refine List.sum_eq_zero fun n hn ↦ ?_
  obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hn
  obtain ⟨e', he'⟩ := (mem_edgeSet_powerHypergraph_iff H k _).mp (hL'.1 v tail htail)
  rw [tail_hit_card_of_range_eq_powerHyperedge hk he'.symm]
  split_ifs with hu
  · exfalso
    rcases h with rfl | hno
    · exact hu.2 rfl
    · exact hno e' ⟨he' ▸ ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply]⟩, hu.1⟩
  · rfl

/-- Lemma 4.1 (first part): for `m ∈ 𝔇_d(H^{(k)})` (`2 ≤ k`) and any
edge `e` of `H`, `m v u = m v u'` whenever `v, u, u' ∈ e^{(k)}` with `v ≠ u` and `v ≠ u'`. -/
theorem powerEulerian_arcMult_eq_of_mem_hyperedge {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k d : ℕ} (hk : 2 ≤ k)
    {m : PowerVert H k → PowerVert H k → ℕ} (hm : m ∈ powerEulerianArcMults H k d)
    {e : H.edgeSet} {v u u' : PowerVert H k}
    (hv : v ∈ powerHyperedge H k e) (hu : u ∈ powerHyperedge H k e)
    (hu' : u' ∈ powerHyperedge H k e) (hvu : v ≠ u) (hvu' : v ≠ u') :
    m v u = m v u' := by
  rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k d m).mp hm with ⟨L, hL, _, rfl⟩
  rw [rootedTupleArcMult_eq_countP_of_mem_powerHyperedge hk hL hvu hv hu,
    rootedTupleArcMult_eq_countP_of_mem_powerHyperedge hk hL hvu' hv hu']

/-- Lemma 4.1 (vanishing off hyperedges): for `m ∈ 𝔇_d(H^{(k)})` (`2 ≤ k`), `m u v = 0` whenever
`u = v` or no hyperedge contains both `u` and `v`. -/
theorem powerEulerian_arcMult_zero_of_not_same_hyperedge {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k d : ℕ} (hk : 2 ≤ k)
    {m : PowerVert H k → PowerVert H k → ℕ} (hm : m ∈ powerEulerianArcMults H k d)
    {u v : PowerVert H k}
    (h : u = v ∨ ∀ e : H.edgeSet, ¬ (u ∈ powerHyperedge H k e ∧ v ∈ powerHyperedge H k e)) :
    m u v = 0 := by
  rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k d m).mp hm with ⟨L, hL, _, rfl⟩
  exact rootedTupleArcMult_eq_zero_of_no_common_hyperedge hk hL h

/-- Decomposition of the sum over all vertices of `PowerVert H k` of a function vanishing outside
`powerHyperedge H k e`. -/
theorem sum_powerHyperedge_of_support {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k : ℕ} (e : H.edgeSet) {i j : W} (he : e.1 = s(i, j))
    (f : PowerVert H k → ℕ) (hsupp : ∀ x : PowerVert H k, x ∉ powerHyperedge H k e → f x = 0) :
    ∑ x : PowerVert H k, f x =
      f (Sum.inl i) + f (Sum.inl j) + ∑ t : Fin (k - 2), f (Sum.inr (e, t)) := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  have hij : i ≠ j := H.ne_of_adj (H.mem_edgeSet.mp (he ▸ e.2))
  rw [sum_powerVert H k f]
  have hL : ∑ v : W, f (Sum.inl v) = f (Sum.inl i) + f (Sum.inl j) := by
    have hsub : ∑ v ∈ ({i, j} : Finset W), f (Sum.inl v) = ∑ v : W, f (Sum.inl v) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      refine hsupp (Sum.inl v) fun hmem ↦ hv ?_
      have hv' : v ∈ s(i, j) := he ▸ (mem_powerHyperedge_inl_iff H k e v).mp hmem
      simp only [Sym2.mem_iff] at hv'
      simp [hv']
    rw [← hsub, Finset.sum_pair hij]
  have hR : ∑ p : H.edgeSet × Fin (k - 2), f (Sum.inr p) =
      ∑ t : Fin (k - 2), f (Sum.inr (e, t)) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
    · intro e' _ he'
      refine Finset.sum_eq_zero fun t _ ↦ hsupp (Sum.inr (e', t)) ?_
      simp [he']
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hL, hR]

/-- Lemma 4.1 (second part): for `3 ≤ k`, `m ∈ 𝔇_d(H^{(k)})`, an edge
`H.Adj i j`, and any core vertex `v = Sum.inr (e, idx)` of `e = s(i, j)`,
`m (inl i) (inl j) + m (inl j) (inl i) = 2 * m v (inl i)`, `m v (inl i) = m v (inl j)`, and
`1 ≤ m v (inl i)`. -/
theorem powerEulerian_core_arcMult {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k d : ℕ} (hk : 3 ≤ k)
    {m : PowerVert H k → PowerVert H k → ℕ} (hm : m ∈ powerEulerianArcMults H k d)
    {i j : W} (hij : H.Adj i j) (idx : Fin (k - 2)) :
    let e : H.edgeSet := ⟨s(i, j), H.mem_edgeSet.mpr hij⟩
    let v : PowerVert H k := Sum.inr (e, idx)
    m (Sum.inl i) (Sum.inl j) + m (Sum.inl j) (Sum.inl i) = 2 * m v (Sum.inl i) ∧
      m v (Sum.inl i) = m v (Sum.inl j) ∧ 1 ≤ m v (Sum.inl i) := by
  classical
  intro e v
  have hk2 : 2 ≤ k := by omega
  have hne_ij : i ≠ j := H.ne_of_adj hij
  have hi : Sum.inl i ∈ powerHyperedge H k e :=
    (mem_powerHyperedge_inl_iff H k e i).mpr (Sym2.mem_mk_left i j)
  have hj : Sum.inl j ∈ powerHyperedge H k e :=
    (mem_powerHyperedge_inl_iff H k e j).mpr (Sym2.mem_mk_right i j)
  have hcore : ∀ t : Fin (k - 2), Sum.inr (e, t) ∈ powerHyperedge H k e := fun t ↦
    (mem_powerHyperedge_inr_iff H k e (e, t)).mpr rfl
  rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k d m).mp hm with ⟨L, hL, hwalk, hLm⟩
  have hL' := (isCoveringRootedFamily_iff (powerHypergraph H k) k d L).mp hL
  have hwalk' : 0 < Hypermatrix.multiArcClosedWalkCount m := by
    rw [Hypermatrix.rootedTupleWalkCount_def, hLm] at hwalk
    convert hwalk using 2
  have hbal := (isBalanced_and_sum_pos_of_multiArcClosedWalkCount_pos hwalk').1
  have hbal_core : ∀ t : Fin (k - 2),
      k * m (Sum.inr (e, t)) (Sum.inl i) =
        m (Sum.inl i) (Sum.inl j) + m (Sum.inl j) (Sum.inl i) +
          ∑ t' : Fin (k - 2), m (Sum.inr (e, t')) (Sum.inl i) := fun t ↦ by
    have hbal_t := (DirectedMultigraph.isBalanced_ofArcMult_iff m).mp hbal (Sum.inr (e, t))
    have hout : ∑ u : PowerVert H k, m (Sum.inr (e, t)) u =
        (k - 1) * m (Sum.inr (e, t)) (Sum.inl i) := by
      rw [sum_powerHyperedge_of_support e rfl (fun u ↦ m (Sum.inr (e, t)) u) fun u hu ↦
        powerEulerian_arcMult_zero_of_not_same_hyperedge hk2 hm (Or.inr fun e' ⟨h1, h2⟩ ↦ by
          have he' : e' = e := mem_powerHyperedge_unique_of_inr h1
          exact hu (he' ▸ h2))]
      have htj : m (Sum.inr (e, t)) (Sum.inl j) = m (Sum.inr (e, t)) (Sum.inl i) :=
        powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm (hcore t) hj hi Sum.inr_ne_inl
          Sum.inr_ne_inl
      have hcore_sum : ∑ t' : Fin (k - 2), m (Sum.inr (e, t)) (Sum.inr (e, t')) =
          (k - 3) * m (Sum.inr (e, t)) (Sum.inl i) := by
        have hterm : ∀ t' : Fin (k - 2),
            m (Sum.inr (e, t)) (Sum.inr (e, t')) =
              if t' = t then 0 else m (Sum.inr (e, t)) (Sum.inl i) := fun t' ↦ by
          split_ifs with ht
          · subst ht
            exact powerEulerian_arcMult_zero_of_not_same_hyperedge hk2 hm (Or.inl rfl)
          · exact powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm (hcore t) (hcore t') hi
              (fun h ↦ ht (congrArg Prod.snd (Sum.inr.inj h)).symm) Sum.inr_ne_inl
        simp_rw [hterm]
        exact sum_ite_ne_self_fin hk t _
      rw [htj, hcore_sum]
      have h11 : 1 + 1 + (k - 3) = k - 1 := by omega
      calc
        m (Sum.inr (e, t)) (Sum.inl i) + m (Sum.inr (e, t)) (Sum.inl i) +
            (k - 3) * m (Sum.inr (e, t)) (Sum.inl i)
            = (1 + 1 + (k - 3)) * m (Sum.inr (e, t)) (Sum.inl i) := by ring
        _ = (k - 1) * m (Sum.inr (e, t)) (Sum.inl i) := by rw [h11]
    have hin : ∑ u : PowerVert H k, m u (Sum.inr (e, t)) + m (Sum.inr (e, t)) (Sum.inl i) =
        m (Sum.inl i) (Sum.inl j) + m (Sum.inl j) (Sum.inl i) +
          ∑ t' : Fin (k - 2), m (Sum.inr (e, t')) (Sum.inl i) := by
      rw [sum_powerHyperedge_of_support e rfl (fun u ↦ m u (Sum.inr (e, t))) fun u hu ↦
        powerEulerian_arcMult_zero_of_not_same_hyperedge hk2 hm (Or.inr fun e' ⟨h1, h2⟩ ↦ by
          have he' : e' = e := mem_powerHyperedge_unique_of_inr h2
          exact hu (he' ▸ h1))]
      have hit : m (Sum.inl i) (Sum.inr (e, t)) = m (Sum.inl i) (Sum.inl j) :=
        powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm hi (hcore t) hj Sum.inl_ne_inr
          (fun h ↦ hne_ij (Sum.inl.inj h))
      have hjt : m (Sum.inl j) (Sum.inr (e, t)) = m (Sum.inl j) (Sum.inl i) :=
        powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm hj (hcore t) hi Sum.inl_ne_inr
          (fun h ↦ hne_ij (Sum.inl.inj h).symm)
      have hsum_add : (∑ t' : Fin (k - 2), m (Sum.inr (e, t')) (Sum.inr (e, t))) +
          m (Sum.inr (e, t)) (Sum.inl i) =
          ∑ t' : Fin (k - 2), m (Sum.inr (e, t')) (Sum.inl i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
        have hdiag : m (Sum.inr (e, t)) (Sum.inr (e, t)) = 0 :=
          powerEulerian_arcMult_zero_of_not_same_hyperedge hk2 hm (Or.inl rfl)
        rw [hdiag, zero_add, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun t' ht' ↦ ?_
        have hne : t' ≠ t := (Finset.mem_erase.mp ht').1
        exact powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm (hcore t') (hcore t) hi
          (fun h ↦ hne (congrArg Prod.snd (Sum.inr.inj h))) Sum.inr_ne_inl
      rw [hit, hjt, add_assoc, hsum_add]
    have hmul : (k - 1) * m (Sum.inr (e, t)) (Sum.inl i) + m (Sum.inr (e, t)) (Sum.inl i) =
        k * m (Sum.inr (e, t)) (Sum.inl i) := by
      have hk1 : (k - 1) + 1 = k := by omega
      calc
        (k - 1) * m (Sum.inr (e, t)) (Sum.inl i) + m (Sum.inr (e, t)) (Sum.inl i)
            = ((k - 1) + 1) * m (Sum.inr (e, t)) (Sum.inl i) := by ring
        _ = k * m (Sum.inr (e, t)) (Sum.inl i) := by rw [hk1]
    rw [← hmul, ← hout, ← hbal_t, hin]
  have hconst_core : ∀ t : Fin (k - 2), m (Sum.inr (e, t)) (Sum.inl i) = m v (Sum.inl i) := by
    intro t
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) ((hbal_core t).trans (hbal_core idx).symm)
  have heq_two : m (Sum.inl i) (Sum.inl j) + m (Sum.inl j) (Sum.inl i) = 2 * m v (Sum.inl i) := by
    have h := hbal_core idx
    change k * m v (Sum.inl i) =
      m (Sum.inl i) (Sum.inl j) + m (Sum.inl j) (Sum.inl i) +
        ∑ t' : Fin (k - 2), m (Sum.inr (e, t')) (Sum.inl i) at h
    have hsum_c : ∑ t' : Fin (k - 2), m (Sum.inr (e, t')) (Sum.inl i) =
        (k - 2) * m v (Sum.inl i) := by
      rw [Finset.sum_congr rfl fun t' _ ↦ hconst_core t', Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hsum_c] at h
    have hsub : 2 * m v (Sum.inl i) + (k - 2) * m v (Sum.inl i) = k * m v (Sum.inl i) := by
      have hk22 : 2 + (k - 2) = k := by omega
      calc
        2 * m v (Sum.inl i) + (k - 2) * m v (Sum.inl i)
            = (2 + (k - 2)) * m v (Sum.inl i) := by ring
        _ = k * m v (Sum.inl i) := by rw [hk22]
    omega
  have hsym_v : m v (Sum.inl i) = m v (Sum.inl j) :=
    powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm (hcore idx) hi hj Sum.inr_ne_inl Sum.inr_ne_inl
  have hpos_v : 1 ≤ m v (Sum.inl i) := by
    obtain ⟨r, tail, htail, hrange⟩ := hL'.2 (powerHyperedge H k e)
      ((mem_edgeSet_powerHypergraph_iff H k _).mpr ⟨e, rfl⟩)
    have hr_mem : r ∈ powerHyperedge H k e :=
      hrange ▸ ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply]⟩
    have hmult_pos : ∀ u ∈ powerHyperedge H k e, r ≠ u → 1 ≤ m r u := fun u hu hru ↦ by
      rw [← hLm, rootedTupleArcMult_eq_countP_of_mem_powerHyperedge hk2 hL hru hr_mem hu]
      have hterm : 1 ∈ (L.1 r).map fun α ↦
          by classical exact if Set.range (Hypermatrix.rootedIdx r α) =
            powerHyperedge H k e then 1 else 0 := by
        refine List.mem_map.mpr ⟨tail, htail, ?_⟩
        simp [hrange]
      exact List.le_sum_of_mem hterm
    cases r with
    | inl w =>
      have hw : w ∈ s(i, j) := (mem_powerHyperedge_inl_iff H k e w).mp hr_mem
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · have h1 := hmult_pos (Sum.inl j) hj (fun h ↦ hne_ij (Sum.inl.inj h))
        omega
      · have h1 := hmult_pos (Sum.inl i) hi (fun h ↦ hne_ij (Sum.inl.inj h).symm)
        omega
    | inr p =>
      rcases p with ⟨e', t⟩
      have he' : e' = e := (mem_powerHyperedge_unique_of_inr hr_mem).symm
      subst he'
      have h1 := hmult_pos (Sum.inl i) hi Sum.inr_ne_inl
      rwa [hconst_core t] at h1
  exact ⟨heq_two, hsym_v, hpos_v⟩

/-! ### 3. Restriction `D*`, Lift `D* ↦ D`, Degree Sums, and Lemma 4.2 -/

/-- Restriction `m*` of a power-hypergraph arc-multiplicity matrix `m` to original vertices `W`. -/
def restrictArcMult {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (m : PowerVert H k → PowerVert H k → ℕ) : W → W → ℕ :=
  fun i j ↦ m (Sum.inl i) (Sum.inl j)

/-- Unapplied definition of `restrictArcMult`. -/
theorem restrictArcMult_def {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (m : PowerVert H k → PowerVert H k → ℕ) :
    restrictArcMult m = fun i j ↦ m (Sum.inl i) (Sum.inl j) := by
  rfl

/-- Evaluation of `restrictArcMult`. -/
@[simp]
theorem restrictArcMult_apply {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (m : PowerVert H k → PowerVert H k → ℕ) (i j : W) :
    restrictArcMult m i j = m (Sum.inl i) (Sum.inl j) := by
  rfl

/-- Canonical lift `D* ↦ D` reconstructing a power-hypergraph arc-multiplicity matrix on
`PowerVert H k` from a base arc-multiplicity matrix `mStar` on `W` via Lemma 4.1. -/
noncomputable def liftArcMult {W : Type*} (H : SimpleGraph W) (k : ℕ) (mStar : W → W → ℕ) :
    PowerVert H k → PowerVert H k → ℕ := by
  classical
  exact fun x y ↦
    if x = y then 0
    else match x, y with
      | Sum.inl i, Sum.inl j => if H.Adj i j then mStar i j else 0
      | Sum.inl i, Sum.inr (e, _) =>
        if h : i ∈ e.1 then mStar i (Sym2.Mem.other h) else 0
      | Sum.inr (e, _), y =>
        if y ∈ powerHyperedge H k e then
          Sym2.lift ⟨fun i j ↦ (mStar i j + mStar j i) / 2, fun _ _ ↦ by dsimp only; rw [add_comm]⟩
            e.1
        else 0

/-- Evaluation of `liftArcMult` on equal vertices is `0`. -/
@[simp]
theorem liftArcMult_self {W : Type*} (H : SimpleGraph W) (k : ℕ) (mStar : W → W → ℕ)
    (x : PowerVert H k) : liftArcMult H k mStar x x = 0 := by
  classical
  change (if x = x then 0 else _) = 0
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `liftArcMult` on two original vertices. -/
@[simp]
theorem liftArcMult_inl_inl {W : Type*} (H : SimpleGraph W) (k : ℕ) (mStar : W → W → ℕ)
    (i j : W) :
    liftArcMult H k mStar (Sum.inl i) (Sum.inl j) =
      by classical exact if H.Adj i j then mStar i j else 0 := by
  classical
  change (if (Sum.inl i : PowerVert H k) = Sum.inl j then 0
    else if H.Adj i j then mStar i j else 0) = _
  by_cases hij : H.Adj i j
  · have hne : (Sum.inl i : PowerVert H k) ≠ Sum.inl j := fun h ↦ H.ne_of_adj hij (Sum.inl.inj h)
    simp [hne, hij]
  · by_cases heq : i = j <;> simp [heq, hij]

/-- Evaluation of `liftArcMult` from an original vertex `i` to a core vertex of `s(i, j)`. -/
theorem liftArcMult_inl_inr_of_adj {W : Type*} (H : SimpleGraph W) (k : ℕ) (mStar : W → W → ℕ)
    {i j : W} (hij : H.Adj i j) (t : Fin (k - 2)) :
    liftArcMult H k mStar (Sum.inl i) (Sum.inr (⟨s(i, j), H.mem_edgeSet.mpr hij⟩, t)) =
      mStar i j := by
  classical
  change (if (Sum.inl i : PowerVert H k) = Sum.inr (⟨s(i, j), H.mem_edgeSet.mpr hij⟩, t) then 0
    else if h : i ∈ (⟨s(i, j), H.mem_edgeSet.mpr hij⟩ : H.edgeSet).1 then
      mStar i (Sym2.Mem.other h) else 0) = mStar i j
  simp only [reduceCtorEq, ↓reduceIte]
  have hi : i ∈ (⟨s(i, j), H.mem_edgeSet.mpr hij⟩ : H.edgeSet).1 := Sym2.mem_mk_left i j
  split_ifs with h
  · rw [sym2_other_mk_left]
  · exact absurd hi h

/-- Evaluation of `liftArcMult` from `Sum.inl i` to a core vertex of an edge not containing `i`. -/
theorem liftArcMult_inl_inr_of_not_mem {W : Type*} (H : SimpleGraph W) (k : ℕ)
    (mStar : W → W → ℕ) {i : W} {e : H.edgeSet} (hi : i ∉ e.1) (t : Fin (k - 2)) :
    liftArcMult H k mStar (Sum.inl i) (Sum.inr (e, t)) = 0 := by
  classical
  change (if (Sum.inl i : PowerVert H k) = Sum.inr (e, t) then 0
    else if h : i ∈ e.1 then mStar i (Sym2.Mem.other h) else 0) = 0
  simp [hi]

/-- Evaluation of `liftArcMult` from a core vertex to another vertex of the same hyperedge. -/
theorem liftArcMult_inr_of_mem {W : Type*} (H : SimpleGraph W) (k : ℕ) (mStar : W → W → ℕ)
    {i j : W} (hij : H.Adj i j) (t : Fin (k - 2)) {y : PowerVert H k}
    (hy : y ∈ powerHyperedge H k ⟨s(i, j), H.mem_edgeSet.mpr hij⟩)
    (hne : Sum.inr (⟨s(i, j), H.mem_edgeSet.mpr hij⟩, t) ≠ y) :
    liftArcMult H k mStar (Sum.inr (⟨s(i, j), H.mem_edgeSet.mpr hij⟩, t)) y =
      (mStar i j + mStar j i) / 2 := by
  classical
  change (if Sum.inr (⟨s(i, j), H.mem_edgeSet.mpr hij⟩, t) = y then 0
    else if y ∈ powerHyperedge H k ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ then
      Sym2.lift ⟨fun a b ↦ (mStar a b + mStar b a) / 2, fun _ _ ↦ by dsimp only; rw [add_comm]⟩
        s(i, j)
    else 0) = _
  simp [hne, hy]

/-- Evaluation of `liftArcMult` from a core vertex to a vertex outside its hyperedge is `0`. -/
theorem liftArcMult_inr_of_not_mem {W : Type*} (H : SimpleGraph W) (k : ℕ)
    (mStar : W → W → ℕ) {e : H.edgeSet} (t : Fin (k - 2)) {y : PowerVert H k}
    (hy : y ∉ powerHyperedge H k e) :
    liftArcMult H k mStar (Sum.inr (e, t)) y = 0 := by
  classical
  change (if Sum.inr (e, t) = y then 0
    else if y ∈ powerHyperedge H k e then _ else 0) = 0
  split_ifs <;> simp_all

/-- Outgoing arc sum of `liftArcMult H k mStar` at an original vertex `Sum.inl i`. -/
theorem sum_out_liftArcMult_inl {W : Type*} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hk : 3 ≤ k) {mStar : W → W → ℕ} (hsupp : ∀ i j : W, ¬ H.Adj i j → mStar i j = 0) (i : W) :
    ∑ y : PowerVert H k, liftArcMult H k mStar (Sum.inl i) y = (k - 1) * ∑ j : W, mStar i j := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  rw [sum_powerVert H k]
  have hL : ∑ j : W, liftArcMult H k mStar (Sum.inl i) (Sum.inl j) = ∑ j : W, mStar i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [liftArcMult_inl_inl]
    split_ifs with hij
    · rfl
    · exact (hsupp i j hij).symm
  have hR : ∑ p : H.edgeSet × Fin (k - 2), liftArcMult H k mStar (Sum.inl i) (Sum.inr p) =
      (k - 2) * ∑ j : W, mStar i j := by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ t : Fin (k - 2),
        ∑ e : H.edgeSet, liftArcMult H k mStar (Sum.inl i) (Sum.inr (e, t)) =
          ∑ j : W, mStar i j := by
      intro t
      let f : { j : W // H.Adj i j } → H.edgeSet := fun j ↦ ⟨s(i, j.1), H.mem_edgeSet.mpr j.2⟩
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ h
        have hs : s(i, j₁.1) = s(i, j₂.1) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact absurd h1 (H.ne_of_adj j₂.2)
      have hsub : ∑ e ∈ Finset.univ.image f, liftArcMult H k mStar (Sum.inl i) (Sum.inr (e, t)) =
          ∑ e : H.edgeSet, liftArcMult H k mStar (Sum.inl i) (Sum.inr (e, t)) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
        by_cases hi : i ∈ e.1
        · exfalso
          let j := Sym2.Mem.other hi
          have hs : s(i, j) = e.1 := Sym2.other_spec hi
          have hij : H.Adj i j := H.mem_edgeSet.mp (hs.symm ▸ e.2)
          exact he (Finset.mem_image.mpr ⟨⟨j, hij⟩, Finset.mem_univ _, Subtype.ext hs⟩)
        · exact liftArcMult_inl_inr_of_not_mem H k mStar hi t
      rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
      have hterm : ∀ j : { j : W // H.Adj i j },
          liftArcMult H k mStar (Sum.inl i) (Sum.inr (f j, t)) = mStar i j.1 := fun ⟨j, hij⟩ ↦
        liftArcMult_inl_inr_of_adj H k mStar hij t
      simp_rw [hterm]
      rw [← Finset.sum_subtype (Finset.univ.filter fun j : W ↦ H.Adj i j) (fun _ ↦ by simp)]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hsupp i j (by simpa using hj)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hL, hR]
  have hk12 : 1 + (k - 2) = k - 1 := by omega
  calc
    (∑ j : W, mStar i j) + (k - 2) * ∑ j : W, mStar i j
        = (1 + (k - 2)) * ∑ j : W, mStar i j := by ring
    _ = (k - 1) * ∑ j : W, mStar i j := by rw [hk12]

/-- Twice the incoming arc sum of `liftArcMult H k mStar` at `Sum.inl i`. -/
theorem two_mul_sum_in_liftArcMult_inl {W : Type*} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hk : 3 ≤ k) {mStar : W → W → ℕ}
    (hsupp : ∀ i j : W, ¬ H.Adj i j → mStar i j = 0)
    (heven : ∀ i j : W, H.Adj i j → Even (mStar i j + mStar j i)) (i : W) :
    2 * ∑ y : PowerVert H k, liftArcMult H k mStar y (Sum.inl i) =
      (k - 2) * (∑ j : W, mStar i j) + k * (∑ j : W, mStar j i) := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  rw [sum_powerVert H k, mul_add]
  have hL : ∑ j : W, liftArcMult H k mStar (Sum.inl j) (Sum.inl i) = ∑ j : W, mStar j i := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [liftArcMult_inl_inl]
    split_ifs with hji
    · rfl
    · exact (hsupp j i hji).symm
  have hR : 2 * ∑ p : H.edgeSet × Fin (k - 2), liftArcMult H k mStar (Sum.inr p) (Sum.inl i) =
      (k - 2) * ((∑ j : W, mStar i j) + ∑ j : W, mStar j i) := by
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    have hinner : ∀ t : Fin (k - 2),
        2 * ∑ e : H.edgeSet, liftArcMult H k mStar (Sum.inr (e, t)) (Sum.inl i) =
          (∑ j : W, mStar i j) + ∑ j : W, mStar j i := by
      intro t
      let f : { j : W // H.Adj i j } → H.edgeSet := fun j ↦ ⟨s(i, j.1), H.mem_edgeSet.mpr j.2⟩
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ h
        have hs : s(i, j₁.1) = s(i, j₂.1) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact absurd h1 (H.ne_of_adj j₂.2)
      have hsub : ∑ e ∈ Finset.univ.image f, liftArcMult H k mStar (Sum.inr (e, t)) (Sum.inl i) =
          ∑ e : H.edgeSet, liftArcMult H k mStar (Sum.inr (e, t)) (Sum.inl i) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
        by_cases hi : Sum.inl i ∈ powerHyperedge H k e
        · exfalso
          have hi' : i ∈ e.1 := (mem_powerHyperedge_inl_iff H k e i).mp hi
          let j := Sym2.Mem.other hi'
          have hs : s(i, j) = e.1 := Sym2.other_spec hi'
          have hij : H.Adj i j := H.mem_edgeSet.mp (hs.symm ▸ e.2)
          exact he (Finset.mem_image.mpr ⟨⟨j, hij⟩, Finset.mem_univ _, Subtype.ext hs⟩)
        · exact liftArcMult_inr_of_not_mem H k mStar t hi
      rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h), Finset.mul_sum]
      have hterm : ∀ j : { j : W // H.Adj i j },
          2 * liftArcMult H k mStar (Sum.inr (f j, t)) (Sum.inl i) = mStar i j.1 + mStar j.1 i := by
        rintro ⟨j, hij⟩
        dsimp only
        rw [liftArcMult_inr_of_mem H k mStar hij t
          ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i j)) Sum.inr_ne_inl]
        rcases heven i j hij with ⟨r, hr⟩
        omega
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subtype (Finset.univ.filter fun j : W ↦ H.Adj i j) (fun _ ↦ by simp)
          (fun j ↦ mStar i j)]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hsupp i j (by simpa using hj)
      · rw [← Finset.sum_subtype (Finset.univ.filter fun j : W ↦ H.Adj i j) (fun _ ↦ by simp)
          (fun j ↦ mStar j i)]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
          hsupp j i fun h ↦ (by simpa using hj : ¬ H.Adj i j) h.symm
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hL, hR]
  have hk22 : 2 + (k - 2) = k := by omega
  calc
    2 * (∑ j : W, mStar j i) + (k - 2) * ((∑ j : W, mStar i j) + ∑ j : W, mStar j i)
        = (k - 2) * (∑ j : W, mStar i j) + (2 + (k - 2)) * (∑ j : W, mStar j i) := by ring
    _ = (k - 2) * (∑ j : W, mStar i j) + k * (∑ j : W, mStar j i) := by rw [hk22]

/-- Outgoing arc sum of `liftArcMult H k mStar` at a core vertex. -/
theorem sum_out_liftArcMult_inr {W : Type*} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hk : 3 ≤ k) (mStar : W → W → ℕ) {a b : W} (hab : H.Adj a b) (t : Fin (k - 2)) :
    ∑ y : PowerVert H k,
        liftArcMult H k mStar (Sum.inr (⟨s(a, b), H.mem_edgeSet.mpr hab⟩, t)) y =
      (k - 1) * ((mStar a b + mStar b a) / 2) := by
  let e : H.edgeSet := ⟨s(a, b), H.mem_edgeSet.mpr hab⟩
  rw [sum_powerHyperedge_of_support e rfl
    (fun y ↦ liftArcMult H k mStar (Sum.inr (e, t)) y)
    (fun y hy ↦ liftArcMult_inr_of_not_mem H k mStar t hy)]
  rw [liftArcMult_inr_of_mem H k mStar hab t
      ((mem_powerHyperedge_inl_iff H k e a).mpr (Sym2.mem_mk_left a b)) Sum.inr_ne_inl,
    liftArcMult_inr_of_mem H k mStar hab t
      ((mem_powerHyperedge_inl_iff H k e b).mpr (Sym2.mem_mk_right a b)) Sum.inr_ne_inl]
  have hct : ∑ t' : Fin (k - 2),
      liftArcMult H k mStar (Sum.inr (e, t)) (Sum.inr (e, t')) =
      (k - 3) * ((mStar a b + mStar b a) / 2) := by
    have hterm : ∀ t' : Fin (k - 2),
        liftArcMult H k mStar (Sum.inr (e, t)) (Sum.inr (e, t')) =
          if t' = t then 0 else (mStar a b + mStar b a) / 2 := fun t' ↦ by
      split_ifs with ht
      · subst ht; exact liftArcMult_self H k mStar _
      · exact liftArcMult_inr_of_mem H k mStar hab t
          ((mem_powerHyperedge_inr_iff H k e _).mpr rfl)
          (fun h ↦ ht (congrArg Prod.snd (Sum.inr.inj h)).symm)
    simp_rw [hterm]
    exact sum_ite_ne_self_fin hk t _
  rw [hct]
  have h11 : 1 + 1 + (k - 3) = k - 1 := by omega
  calc
    (mStar a b + mStar b a) / 2 + (mStar a b + mStar b a) / 2 +
        (k - 3) * ((mStar a b + mStar b a) / 2)
        = (1 + 1 + (k - 3)) * ((mStar a b + mStar b a) / 2) := by ring
    _ = (k - 1) * ((mStar a b + mStar b a) / 2) := by rw [h11]

/-- Incoming arc sum of `liftArcMult H k mStar` at a core vertex. -/
theorem sum_in_liftArcMult_inr {W : Type*} [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hk : 3 ≤ k) (mStar : W → W → ℕ) {a b : W} (hab : H.Adj a b)
    (heven : Even (mStar a b + mStar b a)) (t : Fin (k - 2)) :
    ∑ y : PowerVert H k,
        liftArcMult H k mStar y (Sum.inr (⟨s(a, b), H.mem_edgeSet.mpr hab⟩, t)) =
      (k - 1) * ((mStar a b + mStar b a) / 2) := by
  let e : H.edgeSet := ⟨s(a, b), H.mem_edgeSet.mpr hab⟩
  rw [sum_powerHyperedge_of_support e rfl
    (fun y ↦ liftArcMult H k mStar y (Sum.inr (e, t))) fun y hy ↦ by
      cases y with
      | inl w =>
        have hw : w ∉ e.1 := fun h ↦ hy ((mem_powerHyperedge_inl_iff H k e w).mpr h)
        exact liftArcMult_inl_inr_of_not_mem H k mStar hw t
      | inr q =>
        rcases q with ⟨e', t'⟩
        have hnot : Sum.inr (e, t) ∉ powerHyperedge H k e' := fun h ↦
          hy ((mem_powerHyperedge_inr_iff H k e _).mpr
            ((mem_powerHyperedge_inr_iff H k e' _).mp h).symm)
        exact liftArcMult_inr_of_not_mem H k mStar t' hnot]
  have ha_term : liftArcMult H k mStar (Sum.inl a) (Sum.inr (e, t)) = mStar a b :=
    liftArcMult_inl_inr_of_adj H k mStar hab t
  have hb_term : liftArcMult H k mStar (Sum.inl b) (Sum.inr (e, t)) = mStar b a := by
    have hsub : e = ⟨s(b, a), H.mem_edgeSet.mpr hab.symm⟩ := Subtype.ext Sym2.eq_swap
    rw [hsub]
    exact liftArcMult_inl_inr_of_adj H k mStar hab.symm t
  have hct : ∑ t' : Fin (k - 2),
      liftArcMult H k mStar (Sum.inr (e, t')) (Sum.inr (e, t)) =
      (k - 3) * ((mStar a b + mStar b a) / 2) := by
    have hterm : ∀ t' : Fin (k - 2),
        liftArcMult H k mStar (Sum.inr (e, t')) (Sum.inr (e, t)) =
          if t' = t then 0 else (mStar a b + mStar b a) / 2 := fun t' ↦ by
      split_ifs with ht
      · subst ht; exact liftArcMult_self H k mStar _
      · exact liftArcMult_inr_of_mem H k mStar hab t'
          ((mem_powerHyperedge_inr_iff H k e _).mpr rfl)
          (fun h ↦ ht (congrArg Prod.snd (Sum.inr.inj h)))
    simp_rw [hterm]
    exact sum_ite_ne_self_fin hk t _
  have htwo : liftArcMult H k mStar (Sum.inl a) (Sum.inr (e, t)) +
      liftArcMult H k mStar (Sum.inl b) (Sum.inr (e, t)) = 2 * ((mStar a b + mStar b a) / 2) := by
    rw [ha_term, hb_term]
    rcases heven with ⟨r, hr⟩; omega
  rw [htwo, hct]
  have h23 : 2 + (k - 3) = k - 1 := by omega
  calc
    2 * ((mStar a b + mStar b a) / 2) + (k - 3) * ((mStar a b + mStar b a) / 2)
        = (2 + (k - 3)) * ((mStar a b + mStar b a) / 2) := by ring
    _ = (k - 1) * ((mStar a b + mStar b a) / 2) := by rw [h23]

/-- The finite set `𝔇*_d(H^{(k)})` of restricted base arc-multiplicity matrices. -/
noncomputable def baseEulerianArcMults {W : Type*} [Fintype W] (H : SimpleGraph W) (k d : ℕ) :
    Finset (W → W → ℕ) := by
  classical
  exact (powerEulerianArcMults H k d).image restrictArcMult

/-- Unapplied definition of `baseEulerianArcMults`. -/
theorem baseEulerianArcMults_def {W : Type*} [Fintype W] (H : SimpleGraph W) (k d : ℕ) :
    baseEulerianArcMults H k d = by
      classical exact (powerEulerianArcMults H k d).image restrictArcMult := by
  rfl

/-- Membership characterization for `baseEulerianArcMults`. -/
theorem mem_baseEulerianArcMults_iff {W : Type*} [Fintype W] (H : SimpleGraph W) (k d : ℕ)
    (mStar : W → W → ℕ) :
    mStar ∈ baseEulerianArcMults H k d ↔
      ∃ m ∈ powerEulerianArcMults H k d, restrictArcMult m = mStar := by
  classical
  rw [baseEulerianArcMults_def, Finset.mem_image]

/-- For `3 ≤ k` and `m ∈ 𝔇_d(H^{(k)})`, `liftArcMult` reconstructs `m` from `restrictArcMult m`. -/
theorem liftArcMult_restrictArcMult {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k d : ℕ} (hk : 3 ≤ k)
    {m : PowerVert H k → PowerVert H k → ℕ} (hm : m ∈ powerEulerianArcMults H k d) :
    liftArcMult H k (restrictArcMult m) = m := by
  classical
  have hk2 : 2 ≤ k := by omega
  funext x y
  by_cases hxy : x = y
  · subst hxy
    rw [liftArcMult_self,
      powerEulerian_arcMult_zero_of_not_same_hyperedge hk2 hm (Or.inl rfl)]
  · cases x with
    | inl i =>
      cases y with
      | inl j =>
        rw [liftArcMult_inl_inl]
        split_ifs with hij
        · rfl
        · symm
          refine powerEulerian_arcMult_zero_of_not_same_hyperedge hk2 hm
            (Or.inr fun e ⟨hi, hj⟩ ↦ ?_)
          have hi' : i ∈ e.1 := (mem_powerHyperedge_inl_iff H k e i).mp hi
          have hj' : j ∈ e.1 := (mem_powerHyperedge_inl_iff H k e j).mp hj
          have hne_ij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
          have heq : e.1 = s(i, j) := by
            rcases e with ⟨e, _⟩
            induction e using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff] at hi' hj'
              rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
              · exact absurd rfl hne_ij
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hne_ij
          exact hij (H.mem_edgeSet.mp (heq ▸ e.2))
      | inr p =>
        rcases p with ⟨⟨e, he⟩, t⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := H.mem_edgeSet.mp he
          by_cases hi : i ∈ s(a, b)
          · simp only [Sym2.mem_iff] at hi
            rcases hi with hia | hib
            · subst hia
              rw [liftArcMult_inl_inr_of_adj H k (restrictArcMult m) hab t]
              exact powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm
                ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i b))
                ((mem_powerHyperedge_inl_iff H k _ b).mpr (Sym2.mem_mk_right i b))
                ((mem_powerHyperedge_inr_iff H k _ _).mpr rfl)
                (fun h ↦ H.ne_of_adj hab (Sum.inl.inj h)) Sum.inl_ne_inr
            · subst hib
              have hsub : (⟨s(a, i), he⟩ : H.edgeSet) = ⟨s(i, a), H.mem_edgeSet.mpr hab.symm⟩ :=
                Subtype.ext Sym2.eq_swap
              rw [hsub, liftArcMult_inl_inr_of_adj H k (restrictArcMult m) hab.symm t]
              exact powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm
                ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i a))
                ((mem_powerHyperedge_inl_iff H k _ a).mpr (Sym2.mem_mk_right i a))
                ((mem_powerHyperedge_inr_iff H k _ _).mpr rfl)
                (fun h ↦ H.ne_of_adj hab.symm (Sum.inl.inj h)) Sum.inl_ne_inr
          · rw [liftArcMult_inl_inr_of_not_mem H k (restrictArcMult m) hi t]
            symm
            refine powerEulerian_arcMult_zero_of_not_same_hyperedge hk2 hm
              (Or.inr fun e' ⟨h1, h2⟩ ↦ ?_)
            have he' : e' = ⟨s(a, b), he⟩ := mem_powerHyperedge_unique_of_inr h2
            subst he'
            exact hi ((mem_powerHyperedge_inl_iff H k _ i).mp h1)
    | inr p =>
      rcases p with ⟨⟨e, he⟩, t⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := H.mem_edgeSet.mp he
        by_cases hy : y ∈ powerHyperedge H k ⟨s(a, b), he⟩
        · rw [liftArcMult_inr_of_mem H k (restrictArcMult m) hab t hy hxy]
          have hcore := (powerEulerian_core_arcMult hk hm hab t).1
          have hdiv : (m (Sum.inl a) (Sum.inl b) + m (Sum.inl b) (Sum.inl a)) / 2 =
              m (Sum.inr (⟨s(a, b), he⟩, t)) (Sum.inl a) := by
            omega
          rw [restrictArcMult_apply, restrictArcMult_apply, hdiv]
          exact powerEulerian_arcMult_eq_of_mem_hyperedge hk2 hm
            ((mem_powerHyperedge_inr_iff H k _ _).mpr rfl)
            ((mem_powerHyperedge_inl_iff H k _ a).mpr (Sym2.mem_mk_left a b))
            hy Sum.inr_ne_inl hxy
        · rw [liftArcMult_inr_of_not_mem H k (restrictArcMult m) t hy]
          symm
          refine powerEulerian_arcMult_zero_of_not_same_hyperedge hk2 hm
            (Or.inr fun e' ⟨h1, h2⟩ ↦ ?_)
          have he' : e' = ⟨s(a, b), he⟩ := mem_powerHyperedge_unique_of_inr h1
          subst he'
          exact hy h2

/-- `restrictArcMult` is injective on `powerEulerianArcMults H k d` (`3 ≤ k`). -/
theorem restrictArcMult_injOn_powerEulerianArcMults {W : Type*} [Fintype W]
    {H : SimpleGraph W} {k d : ℕ} (hk : 3 ≤ k) :
    Set.InjOn (restrictArcMult (H := H) (k := k)) (powerEulerianArcMults H k d : Set _) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [← liftArcMult_restrictArcMult hk hm₁, ← liftArcMult_restrictArcMult hk hm₂, heq]

/-- Helper: `restrictArcMult m` vanishes off `H.Adj` and has even edge sums on `H.Adj`. -/
theorem restrictArcMult_supp_and_even {W : Type*} [Fintype W] {H : SimpleGraph W}
    {k d : ℕ} (hk : 3 ≤ k) {m : PowerVert H k → PowerVert H k → ℕ}
    (hm : m ∈ powerEulerianArcMults H k d) :
    (∀ i j : W, ¬ H.Adj i j → restrictArcMult m i j = 0) ∧
      (∀ i j : W, H.Adj i j → Even (restrictArcMult m i j + restrictArcMult m j i)) := by
  classical
  refine ⟨fun i j hnot ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← liftArcMult_restrictArcMult hk hm, restrictArcMult_apply, liftArcMult_inl_inl]
    simp [hnot]
  · have hcore := (powerEulerian_core_arcMult hk hm hij ⟨0, by omega⟩).1
    simp only [restrictArcMult_apply]
    exact ⟨m (Sum.inr (⟨s(i, j), H.mem_edgeSet.mpr hij⟩, ⟨0, by omega⟩)) (Sum.inl i), by omega⟩

/-- Lemma 4.2 (balance): for `3 ≤ k` and `m ∈ 𝔇_d(H^{(k)})`,
the restricted multi-digraph `D* = ofArcMult (restrictArcMult m)` is balanced. -/
theorem isBalanced_restrictArcMult_of_mem_powerEulerianArcMults {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} {k d : ℕ} (hk : 3 ≤ k)
    {m : PowerVert H k → PowerVert H k → ℕ} (hm : m ∈ powerEulerianArcMults H k d) :
    (DirectedMultigraph.ofArcMult (restrictArcMult m)).IsBalanced := by
  classical
  rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k d m).mp hm with ⟨L, _, hwalk, hLm⟩
  have hwalk' : 0 < Hypermatrix.multiArcClosedWalkCount m := by
    rw [Hypermatrix.rootedTupleWalkCount_def, hLm] at hwalk
    convert hwalk using 2
  have hbal := (isBalanced_and_sum_pos_of_multiArcClosedWalkCount_pos hwalk').1
  obtain ⟨hsupp, heven⟩ := restrictArcMult_supp_and_even hk hm
  refine (DirectedMultigraph.isBalanced_ofArcMult_iff (restrictArcMult m)).mpr fun i ↦ ?_
  have hbi := (DirectedMultigraph.isBalanced_ofArcMult_iff m).mp hbal (Sum.inl i)
  have hlift := liftArcMult_restrictArcMult hk hm
  have h1 := two_mul_sum_in_liftArcMult_inl hk hsupp heven i
  have h2 := sum_out_liftArcMult_inl hk hsupp i
  rw [hlift] at h1 h2
  rw [hbi, h2] at h1
  have hmul : k * (∑ j : W, restrictArcMult m i j) = k * (∑ j : W, restrictArcMult m j i) := by
    have h2k : 2 * (k - 1) = (k - 2) + k := by omega
    have h1' : ((k - 2) + k) * (∑ j : W, restrictArcMult m i j) =
        (k - 2) * (∑ j : W, restrictArcMult m i j) + k * (∑ j : W, restrictArcMult m j i) := by
      rw [← h2k, mul_assoc]
      exact h1
    rw [add_mul] at h1'
    exact Nat.add_left_cancel h1'
  exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul).symm

/-- In a connected graph with at least one edge, every vertex has a neighbor. -/
theorem exists_adj_of_connected_edgeSet_nonempty {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hedge : H.edgeSet.Nonempty) (i : W) : ∃ j : W, H.Adj i j := by
  rcases hedge with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.Adj a b := H.mem_edgeSet.mp he
    by_cases hia : i = a
    · exact ⟨b, hia ▸ hab⟩
    · obtain ⟨p⟩ := hconn i a
      cases p with
      | nil => exact absurd rfl hia
      | @cons _ j _ hij _ => exact ⟨j, hij⟩

/-- Every vertex of `H^{(k)}` lies in some hyperedge when `H` is connected and nonempty-edged. -/
theorem powerHypergraph_vertex_covered {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hedge : H.edgeSet.Nonempty) (k : ℕ) :
    ∀ x : PowerVert H k, ∃ s ∈ (powerHypergraph H k).edgeSet, x ∈ s := by
  intro x
  cases x with
  | inl i =>
    obtain ⟨j, hij⟩ := exists_adj_of_connected_edgeSet_nonempty hconn hedge i
    exact ⟨powerHyperedge H k ⟨s(i, j), H.mem_edgeSet.mpr hij⟩,
      (mem_edgeSet_powerHypergraph_iff H k _).mpr ⟨⟨s(i, j), H.mem_edgeSet.mpr hij⟩, rfl⟩,
      (mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i j)⟩
  | inr p =>
    exact ⟨powerHyperedge H k p.1,
      (mem_edgeSet_powerHypergraph_iff H k _).mpr ⟨p.1, rfl⟩,
      (mem_powerHyperedge_inr_iff H k p.1 p).mpr rfl⟩

/-- Lemma 4.2 (positive outdegrees): for connected `H` with at least one edge, `3 ≤ k`, and
`m ∈ 𝔇_d(H^{(k)})`, every vertex of `D*` has positive outdegree. -/
theorem outdeg_restrictArcMult_pos_of_mem_powerEulerianArcMults {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} (hconn : H.Connected) (hedge : H.edgeSet.Nonempty)
    {k d : ℕ} (hk : 3 ≤ k) {m : PowerVert H k → PowerVert H k → ℕ}
    (hm : m ∈ powerEulerianArcMults H k d) (i : W) :
    0 < (DirectedMultigraph.ofArcMult (restrictArcMult m)).outdeg i := by
  have hbal := isBalanced_restrictArcMult_of_mem_powerEulerianArcMults hk hm
  obtain ⟨j, hij⟩ := exists_adj_of_connected_edgeSet_nonempty hconn hedge i
  have hcore := powerEulerian_core_arcMult hk hm hij ⟨0, by omega⟩
  have hsum_pos : 0 < restrictArcMult m i j + restrictArcMult m j i := by
    simp only [restrictArcMult_apply]; omega
  rw [DirectedMultigraph.outdeg_ofArcMult]
  by_cases h1 : 0 < restrictArcMult m i j
  · exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun v ↦ restrictArcMult m i v)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  · have h2 : 0 < restrictArcMult m j i := by omega
    rw [← (DirectedMultigraph.isBalanced_ofArcMult_iff (restrictArcMult m)).mp hbal i]
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun u ↦ restrictArcMult m u i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))

/-- Lemma 4.2 (Eulerian walk existence): for connected `H` with
at least one edge, `3 ≤ k`, and `m ∈ 𝔇_d(H^{(k)})`, `D*` admits a multi-arc Eulerian walk. -/
theorem multiArcWalkCount_restrictArcMult_pos_of_mem_powerEulerianArcMults {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} (hconn : H.Connected) (hedge : H.edgeSet.Nonempty)
    {k d : ℕ} (hk : 3 ≤ k) {m : PowerVert H k → PowerVert H k → ℕ}
    (hm : m ∈ powerEulerianArcMults H k d) :
    0 < DirectedMultigraph.multiArcWalkCount (restrictArcMult m) := by
  have : Nonempty W := hconn.nonempty
  refine multiArcWalkCount_pos_of_isBalanced_weaklyConnected
    (isBalanced_restrictArcMult_of_mem_powerEulerianArcMults hk hm)
    (outdeg_restrictArcMult_pos_of_mem_powerEulerianArcMults hconn hedge hk hm) ?_
  intro S hSne hSuniv
  obtain ⟨u₀, hu₀⟩ := hSne
  have hex : ∃ v₀ : W, v₀ ∉ S := by
    by_contra h
    push Not at h
    exact hSuniv (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨v₀, hv₀⟩ := hex
  obtain ⟨p⟩ := hconn u₀ v₀
  have hcross : ∀ {a b : W} (q : H.Walk a b), a ∈ S → b ∉ S →
      ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons x y z hxy _ ih =>
      intro hx hz
      by_cases hy : y ∈ S
      · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hcross p hu₀ hv₀
  have hcore := powerEulerian_core_arcMult hk hm huv ⟨0, by omega⟩
  refine ⟨u, hu, v, hv, ?_⟩
  simp only [restrictArcMult_apply]
  omega


end Papers.arxiv_2302_10496
