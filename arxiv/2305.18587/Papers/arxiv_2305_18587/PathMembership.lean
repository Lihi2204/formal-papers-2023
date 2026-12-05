module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18587.Defs

import Mathlib.Tactic.Ring

/-!
# Orthogonal Representations and Ideal Membership for LSS Path Polynomials

Formalization of the Section 1 real orthogonal-representation remark (`main.tex:146`) and
the Section 2 ideal-membership half of Theorem 2.1 (`main.tex:174–191`) for Lovász–Saks–Schrijver
ideals associated to trees, all proved under standard Lean axioms.

## Main declarations

- `IsOrthogonalRep`: orthogonal representation of a simple graph in `ℝ^d`.
- `eval_eq_zero_forall_mem_lssIdeal_iff_isOrthogonalRep`: vanishing set of `lssIdeal G ℝ d`
  coincides with the orthogonal representations of `Gᶜ` in `ℝ^d` (`main.tex:146`).
- `gOddPath_mem_lssTwoIdeal`, `gEvenPath_empty_mem_lssTwoIdeal`, `gEvenPath_mem_lssTwoIdeal`:
  membership of path polynomials in `lssTwoIdeal T K`.
- `ideal_span_treeGroebnerSet_eq_lssTwoIdeal`,
  `ideal_span_ascendingTreeGroebnerSet_eq_lssTwoIdeal`: both `treeGroebnerSet T K` and
  `ascendingTreeGroebnerSet T K` generate `lssTwoIdeal T K`.
-/

public section

namespace Papers.arxiv_2305_18587

/-! ### 1. Orthogonal Representations and Real Vanishing Locus (`main.tex:146`) -/

section OrthogonalRepresentations

/-- An *orthogonal representation* of a simple graph `G` in `ℝ^d` assigns a vector `u v : Fin d → ℝ`
to each vertex `v : V` such that `u i ⬝ u j = 0` whenever `{i, j}` is a non-edge of `G`
(`i ≠ j` and `¬ G.Adj i j`, `main.tex:146`). -/
def IsOrthogonalRep {V : Type*} (G : SimpleGraph V) (d : ℕ) (u : V → Fin d → ℝ) : Prop :=
  ∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → ∑ k : Fin d, u i k * u j k = 0

/-- Definitional equation for `IsOrthogonalRep`. -/
theorem isOrthogonalRep_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (u : V → Fin d → ℝ) :
    IsOrthogonalRep G d u =
      (∀ ⦃i j : V⦄, i ≠ j → ¬ G.Adj i j → ∑ k : Fin d, u i k * u j k = 0) := by rfl

/-- Over `ℝ`, a point `Function.uncurry u : V × Fin d → ℝ` lies in the vanishing locus of
`lssIdeal G ℝ d` if and only if `u` is an orthogonal representation of `Gᶜ` in `ℝ^d`
(`main.tex:146`). -/
theorem eval_eq_zero_forall_mem_lssIdeal_iff_isOrthogonalRep {V : Type*} (G : SimpleGraph V)
    (d : ℕ) (u : V → Fin d → ℝ) :
    (∀ f ∈ lssIdeal G ℝ d, MvPolynomial.eval (Function.uncurry u) f = 0) ↔
      IsOrthogonalRep Gᶜ d u := by
  have heval_gen (i j : V) :
      MvPolynomial.eval (Function.uncurry u) (lssGen d i j : MvPolynomial (V × Fin d) ℝ) =
        ∑ k : Fin d, u i k * u j k := by
    simp [lssGen_def]
  constructor
  · intro h i j hij hnc
    have hadj : G.Adj i j := by
      rw [SimpleGraph.compl_adj] at hnc
      exact by_contra fun hna ↦ hnc ⟨hij, hna⟩
    simpa only [heval_gen i j] using h (lssGen d i j) (lssGen_mem_lssIdeal ℝ d hadj)
  · intro hu f hf
    rw [lssIdeal_def] at hf
    change f ∈ RingHom.ker (MvPolynomial.eval (Function.uncurry u))
    refine (Ideal.span_le.mpr ?_) hf
    rintro _ ⟨i, j, hij, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, heval_gen i j]
    exact hu (G.ne_of_adj hij) fun hc ↦ by rw [SimpleGraph.compl_adj] at hc; exact hc.2 hij

end OrthogonalRepresentations

/-! ### 2. Ideal Membership `treeGroebnerSet T K ⊆ lssTwoIdeal T K` -/

section IdealMembership

private lemma interiorVertices_cons_cons {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {u a b v : V} (hadj1 : T.Adj u a) (hadj2 : T.Adj a b) {R : T.Walk b v}
    (hP : (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 R)).IsPath)
    (hbv : b ≠ v) :
    interiorVertices (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 R)) =
      insert a (insert b (interiorVertices R)) ∧
    a ∉ insert b (interiorVertices R) ∧ b ∉ interiorVertices R := by
  have hnd := hP.support_nodup
  simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
  rcases hnd with ⟨hu_nm, ha_nm, _⟩; push Not at hu_nm
  refine ⟨?_, ?_, start_notMem_interiorVertices R⟩
  · ext w; simp only [mem_interiorVertices, SimpleGraph.Walk.support_cons, List.mem_cons,
      Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hwR, hwu, hwv⟩
      · exact absurd rfl hwu
      · exact Or.inl rfl
      · exact (eq_or_ne w b).elim (Or.inr ∘ Or.inl) (fun h ↦ Or.inr (Or.inr ⟨hwR, h, hwv⟩))
    · rintro (rfl | rfl | ⟨hwR, hwb, hwv⟩)
      · exact ⟨Or.inr (Or.inl rfl), hu_nm.1.symm, fun h ↦ ha_nm (h ▸ R.end_mem_support)⟩
      · exact ⟨Or.inr (Or.inr R.start_mem_support), fun h ↦ hu_nm.2 (h ▸ R.start_mem_support), hbv⟩
      · exact ⟨Or.inr (Or.inr hwR), fun h ↦ hu_nm.2 (h ▸ hwR), hwv⟩
  · simp only [Finset.mem_insert, mem_interiorVertices, not_or, not_and]
    exact ⟨T.ne_of_adj hadj2, fun haR _ _ ↦ ha_nm haR⟩

private lemma gOddPath_mem_aux (n : ℕ) :
    ∀ {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K] [DecidableEq V]
      {u v : V} (P : T.Walk u v), P.length = n → P.IsPath → Odd P.length →
      gOddPath T K P ∈ lssTwoIdeal T K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V T K _ _ u v P hlen hP hodd; cases P with
    | nil => simp at hodd
    | @cons _ a _ hadj1 Q => cases Q with
      | nil =>
        have hint : interiorVertices (SimpleGraph.Walk.cons hadj1 .nil) = ∅ := by
          ext w; simp only [mem_interiorVertices, Finset.notMem_empty, iff_false, not_and,
            SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons]
          rintro (rfl | rfl | _) h1 h2 <;> simp_all
        rw [gOddPath_def, hint, Finset.prod_empty, mul_one, ← lssTwoGen_def]
        exact lssTwoGen_mem_lssTwoIdeal K hadj1
      | @cons _ b _ hadj2 R =>
        have hR : R.IsPath := hP.of_cons.of_cons
        have hRodd : Odd R.length := by
          rcases hodd with ⟨k, hk⟩; simp only [SimpleGraph.Walk.length_cons] at hk
          exact ⟨k - 1, by omega⟩
        have hbv : b ≠ v := by
          rintro rfl; cases R with
          | nil => simp at hRodd
          | cons _ q => exact absurd q.end_mem_support (List.nodup_cons.mp hR.support_nodup).1
        obtain ⟨hint, ha_nm, hb_nm⟩ := interiorVertices_cons_cons hadj1 hadj2 hP hbv
        set Z : MvPolynomial (V ⊕ V) K := ∏ w ∈ interiorVertices R, yVar w
        rw [show gOddPath T K (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 R)) =
            (yVar b * yVar v * Z) * lssTwoGen u a - (xVar u * xVar a) * gOddPath T K R +
              (xVar u * xVar v * Z) * lssTwoGen a b by
          rw [gOddPath_def, gOddPath_def, lssTwoGen_def, lssTwoGen_def, hint,
            Finset.prod_insert ha_nm, Finset.prod_insert hb_nm]; dsimp only [Z]; ring]
        exact add_mem (sub_mem (Ideal.mul_mem_left _ _ (lssTwoGen_mem_lssTwoIdeal K hadj1))
          (Ideal.mul_mem_left _ _ (ih R.length (by simp [← hlen]) T K R rfl hR hRodd)))
          (Ideal.mul_mem_left _ _ (lssTwoGen_mem_lssTwoIdeal K hadj2))

/-- Every odd-length path polynomial `gOddPath T K P` belongs to `lssTwoIdeal T K`. -/
theorem gOddPath_mem_lssTwoIdeal {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K]
    [DecidableEq V] {u v : V} {P : T.Walk u v} (hP : P.IsPath) (hodd : Odd P.length) :
    gOddPath T K P ∈ lssTwoIdeal T K :=
  gOddPath_mem_aux P.length T K P rfl hP hodd

private lemma gEvenPath_empty_mem_aux (n : ℕ) :
    ∀ {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K] [DecidableEq V]
      {u v : V} (P : T.Walk u v), P.length = n → P.IsPath → Even P.length →
      gEvenPath T K P ∅ ∈ lssTwoIdeal T K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V T K _ _ u v P hlen hP heven; cases P with
    | nil => rw [gEvenPath_def]; simp [sub_self]
    | @cons _ a _ hadj1 Q => cases Q with
      | nil => simp at heven
      | @cons _ b _ hadj2 R =>
        have hR : R.IsPath := hP.of_cons.of_cons
        have hReven : Even R.length := by
          rcases heven with ⟨k, hk⟩; simp only [SimpleGraph.Walk.length_cons] at hk
          exact ⟨k - 1, by omega⟩
        by_cases hbv : b = v
        · subst hbv; cases R with
          | cons _ q => exact absurd q.end_mem_support (List.nodup_cons.mp hR.support_nodup).1
          | nil =>
            have hint : interiorVertices
                (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil)) = {a} := by
              have hnd := hP.support_nodup
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.nodup_cons, List.mem_cons] at hnd
              ext w; simp only [mem_interiorVertices, SimpleGraph.Walk.support_cons,
                SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
                Finset.mem_singleton]
              exact ⟨fun ⟨hw, hwu, hwb⟩ ↦ by
                rcases hw with rfl | rfl | rfl <;>
                  [exact absurd rfl hwu; rfl; exact absurd rfl hwb],
                fun h ↦ by
                  subst h
                  exact ⟨Or.inr (Or.inl rfl), fun h' ↦ hnd.1 (Or.inl h'.symm),
                    fun h' ↦ hnd.2.1 (Or.inl h')⟩⟩
            rw [show gEvenPath T K
                (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil)) ∅ =
                xVar u * lssTwoGen a b - xVar b * lssTwoGen u a by
              rw [gEvenPath_def, lssTwoGen_def, lssTwoGen_def, hint]
              simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty, Finset.prod_singleton]
              ring]
            exact sub_mem (Ideal.mul_mem_left _ _ (lssTwoGen_mem_lssTwoIdeal K hadj2))
              (Ideal.mul_mem_left _ _ (lssTwoGen_mem_lssTwoIdeal K hadj1))
        · obtain ⟨hint, ha_nm, hb_nm⟩ := interiorVertices_cons_cons hadj1 hadj2 hP hbv
          set Z : MvPolynomial (V ⊕ V) K := ∏ w ∈ interiorVertices R \ ∅, yVar w
          rw [show gEvenPath T K
              (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 R)) ∅ =
              (xVar u * yVar v * Z) * lssTwoGen a b - (xVar v * yVar b * Z) * lssTwoGen u a -
                (xVar u * xVar a) * gEvenPath T K R ∅ by
            rw [gEvenPath_def, gEvenPath_def, lssTwoGen_def, lssTwoGen_def, hint]
            simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty]
            rw [Finset.prod_insert ha_nm, Finset.prod_insert hb_nm]
            dsimp only [Z]; simp only [Finset.sdiff_empty]; ring]
          exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ (lssTwoGen_mem_lssTwoIdeal K hadj2))
            (Ideal.mul_mem_left _ _ (lssTwoGen_mem_lssTwoIdeal K hadj1)))
            (Ideal.mul_mem_left _ _ (ih R.length (by simp [← hlen]) T K R rfl hR hReven))

/-- Every even-length path polynomial with empty odd subset `gEvenPath T K P ∅` belongs to
`lssTwoIdeal T K`. -/
theorem gEvenPath_empty_mem_lssTwoIdeal {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K]
    [DecidableEq V] {u v : V} {P : T.Walk u v} (hP : P.IsPath) (heven : Even P.length) :
    gEvenPath T K P ∅ ∈ lssTwoIdeal T K :=
  gEvenPath_empty_mem_aux P.length T K P rfl hP heven

private lemma gEvenPath_mem_aux (m : ℕ) :
    ∀ {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K] [DecidableEq V]
      {u v : V} (P : T.Walk u v) (O : Finset V), O.card = m → P.IsPath → Even P.length →
      IsOddSubset P O → gEvenPath T K P O ∈ lssTwoIdeal T K := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V T K _ _ u v P O hcard hP heven hO
    rcases O.eq_empty_or_nonempty with rfl | ⟨w, hwO_mem⟩
    · exact gEvenPath_empty_mem_lssTwoIdeal T K hP heven
    · have hwOdd : w ∈ oddPosVertices P := (isOddSubset_iff_subset_oddPosVertices.mp hO) hwO_mem
      have hwInt : w ∈ interiorVertices P := oddPosVertices_subset_interiorVertices hP hwOdd
      have hwSupp : w ∈ P.support := (mem_interiorVertices.mp hwInt).1
      let P1 := P.takeUntil w hwSupp; let P2 := P.dropUntil w hwSupp
      have hP1 := hP.takeUntil hwSupp; have hP2 := hP.dropUntil hwSupp
      have hev1 := even_length_takeUntil_of_mem_oddPosVertices hP hwOdd hwSupp
      have hev2 := even_length_dropUntil_of_mem_oddPosVertices hP heven hwOdd hwSupp
      let O' := O.erase w; let O1 := O' ∩ oddPosVertices P1; let O2 := O' ∩ oddPosVertices P2
      have hO_part : O = insert w O' := (Finset.insert_erase hwO_mem).symm
      have hO12_union : O1 ∪ O2 = O' := by
        rw [← Finset.inter_union_distrib_left,
          oddPosVertices_takeUntil_union_dropUntil hP heven hwOdd hwSupp]
        exact Finset.inter_eq_left.mpr fun z hz ↦ Finset.mem_sdiff.mpr
          ⟨isOddSubset_iff_subset_oddPosVertices.mp hO (Finset.mem_erase.mp hz).2,
            Finset.mem_singleton.not.mpr (Finset.mem_erase.mp hz).1⟩
      have hO12_disj : Disjoint O1 O2 :=
        (disjoint_oddPosVertices_takeUntil_dropUntil hP hwSupp).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hlt {A : Finset V} (hsub : A ⊆ O') : A.card < m :=
        (Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem hwO_mem).trans_eq hcard)
      have hI_part : interiorVertices P \ O =
          (interiorVertices P1 \ O1) ∪ (interiorVertices P2 \ O2) := by
        have hU := Finset.ext_iff.mp (interiorVertices_takeUntil_union_dropUntil hP hwInt hwSupp)
        have hD := Finset.disjoint_left.mp (disjoint_interiorVertices_takeUntil_dropUntil hP hwSupp)
        have ha1 : ∀ z ∈ O1, z ∈ interiorVertices P1 :=
          fun _ h ↦ oddPosVertices_subset_interiorVertices hP1 (Finset.mem_inter.mp h).2
        have ha2 : ∀ z ∈ O2, z ∈ interiorVertices P2 :=
          fun _ h ↦ oddPosVertices_subset_interiorVertices hP2 (Finset.mem_inter.mp h).2
        ext z; have hzU := hU z
        have hzO : z ∈ O ↔ z = w ∨ z ∈ O1 ∨ z ∈ O2 := by
          rw [hO_part, ← hO12_union]; simp only [Finset.mem_insert, Finset.mem_union]
        have hd12 := hD (a := z); have h1 := ha1 z; have h2 := ha2 z
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hzU ⊢; tauto
      have hYI_disj : Disjoint (interiorVertices P1 \ O1) (interiorVertices P2 \ O2) :=
        (disjoint_interiorVertices_takeUntil_dropUntil hP hwSupp).mono
          Finset.sdiff_subset Finset.sdiff_subset
      rw [show gEvenPath T K P O =
          (xVar v * (∏ z ∈ O2, xVar z) * (∏ z ∈ interiorVertices P2 \ O2, yVar z)) *
            gEvenPath T K P1 O1 +
          (xVar u * (∏ z ∈ O1, xVar z) * (∏ z ∈ interiorVertices P1 \ O1, yVar z)) *
            gEvenPath T K P2 O2 by
        rw [gEvenPath_def, gEvenPath_def, gEvenPath_def, hI_part, Finset.prod_union hYI_disj,
          hO_part, Finset.prod_insert (Finset.notMem_erase w O),
          ← show O1 ∪ O2 = O.erase w from hO12_union, Finset.prod_union hO12_disj]; ring]
      exact add_mem
        (Ideal.mul_mem_left _ _ (ih O1.card (hlt Finset.inter_subset_left) T K P1 O1 rfl hP1 hev1
          (isOddSubset_iff_subset_oddPosVertices.mpr Finset.inter_subset_right)))
        (Ideal.mul_mem_left _ _ (ih O2.card (hlt Finset.inter_subset_left) T K P2 O2 rfl hP2 hev2
          (isOddSubset_iff_subset_oddPosVertices.mpr Finset.inter_subset_right)))

/-- Every even-length path polynomial `gEvenPath T K P O` with `IsOddSubset P O` belongs to
`lssTwoIdeal T K`. -/
theorem gEvenPath_mem_lssTwoIdeal {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K]
    [DecidableEq V] {u v : V} {P : T.Walk u v} (hP : P.IsPath) (heven : Even P.length)
    {O : Finset V} (hO : IsOddSubset P O) : gEvenPath T K P O ∈ lssTwoIdeal T K :=
  gEvenPath_mem_aux O.card T K P O rfl hP heven hO

/-- Every polynomial in `treeGroebnerSet T K` belongs to `lssTwoIdeal T K`. -/
theorem treeGroebnerSet_subset_lssTwoIdeal {V : Type*} (T : SimpleGraph V) (K : Type*)
    [CommRing K] [LinearOrder V] :
    treeGroebnerSet T K ⊆ (lssTwoIdeal T K : Set (MvPolynomial (V ⊕ V) K)) := by
  rintro f hf; rw [mem_treeGroebnerSet_iff] at hf
  rcases hf with ⟨u, v, P, hP, _, ⟨hodd, rfl⟩ | ⟨heven, O, hO, rfl⟩⟩
  · exact SetLike.mem_coe.mpr (gOddPath_mem_lssTwoIdeal T K hP hodd)
  · exact SetLike.mem_coe.mpr (gEvenPath_mem_lssTwoIdeal T K hP heven hO)

/-- `treeGroebnerSet T K` generates `lssTwoIdeal T K`. -/
theorem ideal_span_treeGroebnerSet_eq_lssTwoIdeal {V : Type*} (T : SimpleGraph V) (K : Type*)
    [CommRing K] [LinearOrder V] :
    Ideal.span (treeGroebnerSet T K) = lssTwoIdeal T K := by
  refine le_antisymm (Ideal.span_le.mpr (treeGroebnerSet_subset_lssTwoIdeal T K)) ?_
  rw [lssTwoIdeal_def, Ideal.span_le]; rintro f ⟨u, v, huv, rfl⟩
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact Ideal.subset_span (lssTwoGen_mem_treeGroebnerSet K huv hlt)
  · exact absurd heq (T.ne_of_adj huv)
  · rw [lssTwoGen_comm]; exact Ideal.subset_span (lssTwoGen_mem_treeGroebnerSet K huv.symm hgt)

/-- `ascendingTreeGroebnerSet T K` belongs to `lssTwoIdeal T K`. -/
theorem ascendingTreeGroebnerSet_subset_lssTwoIdeal {V : Type*} (T : SimpleGraph V) (K : Type*)
    [CommRing K] [LinearOrder V] :
    ascendingTreeGroebnerSet T K ⊆ (lssTwoIdeal T K : Set (MvPolynomial (V ⊕ V) K)) :=
  (ascendingTreeGroebnerSet_subset_treeGroebnerSet T K).trans
    (treeGroebnerSet_subset_lssTwoIdeal T K)

/-- `ascendingTreeGroebnerSet T K` generates `lssTwoIdeal T K`. -/
theorem ideal_span_ascendingTreeGroebnerSet_eq_lssTwoIdeal {V : Type*} (T : SimpleGraph V)
    (K : Type*) [CommRing K] [LinearOrder V] :
    Ideal.span (ascendingTreeGroebnerSet T K) = lssTwoIdeal T K := by
  refine le_antisymm (Ideal.span_le.mpr (ascendingTreeGroebnerSet_subset_lssTwoIdeal T K)) ?_
  rw [lssTwoIdeal_def, Ideal.span_le]; rintro f ⟨u, v, huv, rfl⟩
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact Ideal.subset_span (lssTwoGen_mem_ascendingTreeGroebnerSet K huv hlt)
  · exact absurd heq (T.ne_of_adj huv)
  · rw [lssTwoGen_comm]
    exact Ideal.subset_span (lssTwoGen_mem_ascendingTreeGroebnerSet K huv.symm hgt)

end IdealMembership

end Papers.arxiv_2305_18587
