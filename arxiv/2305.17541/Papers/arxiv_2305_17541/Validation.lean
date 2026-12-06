module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17541.CompressedWalks
public import Papers.arxiv_2305_17541.TrivialBounds

/-!
# NP Certificate Validation Polynomials and Certificate Size Bounds

This module formalizes the validation polynomial theorems and polynomial-time NP certificate
size bounds from Section 7 (Validation) of Todd Bichoupan, *"Minimal Posets with Prescribed
Maximal Chain Cardinalities"* (`arXiv:2305.17541v1`):

- **Walk-to-maximal-chain bijection** (`compressedWalkEquivMaximalChain`): weight-preserving
  bijection between minimal-to-maximal walks in `compressedStepDigraph M` of weight `l` and
  maximal chains of `P` of cardinality `l + 1`.
- **Entrywise and summed validation polynomial theorems**:
  `validationPolyZero_apply_coeff_eq_card`, `validationPoly_apply_coeff_eq_card_of_pos`,
  `sum_minimalElements_maximalElements_compressedPolyAdjMatrix_pow_coeff`,
  `sum_minimalElements_maximalElements_validationPolyZero_coeff`,
  `sum_minimalElements_maximalElements_validationPoly_coeff_of_pos`,
  `sum_minimalElements_maximalElements_validationPoly_coeff_of_one_notMem`, and degree bounds
  `validationPolyZero_coeff_eq_zero_of_sup_le`, `validationPolyZero_natDegree_lt_sup`.
- **Polynomial-in-`multisetBitSize S` certificate bounds**
  (`compressedValidationCertificate_bounds`): bounds on vertex count, maximum matrix power, arc
  weights and bit-lengths, polynomial degrees, and entrywise coefficients.

All theorems in this module hold under standard Lean axioms. See
`Papers/arxiv_2305_17541/ValidationErrata.lean` for Section 7 erratum witnesses.

## Main declarations

- `Papers.arxiv_2305_17541.instFintypeWalkWeight`,
  `Papers.arxiv_2305_17541.compressedWalkEquivMaximalChain`
- `Papers.arxiv_2305_17541.sum_Iic_compressedPolyAdjMatrix_pow_apply_coeff_eq_card`,
  `Papers.arxiv_2305_17541.sum_minimalElements_maximalElements_compressedPolyAdjMatrix_pow_coeff`
- `Papers.arxiv_2305_17541.validationPolyZero_apply_coeff_eq_card`,
  `Papers.arxiv_2305_17541.sum_minimalElements_maximalElements_validationPolyZero_coeff`,
  `Papers.arxiv_2305_17541.validationPolyZero_coeff_eq_zero_of_sup_le`,
  `Papers.arxiv_2305_17541.validationPolyZero_natDegree_lt_sup`
- `Papers.arxiv_2305_17541.validationPoly_apply_coeff_eq_card_of_pos`,
  `Papers.arxiv_2305_17541.sum_minimalElements_maximalElements_validationPoly_coeff_of_pos`,
  `Papers.arxiv_2305_17541.sum_minimalElements_maximalElements_validationPoly_coeff_of_one_notMem`
- `Papers.arxiv_2305_17541.compressedValidationCertificate_bounds`,
  `Papers.arxiv_2305_17541.compressedPolyAdjMatrix_pow_apply_eval_one_le`,
  `Papers.arxiv_2305_17541.compressedPolyAdjMatrix_pow_apply_support_card_le`,
  `Papers.arxiv_2305_17541.compressedPolyAdjMatrix_pow_apply_coeff_le`,
  `Papers.arxiv_2305_17541.validationPolyZero_apply_eval_one_le`,
  `Papers.arxiv_2305_17541.validationPolyZero_apply_support_card_le`,
  `Papers.arxiv_2305_17541.compressedValidationCertificate_sparse_bounds`

## Source correspondence

- `arXiv:2305.17541v1`, Section 7 (Validation), paragraphs 1–5.
-/

public section

open Finset Function Relation
open scoped Matrix Polynomial

namespace Papers.arxiv_2305_17541

section ValidationPolynomial

/-- Fintype instance on fixed-weight directed walks in `compressedStepDigraph M`, obtained via
the walk-length bound `p.length ≤ walkWeight M p`. -/
@[nolint defsWithUnderscore]
noncomputable instance instFintypeWalkWeight {P : Type*} [PartialOrder P] [Fintype P]
    (M : Finset P) (u v : CompressedVertex M) (l : ℕ) :
    Fintype
      {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // walkWeight M p = l} := by
  classical
  exact Fintype.ofEquiv
    (Σ k : Finset.Iic l,
      {p : {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // p.length = k.1} //
        walkWeight M p.1 = l})
    { toFun := fun ⟨_, p, hp⟩ ↦ ⟨p.1, hp⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨⟨p.length, Finset.mem_Iic.mpr (hp ▸ walk_length_le_walkWeight M p)⟩, ⟨p, rfl⟩, hp⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma arrowWalk_eq_nil_of_vertices_length_one {V : Type*} {D : Digraph V} {u : V}
    (q : TauCeti.ArrowWalk D.AdjHom u u) (h : q.vertices.length = 1) :
    q = TauCeti.ArrowWalk.nil u := by
  have hverts : ∀ {v : V} (q : TauCeti.ArrowWalk D.AdjHom u v),
      q.vertices.length = 1 → q.vertices = [u] := by
    intro v q hq
    induction q with
    | nil => exact TauCeti.ArrowWalk.vertices_nil u
    | @cons w _ q' e _ =>
      have hvlen : (@Quiver.Path.vertices _ ⟨D.AdjHom⟩ _ _ q').length =
          (@Quiver.Path.length _ ⟨D.AdjHom⟩ _ _ q') + 1 :=
        @Quiver.Path.vertices_length _ ⟨D.AdjHom⟩ _ _ q'
      have hlen_pos : 1 ≤ (TauCeti.ArrowWalk.vertices q').length := by
        change 1 ≤ (@Quiver.Path.vertices _ ⟨D.AdjHom⟩ _ _ q').length
        omega
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.length_append,
        List.length_singleton] at hq
      omega
  exact TauCeti.ArrowWalk.vertices_injective
    ((hverts q h).trans (TauCeti.ArrowWalk.vertices_nil u).symm)

private lemma arrowWalk_exists_cons_of_vertices_length_ge_two {V : Type*} {D : Digraph V}
    {u v : V} (q : TauCeti.ArrowWalk D.AdjHom u v) (h : 2 ≤ q.vertices.length) :
    ∃ (w : V) (q' : TauCeti.ArrowWalk D.AdjHom u w) (e : D.AdjHom w v),
      q = TauCeti.ArrowWalk.cons q' e := by
  induction q with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.length_singleton] at h
    omega
  | @cons w _ q' e _ => exact ⟨w, q', e, rfl⟩

/-- **Weight-preserving walk-to-maximal-chain equivalence**: for any finite partial order `P`,
any `M ∈ maximalChains P`, and any `l : ℕ`, sending a minimal-to-maximal walk `p` in
`compressedStepDigraph M` of weight `l` to `walkToChain M p` defines a bijection onto the
maximal chains of `P` having cardinality `l + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def compressedWalkEquivMaximalChain {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P) (l : ℕ) :
    (Σ (u : minimalElements (CompressedVertex M)) (v : maximalElements (CompressedVertex M)),
      {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u.1 v.1 // walkWeight M p = l}) ≃
      {C : Finset P // C ∈ maximalChains P ∧ C.card = l + 1} := by
  classical
  let P' := (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M))
  let f :
      (Σ (u : minimalElements (CompressedVertex M)) (v : maximalElements (CompressedVertex M)),
        {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u.1 v.1 // walkWeight M p = l}) →
      {C : Finset P // C ∈ maximalChains P ∧ C.card = l + 1} := fun ⟨u, v, p⟩ ↦
    ⟨walkToChain M p.1, by
      obtain ⟨hcov, hleast, hgreat, hcard, _⟩ := walkToChain_spec hM p.1
      have hne : (walkToChain M p.1).Nonempty := ⟨u.1.1, hleast.1⟩
      obtain ⟨n, a, hrange, ha⟩ := (isCoveringChainSet_iff_exists_covBy_seq hne).mp hcov
      have ha0 : a 0 = u.1.1 := IsLeast.unique (hrange ▸ isLeast_range_of_covBy_seq ha) hleast
      have halast : a (Fin.last n) = v.1.1 :=
        IsGreatest.unique (hrange ▸ isGreatest_range_of_covBy_seq ha) hgreat
      have humin : Minimal ⊤ u.1.1 :=
        (minimal_compressedVertex_iff hM u.1).mp (mem_minimalElements_iff.mp u.2)
      have hvmax : Maximal ⊤ v.1.1 :=
        (maximal_compressedVertex_iff hM v.1).mp (mem_maximalElements_iff.mp v.2)
      refine ⟨(mem_maximalChains_iff_exists_covBy_seq hne).mpr
          ⟨n, a, hrange, ha, ha0 ▸ humin, halast ▸ hvmax⟩,
        hcard.trans (congrArg (· + 1) p.2)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ hfeq
    have hCeq : walkToChain M p₁.1 = walkToChain M p₂.1 := congrArg Subtype.val hfeq
    obtain ⟨-, hleast₁, hgreat₁, -, hinter₁⟩ := walkToChain_spec hM p₁.1
    obtain ⟨-, hleast₂, hgreat₂, -, hinter₂⟩ := walkToChain_spec hM p₂.1
    have hu_eq : u₁ = u₂ :=
      Subtype.ext (Subtype.ext (IsLeast.unique (hCeq ▸ hleast₁) hleast₂))
    have hv_eq : v₁ = v₂ :=
      Subtype.ext (Subtype.ext (IsGreatest.unique (hCeq ▸ hgreat₁) hgreat₂))
    subst hu_eq hv_eq
    refine congrArg (Sigma.mk u₁) (congrArg (Sigma.mk v₁) (Subtype.ext ?_))
    apply TauCeti.ArrowWalk.vertices_injective
    have hvset :
        {x : P | ∃ w ∈ p₁.1.vertices, w.1 = x} = {x : P | ∃ w ∈ p₂.1.vertices, w.1 = x} := by
      rw [← hinter₁, ← hinter₂, hCeq]
    have hpairwise : ∀ {a b : CompressedVertex M}
        (q : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom a b),
        q.vertices.Pairwise (· < ·) := fun q ↦
      (((compressedStepDigraph M).isChain_vertices q).imp
        fun _ _ h ↦ lt_of_compressedStepDigraph_adj h).pairwise
    have hp₁_sort := hpairwise p₁.1
    have hp₂_sort := hpairwise p₂.1
    have hperm : p₁.1.vertices.Perm p₂.1.vertices := by
      refine (List.perm_ext_iff_of_nodup hp₁_sort.nodup hp₂_sort.nodup).mpr fun w ↦ ?_
      constructor
      · intro hw
        obtain ⟨y, hy, hyw⟩ :=
          (hvset ▸ ⟨w, hw, rfl⟩ : w.1 ∈ {x : P | ∃ y ∈ p₂.1.vertices, y.1 = x})
        exact (Subtype.ext hyw : y = w) ▸ hy
      · intro hw
        obtain ⟨y, hy, hyw⟩ :=
          (hvset.symm ▸ ⟨w, hw, rfl⟩ : w.1 ∈ {x : P | ∃ y ∈ p₁.1.vertices, y.1 = x})
        exact (Subtype.ext hyw : y = w) ▸ hy
    exact hperm.eq_of_pairwise' (hp₁_sort.imp le_of_lt) (hp₂_sort.imp le_of_lt)
  · rintro ⟨C, hCmax, hCcard⟩
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨n, a, hrange, ha, hamin, hamax⟩ :=
      (mem_maximalChains_iff_exists_covBy_seq hCne).mp hCmax
    have hn_eq : n = l := by
      have hc := card_eq_of_range_covBy_seq hrange ha
      omega
    subst hn_eq
    have hmono := strictMono_of_covBy_seq ha
    have haP'_zero : a 0 ∈ P' := by
      by_cases ha0M : a 0 ∈ M
      · refine Finset.mem_union_left _
          (mem_compressedSpine_iff.mpr ⟨ha0M, .inl ⟨ha0M, fun z hzM ↦ ?_⟩⟩)
        rcases (isChain_of_mem_maximalChains hM).total hzM ha0M with h | h
        · exact hamin.le_of_le trivial h
        · exact h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha0M⟩)
    have haP'_last : a (Fin.last n) ∈ P' := by
      by_cases halM : a (Fin.last n) ∈ M
      · refine Finset.mem_union_left _
          (mem_compressedSpine_iff.mpr ⟨halM, .inr (.inl ⟨halM, fun z hzM ↦ ?_⟩)⟩)
        rcases (isChain_of_mem_maximalChains hM).total hzM halM with h | h
        · exact h
        · exact hamax.le_of_ge trivial h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, halM⟩)
    let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ a i ∈ P'
    have hI0 : (0 : Fin (n + 1)) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haP'_zero⟩
    have hIlast : Fin.last n ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haP'_last⟩
    let k := I.card - 1
    have hk_card : I.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, hI0⟩)).symm
    let idx : Fin (k + 1) ≃o I := I.orderIsoOfFin hk_card
    have hidx_zero : (idx 0 : Fin (n + 1)) = 0 := by
      refine le_antisymm ?_ (Fin.zero_le _)
      obtain ⟨j, hj⟩ := idx.surjective ⟨0, hI0⟩
      have hle : (idx 0 : Fin (n + 1)) ≤ (idx j : Fin (n + 1)) := idx.monotone (Fin.zero_le j)
      simpa [congrArg Subtype.val hj] using hle
    have hidx_last : (idx (Fin.last k) : Fin (n + 1)) = Fin.last n := by
      refine le_antisymm (Fin.le_last _) ?_
      obtain ⟨j, hj⟩ := idx.surjective ⟨Fin.last n, hIlast⟩
      have hle : (idx j : Fin (n + 1)) ≤ (idx (Fin.last k) : Fin (n + 1)) :=
        idx.monotone (Fin.le_last j)
      simpa [congrArg Subtype.val hj] using hle
    let vseq : Fin (k + 1) → CompressedVertex M := fun r ↦
      ⟨a (idx r).1, (Finset.mem_filter.mp (idx r).2).2⟩
    have hvseq_step : ∀ r : Fin k,
        (compressedStepDigraph M).Adj (vseq r.castSucc) (vseq r.succ) ∧
          compressedEdgeChain M (vseq r.castSucc).1 (vseq r.succ).1 =
            Finset.image a (Finset.Icc (idx r.castSucc).1 (idx r.succ).1) := by
      intro r
      have hlt_idx : (idx r.castSucc).1 < (idx r.succ).1 :=
        idx.lt_iff_lt.mpr Fin.castSucc_lt_succ
      have hlt_val : (vseq r.castSucc).1 < (vseq r.succ).1 := hmono hlt_idx
      have hno_between : ∀ j : Fin (n + 1),
          (idx r.castSucc).1 < j → j < (idx r.succ).1 → a j ∉ P' := by
        intro j hj1 hj2 hjP'
        obtain ⟨m, hm⟩ := idx.surjective ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP'⟩⟩
        have hm1 : r.castSucc < m :=
          idx.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by simpa [congrArg Subtype.val hm] using hj1))
        have hm2 : m < r.succ :=
          idx.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by simpa [congrArg Subtype.val hm] using hj2))
        have : r.1 < m.1 := hm1
        have : m.1 < r.1 + 1 := hm2
        omega
      rcases eq_or_lt_of_le (show (idx r.castSucc).1.1 + 1 ≤ (idx r.succ).1.1 from hlt_idx) with
        hstep1 | hstep2
      · let i₀ : Fin n := ⟨(idx r.castSucc).1.1, by omega⟩
        have hi₀_cast : i₀.castSucc = (idx r.castSucc).1 := Fin.ext rfl
        have hi₀_succ : i₀.succ = (idx r.succ).1 := Fin.ext (by simp [i₀, hstep1])
        have hcov : (vseq r.castSucc).1 ⋖ (vseq r.succ).1 := by
          dsimp only [vseq]; rw [← hi₀_cast, ← hi₀_succ]; exact ha i₀
        refine ⟨(compressedStepDigraph_adj M _ _).mpr (.inl hcov), ?_⟩
        rw [compressedEdgeChain_of_covBy M hcov]
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · rintro (rfl | rfl)
          · exact ⟨(idx r.castSucc).1, ⟨le_rfl, hlt_idx.le⟩, rfl⟩
          · exact ⟨(idx r.succ).1, ⟨hlt_idx.le, le_rfl⟩, rfl⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          have hj1' : (idx r.castSucc).1.1 ≤ j.1 := hj1
          have hj2' : j.1 ≤ (idx r.succ).1.1 := hj2
          rcases eq_or_lt_of_le hj1' with h1 | h1
          · exact .inl (congrArg a (Fin.ext h1.symm))
          · exact .inr (congrArg a (Fin.ext (by omega)))
      · have hmid_mem : ∀ j : Fin (n + 1),
            (idx r.castSucc).1 < j → j < (idx r.succ).1 →
              a j ∈ M ∧ a j ∉ compressedSpine M := by
          intro j hj1 hj2
          have hnotP' := hno_between j hj1 hj2
          simp only [P', Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
            not_or, Classical.not_not] at hnotP'
          exact ⟨hnotP'.2, hnotP'.1⟩
        let j₁ : Fin (n + 1) := ⟨(idx r.castSucc).1.1 + 1, by omega⟩
        let j₂ : Fin (n + 1) := ⟨(idx r.succ).1.1 - 1, by omega⟩
        have hj₁_bounds : (idx r.castSucc).1 < j₁ ∧ j₁ < (idx r.succ).1 :=
          ⟨Nat.lt_succ_self _, hstep2⟩
        have hj₂_bounds : (idx r.castSucc).1 < j₂ ∧ j₂ < (idx r.succ).1 :=
          ⟨Fin.lt_def.mpr (by dsimp [j₂]; omega), Fin.lt_def.mpr (by dsimp [j₂]; omega)⟩
        have hncov : ¬ (vseq r.castSucc).1 ⋖ (vseq r.succ).1 := fun hcov ↦
          hcov.2 (hmono hj₁_bounds.1) (hmono hj₁_bounds.2)
        have hu_sp : (vseq r.castSucc).1 ∈ compressedSpine M := by
          rcases Finset.mem_union.mp (vseq r.castSucc).2 with h1 | h2
          · exact h1
          · exfalso
            let i₀ : Fin n := ⟨(idx r.castSucc).1.1, by omega⟩
            have hcov₁ : (vseq r.castSucc).1 ⋖ a j₁ := by
              have h1 : i₀.castSucc = (idx r.castSucc).1 := Fin.ext rfl
              have h2' : i₀.succ = j₁ := Fin.ext rfl
              dsimp only [vseq]; rw [← h1, ← h2']; exact ha i₀
            exact (hmid_mem j₁ hj₁_bounds.1 hj₁_bounds.2).2
              (mem_compressedSpine_iff.mpr ⟨(hmid_mem j₁ hj₁_bounds.1 hj₁_bounds.2).1,
                .inr (.inr ⟨(vseq r.castSucc).1, h2, .inl hcov₁⟩)⟩)
        have hv_sp : (vseq r.succ).1 ∈ compressedSpine M := by
          rcases Finset.mem_union.mp (vseq r.succ).2 with h1 | h2
          · exact h1
          · exfalso
            let i₀ : Fin n := ⟨(idx r.succ).1.1 - 1, by omega⟩
            have hcov₂ : a j₂ ⋖ (vseq r.succ).1 := by
              have h1 : i₀.castSucc = j₂ := Fin.ext rfl
              have h2' : i₀.succ = (idx r.succ).1 := Fin.ext (by simp [i₀]; omega)
              dsimp only [vseq]; rw [← h1, ← h2']; exact ha i₀
            exact (hmid_mem j₂ hj₂_bounds.1 hj₂_bounds.2).2
              (mem_compressedSpine_iff.mpr ⟨(hmid_mem j₂ hj₂_bounds.1 hj₂_bounds.2).1,
                .inr (.inr ⟨(vseq r.succ).1, h2, .inr hcov₂⟩)⟩)
        have hM_inter :
            M.filter (fun z ↦ (vseq r.castSucc).1 < z ∧ z < (vseq r.succ).1) =
              Finset.image a (Finset.Ioo (idx r.castSucc).1 (idx r.succ).1) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ioo]
          refine ⟨fun ⟨hzM, h1, h2⟩ ↦ ?_, fun ⟨j, ⟨hj1, hj2⟩, hjeq⟩ ↦
            hjeq ▸ ⟨(hmid_mem j hj1 hj2).1, hmono hj1, hmono hj2⟩⟩
          suffices ∀ d (hd : (idx r.castSucc).1.1 + d ≤ (idx r.succ).1.1),
              z < a ⟨(idx r.castSucc).1.1 + d, by omega⟩ →
              ∃ j : Fin (n + 1),
                (idx r.castSucc).1 < j ∧ j < ⟨(idx r.castSucc).1.1 + d, by omega⟩ ∧ a j = z by
            obtain ⟨j, hj1, hj2, rfl⟩ :=
              this ((idx r.succ).1.1 - (idx r.castSucc).1.1) (by omega)
                (by convert h2 using 2; exact Fin.ext (by simp; omega))
            exact ⟨j, ⟨hj1, lt_of_lt_of_eq hj2 (Fin.ext (by simp; omega))⟩, rfl⟩
          intro d
          induction d with
          | zero =>
            intro _ hzlt
            have heq0 : (⟨(idx r.castSucc).1.1 + 0, by omega⟩ : Fin (n + 1)) = (idx r.castSucc).1 :=
              Fin.ext (Nat.add_zero _)
            exact (lt_irrefl (vseq r.castSucc).1
              (h1.trans (show z < a (idx r.castSucc).1 from heq0 ▸ hzlt))).elim
          | succ d ih =>
            intro hd hzlt
            let i₀ : Fin n := ⟨(idx r.castSucc).1.1 + d, by omega⟩
            have hi₀_succ : i₀.succ = ⟨(idx r.castSucc).1.1 + (d + 1), by omega⟩ :=
              Fin.ext (by dsimp [i₀]; omega)
            rcases eq_or_ne d 0 with rfl | hd0
            · exact ((ha i₀).2 h1 (hi₀_succ ▸ hzlt)).elim
            · have hi₀_gt : (idx r.castSucc).1 < i₀.castSucc :=
                Fin.lt_def.mpr (by dsimp [i₀]; omega)
              have hi₀_lt : i₀.castSucc < (idx r.succ).1 :=
                Fin.lt_def.mpr (by dsimp [i₀]; omega)
              have ha_mem : a i₀.castSucc ∈ M := (hmid_mem i₀.castSucc hi₀_gt hi₀_lt).1
              rcases (isChain_of_mem_maximalChains hM).total hzM ha_mem with hle | hge
              · rcases eq_or_lt_of_le hle with rfl | hlt_i₀
                · exact ⟨i₀.castSucc, hi₀_gt, Fin.lt_def.mpr (by dsimp [i₀]; omega), rfl⟩
                · obtain ⟨j, hj1, hj2, rfl⟩ := ih (by omega) hlt_i₀
                  exact ⟨j, hj1, lt_trans hj2 (Fin.lt_def.mpr (by dsimp [i₀]; omega)), rfl⟩
              · rcases eq_or_lt_of_le hge with rfl | hgt_i₀
                · exact ⟨i₀.castSucc, hi₀_gt, Fin.lt_def.mpr (by dsimp [i₀]; omega), rfl⟩
                · exact ((ha i₀).2 hgt_i₀ (hi₀_succ ▸ hzlt)).elim
        have hconsec : ∀ z ∈ compressedSpine M,
            ¬ ((vseq r.castSucc).1 < z ∧ z < (vseq r.succ).1) := by
          intro z hz_sp ⟨h1, h2⟩
          have hz_im : z ∈ Finset.image a (Finset.Ioo (idx r.castSucc).1 (idx r.succ).1) :=
            hM_inter ▸ Finset.mem_filter.mpr ⟨compressedSpine_subset M hz_sp, h1, h2⟩
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz_im
          exact hno_between j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2
            (Finset.mem_union_left _ hz_sp)
        refine ⟨(compressedStepDigraph_adj M _ _).mpr (.inr ⟨hu_sp, hv_sp, hlt_val, hconsec⟩), ?_⟩
        rw [compressedEdgeChain_of_not_covBy M hncov]
        ext z
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
        refine ⟨fun ⟨hzM, h1, h2⟩ ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le h1 with rfl | h1'
          · exact ⟨(idx r.castSucc).1, ⟨le_rfl, hlt_idx.le⟩, rfl⟩
          rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact ⟨(idx r.succ).1, ⟨hlt_idx.le, le_rfl⟩, rfl⟩
          have hz_im : z ∈ Finset.image a (Finset.Ioo (idx r.castSucc).1 (idx r.succ).1) :=
            hM_inter ▸ Finset.mem_filter.mpr ⟨hzM, h1', h2'⟩
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz_im
          exact ⟨j, Finset.mem_Icc.mp (Finset.Ioo_subset_Icc_self hj), rfl⟩
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          rcases eq_or_lt_of_le hj1 with h1 | h1
          · rw [← h1]; exact ⟨compressedSpine_subset M hu_sp, le_rfl, hlt_val.le⟩
          rcases eq_or_lt_of_le hj2 with h2 | h2
          · rw [h2]; exact ⟨compressedSpine_subset M hv_sp, hlt_val.le, le_rfl⟩
          exact ⟨(hmid_mem j h1 h2).1, (hmono h1).le, (hmono h2).le⟩
    let listV : List (CompressedVertex M) := List.ofFn vseq
    have hlist_len : listV.length = k + 1 := List.length_ofFn
    have hlist_ne : listV ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlist_chain : listV.IsChain (compressedStepDigraph M).Adj := by
      refine List.isChain_iff_getElem.mpr fun r hr ↦ ?_
      simp only [listV, List.getElem_ofFn]
      exact (hvseq_step ⟨r, by omega⟩).1
    have hv0 : vseq 0 = ⟨a 0, haP'_zero⟩ := Subtype.ext (congrArg a hidx_zero)
    have hvlast : vseq (Fin.last k) = ⟨a (Fin.last n), haP'_last⟩ :=
      Subtype.ext (congrArg a hidx_last)
    have hlist_head : listV.head? = some ⟨a 0, haP'_zero⟩ := by
      rw [List.head?_eq_some_head hlist_ne, Option.some.injEq, List.head_eq_getElem]
      simp [listV, hv0]
    have hlist_last : listV.getLast? = some ⟨a (Fin.last n), haP'_last⟩ := by
      rw [List.getLast?_eq_some_getLast hlist_ne, Option.some.injEq,
        List.getLast_eq_getElem hlist_ne]
      have hget : listV[listV.length - 1] = vseq (Fin.last k) := by
        simp only [listV, List.getElem_ofFn, List.length_ofFn]
        exact congrArg vseq (Fin.ext (by simp))
      exact hget.trans hvlast
    let p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom
        ⟨a 0, haP'_zero⟩ ⟨a (Fin.last n), haP'_last⟩ :=
      ((compressedStepDigraph M).arrowWalkEquiv _ _).symm
        ⟨listV, hlist_chain, hlist_head, hlist_last⟩
    have hp_verts : p.vertices = listV :=
      (compressedStepDigraph M).vertices_arrowWalkEquiv_symm_apply
        ⟨listV, hlist_chain, hlist_head, hlist_last⟩
    have hC_eq : walkToChain M p = C := by
      have cast_walk_verts : ∀ {v₁ v₂ : CompressedVertex M} (h : v₁ = v₂)
          (q : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom ⟨a 0, haP'_zero⟩ v₂),
          (h.symm ▸ q).vertices = q.vertices := by rintro v₁ _ rfl q; rfl
      have cast_walk_chain : ∀ {v₁ v₂ : CompressedVertex M} (h : v₁ = v₂)
          (q : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom ⟨a 0, haP'_zero⟩ v₂),
          walkToChain M (h.symm ▸ q) = walkToChain M q := by rintro v₁ _ rfl q; rfl
      suffices ∀ (m : ℕ) (hm : m ≤ k)
          (q : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom
            ⟨a 0, haP'_zero⟩ (vseq ⟨m, Nat.lt_succ_of_le hm⟩)),
          q.vertices = (List.ofFn vseq).take (m + 1) →
          walkToChain M q = Finset.image a (Finset.Iic (idx ⟨m, Nat.lt_succ_of_le hm⟩).1) by
        have hfull := this k le_rfl (hvlast.symm ▸ p) (by
          rw [cast_walk_verts hvlast p, hp_verts, List.take_of_length_le (by simp)])
        rw [← cast_walk_chain hvlast p, hfull,
          show idx ⟨k, Nat.lt_succ_of_le le_rfl⟩ = idx (Fin.last k) from
            congrArg idx (Fin.ext rfl), hidx_last]
        apply Finset.coe_injective; rw [← hrange]; ext z; simp [Fin.le_last]
      intro m
      induction m with
      | zero =>
        intro hm q hqverts
        have hv0' : vseq ⟨0, Nat.lt_succ_of_le hm⟩ = ⟨a 0, haP'_zero⟩ := hv0
        have hlen1 : q.vertices.length = 1 := by
          rw [hqverts, List.length_take, List.length_ofFn]; omega
        have hq_cast := arrowWalk_eq_nil_of_vertices_length_one (hv0' ▸ q)
          ((congrArg List.length (cast_walk_verts hv0'.symm q)).trans hlen1)
        rw [← cast_walk_chain hv0'.symm q, hq_cast, walkToChain_nil,
          show idx ⟨0, Nat.lt_succ_of_le hm⟩ = idx 0 from congrArg idx (Fin.ext rfl), hidx_zero]
        ext z; simp
      | succ m ihm =>
        intro hm q hqverts
        have hlen2 : 2 ≤ q.vertices.length := by
          rw [hqverts, List.length_take, List.length_ofFn]; omega
        obtain ⟨w, q', e, rfl⟩ := arrowWalk_exists_cons_of_vertices_length_ge_two q hlen2
        have hq'verts : q'.vertices = (List.ofFn vseq).take (m + 1) := by
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at hqverts
          have htake : (List.ofFn vseq).take (m + 2) =
              (List.ofFn vseq).take (m + 1) ++ [vseq ⟨m + 1, Nat.lt_succ_of_le hm⟩] := by
            rw [List.take_add_one, List.getElem?_ofFn]; simp [Nat.lt_succ_of_le hm]
          rw [htake] at hqverts
          exact List.append_cancel_right hqverts
        have hm_lt : m < k + 1 := Nat.lt_succ_of_le (Nat.le_of_succ_le hm)
        have hw_eq : w = vseq ⟨m, hm_lt⟩ := by
          have hlast :=
            @TauCeti.ArrowWalk.vertices_getLast? _ (compressedStepDigraph M).AdjHom _ _ q'
          have hlen_q' : q'.vertices.length = m + 1 := by
            rw [hq'verts, List.length_take, List.length_ofFn]; omega
          rw [List.getLast?_eq_getElem?, hlen_q', Nat.add_sub_cancel, hq'verts,
            List.getElem?_take, List.getElem?_ofFn] at hlast
          simp only [Nat.lt_succ_self, ↓reduceIte, hm_lt, ↓reduceDIte, Option.some.injEq] at hlast
          exact hlast.symm
        rcases hw_eq with rfl
        have ih_res := ihm (by omega) q' hq'verts
        let r : Fin k := ⟨m, by omega⟩
        have hr_cast : r.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
        have hr_succ : r.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
        have he_chain := (hvseq_step r).2
        rw [hr_cast, hr_succ] at he_chain
        rw [walkToChain_cons, ih_res, he_chain]
        ext z
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Iic, Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · rintro (⟨j, hj, rfl⟩ | ⟨j, ⟨_, hj2⟩, rfl⟩)
          · exact ⟨j, hj.trans (idx.monotone (Fin.le_def.mpr (Nat.le_succ m))), rfl⟩
          · exact ⟨j, hj2, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          rcases le_total j (idx ⟨m, by omega⟩).1 with hj1 | hj2
          · exact .inl ⟨j, hj1, rfl⟩
          · exact .inr ⟨j, ⟨hj2, hj⟩, rfl⟩
    have hw_eq_l : walkWeight M p = n := by
      obtain ⟨-, -, -, hcard_w, -⟩ := walkToChain_spec hM p
      rw [hC_eq, hCcard] at hcard_w
      omega
    have humin' : ⟨a 0, haP'_zero⟩ ∈ minimalElements (CompressedVertex M) :=
      mem_minimalElements_iff.mpr ((minimal_compressedVertex_iff hM _).mpr hamin)
    have hvmax' : ⟨a (Fin.last n), haP'_last⟩ ∈ maximalElements (CompressedVertex M) :=
      mem_maximalElements_iff.mpr ((maximal_compressedVertex_iff hM _).mpr hamax)
    exact ⟨⟨⟨⟨a 0, haP'_zero⟩, humin'⟩, ⟨⟨a (Fin.last n), haP'_last⟩, hvmax'⟩, ⟨p, hw_eq_l⟩⟩,
      Subtype.ext hC_eq⟩

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (l : ℕ) :
    (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Summing `(((compressedPolyAdjMatrix M ^ k) u v).coeff l)` over `k ≤ l` counts directed
walks from `u` to `v` in `compressedStepDigraph M` of total weight `l`. -/
theorem sum_Iic_compressedPolyAdjMatrix_pow_apply_coeff_eq_card {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] (M : Finset P)
    (u v : CompressedVertex M) (l : ℕ) :
    (∑ k ∈ Finset.Iic l, (((compressedPolyAdjMatrix M ^ k) u v).coeff l)) =
      Fintype.card
        {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // walkWeight M p = l} := by
  simp_rw [compressedPolyAdjMatrix_pow_apply_coeff_eq_card]
  let e :
      (Σ k : Finset.Iic l,
        {p : {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // p.length = k.1} //
          walkWeight M p.1 = l}) ≃
      {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // walkWeight M p = l} :=
    { toFun := fun ⟨_, p, hp⟩ ↦ ⟨p.1, hp⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨⟨p.length, Finset.mem_Iic.mpr (hp ▸ walk_length_le_walkWeight M p)⟩, ⟨p, rfl⟩, hp⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Finset.sum_coe_sort (Finset.Iic l), ← Fintype.card_sigma]
  exact Fintype.card_congr e

/-- Summing `(((compressedPolyAdjMatrix M) ^ k) u v).coeff l` over `k ≤ l`, minimal `u`, and
maximal `v` of `P'` equals `Multiset.count (l + 1) (maxChainCardMultiset P)`. -/
theorem sum_minimalElements_maximalElements_compressedPolyAdjMatrix_pow_coeff {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] {M : Finset P}
    (hM : M ∈ maximalChains P) (l : ℕ) :
    ∑ u ∈ minimalElements (CompressedVertex M),
      ∑ v ∈ maximalElements (CompressedVertex M),
        ∑ k ∈ Finset.Iic l, (((compressedPolyAdjMatrix M ^ k) u v).coeff l) =
      Multiset.count (l + 1) (maxChainCardMultiset P) := by
  classical
  simp_rw [sum_Iic_compressedPolyAdjMatrix_pow_apply_coeff_eq_card]
  simp_rw [← Finset.sum_coe_sort (maximalElements (CompressedVertex M)), ← Fintype.card_sigma]
  rw [← Finset.sum_coe_sort (minimalElements (CompressedVertex M)), ← Fintype.card_sigma,
    count_maxChainCardMultiset, ← Fintype.card_coe]
  let e_cod :
      {C : Finset P // C ∈ maximalChains P ∧ C.card = l + 1} ≃
      {C ∈ maximalChains P | C.card = l + 1} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  exact Fintype.card_congr ((compressedWalkEquivMaximalChain hM l).trans e_cod)

/-- **Entrywise Validation Polynomial Theorem (including `k = 0`)**: for every `u, v` and `l : ℕ`,
the `X ^ l` coefficient of `(L₀ u v)` counts directed walks from `u` to `v` of weight `l`. -/
theorem validationPolyZero_apply_coeff_eq_card {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] [Nonempty P] {M : Finset P}
    (hM : M ∈ maximalChains P) (hMcard : M.card = (maxChainCardMultiset P).sup)
    (hPcard :
      Fintype.card P ≤ (maxChainCardMultiset P).sup + (maxChainCardMultiset P).card - 1)
    (u v : CompressedVertex M) (l : ℕ) :
    let n := (maxChainCardMultiset P).card
    let L₀ := ∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    (L₀ u v).coeff l =
      Fintype.card
        {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // walkWeight M p = l} := by
  dsimp only
  set S := maxChainCardMultiset P
  set n := S.card
  let f : ℕ → ℕ := fun k ↦ (((compressedPolyAdjMatrix M ^ k) u v).coeff l)
  have hnil : ∀ k, 3 * n - 1 ≤ k → (compressedPolyAdjMatrix M) ^ k = 0 := fun k hk ↦
    compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_card_sub_one_le
      maxChainCardMultiset_ne_zero (fun _ hx ↦ pos_of_mem_maxChainCardMultiset hx) rfl hPcard
      hM hMcard hk
  simp_rw [Matrix.sum_apply, coeff_finset_sum]
  let N := max (3 * n - 1) l
  have h1 : ∑ k ∈ Finset.Iic (3 * n - 1), f k = ∑ k ∈ Finset.Iic N, f k := by
    refine Finset.sum_subset_zero_on_sdiff
      (fun k hk ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans (le_max_left _ _)))
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_sdiff, Finset.mem_Iic, not_le] at hk
    simp [f, hnil k (by omega)]
  have h2 : ∑ k ∈ Finset.Iic l, f k = ∑ k ∈ Finset.Iic N, f k := by
    refine Finset.sum_subset_zero_on_sdiff
      (fun k hk ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans (le_max_right _ _)))
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_sdiff, Finset.mem_Iic, not_le] at hk
    exact compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_lt M hk.2 u v
  change ∑ k ∈ Finset.Iic (3 * n - 1), f k = _
  rw [h1, ← h2]
  exact sum_Iic_compressedPolyAdjMatrix_pow_apply_coeff_eq_card M u v l

/-- **Unconditional Validation Polynomial Theorem (including `k = 0`)**: summing `(L₀ u v).coeff l`
over minimal `u` and maximal `v` of `P'` equals
`Multiset.count (l + 1) (maxChainCardMultiset P)`. -/
theorem sum_minimalElements_maximalElements_validationPolyZero_coeff {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] [Nonempty P] {M : Finset P}
    (hM : M ∈ maximalChains P) (hMcard : M.card = (maxChainCardMultiset P).sup)
    (hPcard :
      Fintype.card P ≤ (maxChainCardMultiset P).sup + (maxChainCardMultiset P).card - 1)
    (l : ℕ) :
    let n := (maxChainCardMultiset P).card
    let L₀ := ∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    ∑ u ∈ minimalElements (CompressedVertex M),
      ∑ v ∈ maximalElements (CompressedVertex M), (L₀ u v).coeff l =
      Multiset.count (l + 1) (maxChainCardMultiset P) := by
  dsimp only
  simp_rw [validationPolyZero_apply_coeff_eq_card hM hMcard hPcard,
    ← sum_Iic_compressedPolyAdjMatrix_pow_apply_coeff_eq_card M]
  exact sum_minimalElements_maximalElements_compressedPolyAdjMatrix_pow_coeff hM l

/-- Every entry `(u, v)` of `L₀` has vanishing `X ^ l` coefficient for
`(maxChainCardMultiset P).sup ≤ l`. -/
theorem validationPolyZero_coeff_eq_zero_of_sup_le {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {M : Finset P} (hM : M ∈ maximalChains P) {l : ℕ}
    (hl : (maxChainCardMultiset P).sup ≤ l) (u v : CompressedVertex M) :
    let n := (maxChainCardMultiset P).card
    let L₀ := ∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    (L₀ u v).coeff l = 0 := by
  dsimp only
  simp_rw [Matrix.sum_apply, coeff_finset_sum]
  exact Finset.sum_eq_zero fun k _ ↦
    compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_sup_le hM k hl u v

/-- Every entry `(u, v)` of `L₀` has degree strictly less than `(maxChainCardMultiset P).sup`. -/
theorem validationPolyZero_natDegree_lt_sup {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [Nonempty P] {M : Finset P} (hM : M ∈ maximalChains P)
    (u v : CompressedVertex M) :
    let n := (maxChainCardMultiset P).card
    let L₀ := ∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    (L₀ u v).natDegree < (maxChainCardMultiset P).sup := by
  dsimp only
  set L₀ :=
    ∑ k ∈ Finset.Iic (3 * (maxChainCardMultiset P).card - 1), (compressedPolyAdjMatrix M) ^ k
  have hm_pos : 0 < (maxChainCardMultiset P).sup :=
    pos_of_mem_maxChainCardMultiset (sup_mem_of_ne_zero maxChainCardMultiset_ne_zero)
  by_cases h0 : (L₀ u v) = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hm_pos
  · by_contra hle
    exact (Polynomial.leadingCoeff_ne_zero.mpr h0)
      (validationPolyZero_coeff_eq_zero_of_sup_le hM (le_of_not_gt hle) u v)

/-- **Entrywise Validation Polynomial Theorem (`1 ≤ l`)**: for every `u, v` and `1 ≤ l`, the `X ^ l`
coefficient of `(L u v)` counts directed walks from `u` to `v` of weight `l`. -/
theorem validationPoly_apply_coeff_eq_card_of_pos {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] [Nonempty P] {M : Finset P}
    (hM : M ∈ maximalChains P) (hMcard : M.card = (maxChainCardMultiset P).sup)
    (hPcard :
      Fintype.card P ≤ (maxChainCardMultiset P).sup + (maxChainCardMultiset P).card - 1)
    (u v : CompressedVertex M) {l : ℕ} (hl : 1 ≤ l) :
    let n := (maxChainCardMultiset P).card
    let L := ∑ k ∈ Finset.Icc 1 (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    (L u v).coeff l =
      Fintype.card
        {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v // walkWeight M p = l} := by
  classical
  dsimp only
  set n := (maxChainCardMultiset P).card
  have hn_pos : 1 ≤ 3 * n - 1 := by
    have := Multiset.card_pos.mpr (maxChainCardMultiset_ne_zero (P := P)); omega
  have hIic : Finset.Iic (3 * n - 1) = insert 0 (Finset.Icc 1 (3 * n - 1)) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 :
      ((1 : Matrix (CompressedVertex M) (CompressedVertex M) (Polynomial ℕ)) u v).coeff l = 0 := by
    by_cases huv : u = v
    · subst huv; rw [Matrix.one_apply_eq, Polynomial.coeff_one]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [Matrix.one_apply_ne huv, Polynomial.coeff_zero]
  rw [← validationPolyZero_apply_coeff_eq_card hM hMcard hPcard u v l, hIic,
    Finset.sum_insert (by simp), Matrix.add_apply, Polynomial.coeff_add, pow_zero, h0, zero_add]

/-- **Main Validation Polynomial Theorem (`1 ≤ l`)**: summing `(L u v).coeff l` over minimal `u`
and maximal `v` of `P'` equals `Multiset.count (l + 1) (maxChainCardMultiset P)`. -/
theorem sum_minimalElements_maximalElements_validationPoly_coeff_of_pos {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] [Nonempty P] {M : Finset P}
    (hM : M ∈ maximalChains P) (hMcard : M.card = (maxChainCardMultiset P).sup)
    (hPcard :
      Fintype.card P ≤ (maxChainCardMultiset P).sup + (maxChainCardMultiset P).card - 1)
    {l : ℕ} (hl : 1 ≤ l) :
    let n := (maxChainCardMultiset P).card
    let L := ∑ k ∈ Finset.Icc 1 (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    ∑ u ∈ minimalElements (CompressedVertex M),
      ∑ v ∈ maximalElements (CompressedVertex M), (L u v).coeff l =
      Multiset.count (l + 1) (maxChainCardMultiset P) := by
  dsimp only
  simp_rw [validationPoly_apply_coeff_eq_card_of_pos hM hMcard hPcard _ _ hl,
    ← validationPolyZero_apply_coeff_eq_card hM hMcard hPcard]
  exact sum_minimalElements_maximalElements_validationPolyZero_coeff hM hMcard hPcard l

/-- **Main Validation Polynomial Theorem (`1 ∉ maxChainCardMultiset P`, all `l : ℕ`)**: summing
`(L u v).coeff l` over minimal `u` and maximal `v` equals
`Multiset.count (l + 1) (maxChainCardMultiset P)`. -/
theorem sum_minimalElements_maximalElements_validationPoly_coeff_of_one_notMem {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] [Nonempty P] {M : Finset P}
    (hM : M ∈ maximalChains P) (hMcard : M.card = (maxChainCardMultiset P).sup)
    (hPcard :
      Fintype.card P ≤ (maxChainCardMultiset P).sup + (maxChainCardMultiset P).card - 1)
    (h1 : 1 ∉ maxChainCardMultiset P) (l : ℕ) :
    let n := (maxChainCardMultiset P).card
    let L := ∑ k ∈ Finset.Icc 1 (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    ∑ u ∈ minimalElements (CompressedVertex M),
      ∑ v ∈ maximalElements (CompressedVertex M),
        (L u v).coeff l =
      Multiset.count (l + 1) (maxChainCardMultiset P) := by
  rcases eq_or_ne l 0 with rfl | hl
  · dsimp only
    rw [zero_add, Multiset.count_eq_zero.mpr h1]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    simp_rw [Matrix.sum_apply, coeff_finset_sum]
    exact Finset.sum_eq_zero fun k hk ↦
      compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_lt M (Finset.mem_Icc.mp hk).1 u v
  · exact sum_minimalElements_maximalElements_validationPoly_coeff_of_pos hM hMcard hPcard
      (Nat.one_le_iff_ne_zero.mpr hl)

/-- **Polynomial-Size NP Certificate Bounds**: packages the polynomial-in-`multisetBitSize S`
bounds on the vertex count of `CompressedVertex M`, the matrix power cutoff `3 * S.card - 1`,
every arc weight `w` and its binary digit length `(Nat.digits 2 w).length`, the degree `< S.sup`
of every entry of `L₀`, and every entrywise coefficient `(L₀ u v).coeff l ≤ multisetBitSize S`. -/
theorem compressedValidationCertificate_bounds {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] {S : Multiset ℕ}
    (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x) (hPS : maxChainCardMultiset P = S)
    (hPcard : Fintype.card P ≤ S.sup + S.card - 1) {M : Finset P}
    (hM : M ∈ maximalChains P) (hMcard : M.card = S.sup) :
    let L₀ := ∑ k ∈ Finset.Iic (3 * S.card - 1), (compressedPolyAdjMatrix M) ^ k
    Fintype.card (CompressedVertex M) ≤ 3 * multisetBitSize S - 1 ∧
      3 * S.card - 1 ≤ 3 * multisetBitSize S - 1 ∧
      (∀ {u v : CompressedVertex M}, (compressedStepDigraph M).Adj u v →
        let w := compressedEdgeWeight M u.1 v.1
        1 ≤ w ∧ w ≤ S.sup ∧ (Nat.digits 2 w).length ≤ multisetBitSize S) ∧
      (∀ u v : CompressedVertex M, (L₀ u v).natDegree < S.sup) ∧
      (∀ u ∈ minimalElements (CompressedVertex M),
        ∀ v ∈ maximalElements (CompressedVertex M),
          ∀ l : ℕ, (L₀ u v).coeff l ≤ multisetBitSize S) := by
  have hn_pos : 1 ≤ S.card := Multiset.card_pos.mpr hS
  have hm_pos : 0 < S.sup := hpos S.sup (sup_mem_of_ne_zero hS)
  have hMne : M.Nonempty := Finset.card_pos.mp (hMcard ▸ hm_pos)
  let _ : Nonempty P := ⟨hMne.choose⟩
  have hbit := (multisetBitSize_bounds hS hpos).1
  refine ⟨?_, by omega, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact card_compressedSpine_union_compl_le_three_mul_bitSize hS hpos hPS hPcard hM hMcard
  · intro u v hadj
    dsimp only
    have hw1 : 1 ≤ compressedEdgeWeight M u.1 v.1 :=
      (compressedEdgeWeight_bounds_of_step_adj hMne hadj).1
    have hw_sup : compressedEdgeWeight M u.1 v.1 ≤ S.sup :=
      compressedEdgeWeight_le_sup_of_step_adj hS hpos hMcard hadj
    have hdig : (Nat.digits 2 (compressedEdgeWeight M u.1 v.1)).length ≤ Nat.log 2 S.sup + 1 :=
      (Nat.digits_length_le_iff one_lt_two _).mpr
        (hw_sup.trans_lt (Nat.lt_pow_succ_log_self one_lt_two S.sup))
    exact ⟨hw1, hw_sup, by omega⟩
  · intro u v
    rw [← hPS] at hMcard hPcard ⊢
    exact validationPolyZero_natDegree_lt_sup hM u v
  · intro u hu v hv l
    let L₀ := ∑ k ∈ Finset.Iic (3 * S.card - 1), (compressedPolyAdjMatrix M) ^ k
    have hle_sum :
        (L₀ u v).coeff l ≤
          ∑ u' ∈ minimalElements (CompressedVertex M),
            ∑ v' ∈ maximalElements (CompressedVertex M), (L₀ u' v').coeff l :=
      (Finset.single_le_sum (f := fun v' ↦ (L₀ u v').coeff l) (fun _ _ ↦ Nat.zero_le _) hv).trans
        (Finset.single_le_sum
          (f := fun u' ↦ ∑ v' ∈ maximalElements (CompressedVertex M), (L₀ u' v').coeff l)
          (fun _ _ ↦ Nat.zero_le _) hu)
    have hsum_eq :
        (∑ u' ∈ minimalElements (CompressedVertex M),
          ∑ v' ∈ maximalElements (CompressedVertex M), (L₀ u' v').coeff l) =
          Multiset.count (l + 1) S := by
      dsimp only [L₀]; rw [← hPS]
      exact sum_minimalElements_maximalElements_validationPolyZero_coeff hM (hPS ▸ hMcard)
        (hPS ▸ hPcard) l
    have hcnt : Multiset.count (l + 1) S ≤ S.card := Multiset.count_le_card (l + 1) S
    dsimp only [L₀] at hle_sum hsum_eq
    omega

/-! ### Sparse-Support Bounds on Intermediate Matrix Powers `A ^ k` and `L₀` -/

private def arrowWalkAppend {V : Type*} {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∀ {w : V}, TauCeti.ArrowWalk D.AdjHom v w → TauCeti.ArrowWalk D.AdjHom u w
  | _, .nil _ => p
  | _, .cons q e => (arrowWalkAppend p q).cons e

private lemma arrowWalk_vertices_ne_nil {V : Type*} {D : Digraph V} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) : q.vertices ≠ [] := by
  cases q <;> simp

private lemma arrowWalk_vertices_head? {V : Type*} {D : Digraph V} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) : q.vertices.head? = some u := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction q with
  | nil => simp
  | cons q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.head?_append_of_ne_nil _ (arrowWalk_vertices_ne_nil q), ih]

private lemma arrowWalkAppend_vertices {V : Type*} {D : Digraph V} {u v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (q : TauCeti.ArrowWalk D.AdjHom v w) :
    (arrowWalkAppend p q).vertices = p.vertices ++ q.vertices.tail := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction q with
  | nil => simp [arrowWalkAppend]
  | cons q e ih =>
    simp only [arrowWalkAppend, TauCeti.ArrowWalk.vertices_cons, ih, List.concat_eq_append]
    rw [List.tail_append_of_ne_nil (arrowWalk_vertices_ne_nil q), List.append_assoc]

private lemma arrowWalkAppend_injective_mid {V : Type*} {D : Digraph V} {u₀ u v v₀ : V}
    (p₁ : TauCeti.ArrowWalk D.AdjHom u₀ u) (p₂ : TauCeti.ArrowWalk D.AdjHom v v₀) :
    Function.Injective (fun q : TauCeti.ArrowWalk D.AdjHom u v ↦
      arrowWalkAppend (arrowWalkAppend p₁ q) p₂) := by
  intro q₁ q₂ h
  apply TauCeti.ArrowWalk.vertices_injective
  have hv := congrArg TauCeti.ArrowWalk.vertices h
  simp only [arrowWalkAppend_vertices, List.append_assoc, List.append_cancel_right_eq,
    List.append_cancel_left_eq] at hv
  have hhd₁ : q₁.vertices.head? = some u := arrowWalk_vertices_head? q₁
  have hhd₂ : q₂.vertices.head? = some u := arrowWalk_vertices_head? q₂
  cases h₁ : q₁.vertices with
  | nil => simp [h₁] at hhd₁
  | cons x₁ xs₁ =>
    cases h₂ : q₂.vertices with
    | nil => simp [h₂] at hhd₂
    | cons x₂ xs₂ =>
      simp only [h₁, List.head?_cons, Option.some.injEq] at hhd₁
      simp only [h₂, List.head?_cons, Option.some.injEq] at hhd₂
      simp only [h₁, h₂, List.tail_cons] at hv
      rw [hhd₁, hhd₂, hv]

private lemma arrowWalk_split_of_mem_vertices {V : Type*} {D : Digraph V} {a : V} :
    ∀ {b : V} (p : TauCeti.ArrowWalk D.AdjHom a b) {u : V}, u ∈ p.vertices →
      Nonempty (TauCeti.ArrowWalk D.AdjHom a u) ∧ Nonempty (TauCeti.ArrowWalk D.AdjHom u b)
  | _, .nil _, u, hu => by
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hu
    subst hu
    exact ⟨⟨.nil _⟩, ⟨.nil _⟩⟩
  | _, .cons q e, u, hu => by
    simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hu
    rcases hu with hq | rfl
    · obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ := arrowWalk_split_of_mem_vertices q hq
      exact ⟨⟨p₁⟩, ⟨p₂.cons e⟩⟩
    · exact ⟨⟨q.cons e⟩, ⟨.nil _⟩⟩

private lemma exists_walk_from_minimal_and_to_maximal {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P) (u : CompressedVertex M) :
    ∃ (u₀ : minimalElements (CompressedVertex M)) (v₀ : maximalElements (CompressedVertex M)),
      Nonempty (TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u₀.1 u) ∧
      Nonempty (TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v₀.1) := by
  classical
  have hchain : IsChain (· ≤ ·) (({u.1} : Finset P) : Set P) := by simp
  obtain ⟨C, hC_max, hC_sub⟩ := exists_mem_maximalChains_subset hchain
  have hCne : C.Nonempty := ⟨u.1, hC_sub (Finset.mem_singleton_self u.1)⟩
  have hl : C.card - 1 + 1 = C.card := Nat.sub_add_cancel (Finset.card_pos.mpr hCne)
  obtain ⟨⟨u₀, v₀, p, _⟩, hp⟩ :=
    (compressedWalkEquivMaximalChain hM (C.card - 1)).surjective ⟨C, hC_max, hl.symm⟩
  have hC_eq : walkToChain M p = C := congrArg Subtype.val hp
  have hu_C : u.1 ∈ C := hC_sub (Finset.mem_singleton_self u.1)
  have hu_inter :
      u.1 ∈ (walkToChain M p : Set P) ∩
        ((compressedSpine M ∪ (Finset.univ \ M) : Finset P) : Set P) := by
    rw [hC_eq]; exact ⟨hu_C, u.2⟩
  rw [(walkToChain_spec hM p).2.2.2.2] at hu_inter
  obtain ⟨w, hw_mem, hwu⟩ := hu_inter
  have hwu_eq : w = u := Subtype.ext hwu
  subst hwu_eq
  obtain ⟨hpre, hpost⟩ := arrowWalk_split_of_mem_vertices p hw_mem
  exact ⟨u₀, v₀, hpre, hpost⟩

private lemma walkToChain_min_max_injective {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P)
    {u₀ : minimalElements (CompressedVertex M)} {v₀ : maximalElements (CompressedVertex M)} :
    Function.Injective (fun p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u₀.1 v₀.1 ↦
      walkToChain M p) := by
  intro p₁ p₂ hC
  dsimp only at hC
  have hw_eq : walkWeight M p₁ = walkWeight M p₂ := by
    have h1 := (walkToChain_spec hM p₁).2.2.2.1
    have h2 := (walkToChain_spec hM p₂).2.2.2.1
    rw [hC] at h1
    omega
  let l := walkWeight M p₁
  let e := compressedWalkEquivMaximalChain hM l
  have h₂ :
      (⟨u₀, v₀, ⟨p₁, rfl⟩⟩ :
          Σ (u : minimalElements (CompressedVertex M)) (v : maximalElements (CompressedVertex M)),
            {p : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u.1 v.1 //
              walkWeight M p = l}) =
        ⟨u₀, v₀, ⟨p₂, hw_eq.symm⟩⟩ :=
    e.injective (Subtype.ext hC)
  cases h₂
  rfl

private lemma finsetWalkLength_card_le_card_maximalChains {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} (hM : M ∈ maximalChains P) (k : ℕ) (u v : CompressedVertex M) :
    ((compressedStepDigraph M).finsetWalkLength k u v).card ≤ (maximalChains P).card := by
  classical
  obtain ⟨u₀, v₀, ⟨p_pre⟩, _⟩ := exists_walk_from_minimal_and_to_maximal hM u
  obtain ⟨_, v₁, _, ⟨p_post⟩⟩ := exists_walk_from_minimal_and_to_maximal hM v
  let φ : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v → Finset P :=
    fun q ↦ walkToChain M (arrowWalkAppend (arrowWalkAppend p_pre q) p_post)
  have hφ_inj : Function.Injective φ :=
    (walkToChain_min_max_injective hM).comp (arrowWalkAppend_injective_mid p_pre p_post)
  refine Finset.card_le_card_of_injOn φ (fun q _ ↦ ?_) (fun q₁ _ q₂ _ h ↦ hφ_inj h)
  let e := compressedWalkEquivMaximalChain hM
    (walkWeight M (arrowWalkAppend (arrowWalkAppend p_pre q) p_post))
  exact (e ⟨u₀, v₁, ⟨_, rfl⟩⟩).2.1

private lemma support_card_le_eval_one (f : Polynomial ℕ) : f.support.card ≤ f.eval 1 := by
  rw [Polynomial.eval_eq_sum]
  calc
    f.support.card = ∑ _l ∈ f.support, 1 := by simp
    _ ≤ ∑ l ∈ f.support, f.coeff l * 1 ^ l := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [Polynomial.mem_support_iff] at hl
      simp only [one_pow, mul_one]
      exact Nat.pos_of_ne_zero hl
    _ = f.sum fun e a ↦ a * 1 ^ e := rfl

private lemma coeff_le_eval_one (f : Polynomial ℕ) (l : ℕ) : f.coeff l ≤ f.eval 1 := by
  by_cases hl : l ∈ f.support
  · rw [Polynomial.eval_eq_sum]
    change f.coeff l ≤ ∑ j ∈ f.support, f.coeff j * 1 ^ j
    simpa only [one_pow, mul_one] using
      Finset.single_le_sum (f := fun j ↦ f.coeff j * 1 ^ j) (fun _ _ ↦ Nat.zero_le _) hl
  · simp only [Polynomial.mem_support_iff, not_not] at hl
    rw [hl]
    exact Nat.zero_le _

/-- For every entry `(u, v)` and every step `k : ℕ`, the walk-weight sum
`((compressedPolyAdjMatrix M ^ k) u v).eval 1` is at most `S.card = (maxChainCardMultiset P).card`.
-/
theorem compressedPolyAdjMatrix_pow_apply_eval_one_le {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {M : Finset P} (hM : M ∈ maximalChains P) (k : ℕ)
    (u v : CompressedVertex M) :
    ((compressedPolyAdjMatrix M ^ k) u v).eval 1 ≤ (maxChainCardMultiset P).card := by
  rw [compressedPolyAdjMatrix_pow_apply_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one,
    Finset.sum_const, smul_eq_mul, card_maxChainCardMultiset]
  exact finsetWalkLength_card_le_card_maximalChains hM k u v

/-- For every entry `(u, v)` and every step `k : ℕ`, the sparse support of `(A ^ k) u v` has
cardinality at most `(maxChainCardMultiset P).card`. -/
theorem compressedPolyAdjMatrix_pow_apply_support_card_le {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] {M : Finset P} (hM : M ∈ maximalChains P) (k : ℕ)
    (u v : CompressedVertex M) :
    ((compressedPolyAdjMatrix M ^ k) u v).support.card ≤ (maxChainCardMultiset P).card :=
  (support_card_le_eval_one _).trans (compressedPolyAdjMatrix_pow_apply_eval_one_le hM k u v)

/-- For every entry `(u, v)`, step `k : ℕ`, and degree `l : ℕ`,
`((compressedPolyAdjMatrix M ^ k) u v).coeff l ≤ (maxChainCardMultiset P).card`. -/
theorem compressedPolyAdjMatrix_pow_apply_coeff_le {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {M : Finset P} (hM : M ∈ maximalChains P) (k l : ℕ)
    (u v : CompressedVertex M) :
    ((compressedPolyAdjMatrix M ^ k) u v).coeff l ≤ (maxChainCardMultiset P).card :=
  (coeff_le_eval_one _ l).trans (compressedPolyAdjMatrix_pow_apply_eval_one_le hM k u v)

/-- For every entry `(u, v)` of `L₀`, the total walk count `(L₀ u v).eval 1` is at most
`(maxChainCardMultiset P).card`. -/
theorem validationPolyZero_apply_eval_one_le {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {M : Finset P} (hM : M ∈ maximalChains P) (u v : CompressedVertex M) :
    let n := (maxChainCardMultiset P).card
    let L₀ := ∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    (L₀ u v).eval 1 ≤ (maxChainCardMultiset P).card := by
  classical
  dsimp only
  set n := (maxChainCardMultiset P).card
  obtain ⟨u₀, _, ⟨p_pre⟩, _⟩ := exists_walk_from_minimal_and_to_maximal hM u
  obtain ⟨_, v₁, _, ⟨p_post⟩⟩ := exists_walk_from_minimal_and_to_maximal hM v
  let φ : TauCeti.ArrowWalk (compressedStepDigraph M).AdjHom u v → Finset P :=
    fun q ↦ walkToChain M (arrowWalkAppend (arrowWalkAppend p_pre q) p_post)
  have hφ_inj : Function.Injective φ :=
    (walkToChain_min_max_injective hM).comp (arrowWalkAppend_injective_mid p_pre p_post)
  have hsum_eq :
      ((∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k) u v).eval 1 =
        ((Finset.Iic (3 * n - 1)).biUnion
          (fun k ↦ (compressedStepDigraph M).finsetWalkLength k u v)).card := by
    rw [Matrix.sum_apply, ← Polynomial.coe_evalRingHom, map_sum]
    simp_rw [Polynomial.coe_evalRingHom, compressedPolyAdjMatrix_pow_apply_eq_sum,
      ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
      Polynomial.eval_monomial, one_pow, mul_one, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_biUnion]
    intro k₁ _ k₂ _ hk
    refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ hk ?_
    rw [Digraph.mem_finsetWalkLength_iff] at hq₁ hq₂
    exact hq₁.symm.trans hq₂
  rw [hsum_eq]
  change ((Finset.Iic (3 * n - 1)).biUnion _).card ≤ (maxChainCardMultiset P).card
  rw [card_maxChainCardMultiset]
  refine Finset.card_le_card_of_injOn φ (fun q _ ↦ ?_) (fun q₁ _ q₂ _ h ↦ hφ_inj h)
  let e := compressedWalkEquivMaximalChain hM
    (walkWeight M (arrowWalkAppend (arrowWalkAppend p_pre q) p_post))
  exact (e ⟨u₀, v₁, ⟨_, rfl⟩⟩).2.1

/-- For every entry `(u, v)` of `L₀`, the sparse support `(L₀ u v).support` has cardinality at
most `(maxChainCardMultiset P).card`. -/
theorem validationPolyZero_apply_support_card_le {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] {M : Finset P} (hM : M ∈ maximalChains P) (u v : CompressedVertex M) :
    let n := (maxChainCardMultiset P).card
    let L₀ := ∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    (L₀ u v).support.card ≤ (maxChainCardMultiset P).card :=
  (support_card_le_eval_one _).trans (validationPolyZero_apply_eval_one_le hM u v)

/-- **Sparse-Support Certificate Bounds on Intermediate Powers `A ^ k` and `L₀`**: packages the
polynomial-in-`multisetBitSize S` vertex, cutoff, edge-weight, degree, sparse support cardinality,
and entrywise coefficient bounds across all intermediate powers `(compressedPolyAdjMatrix M) ^ k`
and `L₀`. -/
theorem compressedValidationCertificate_sparse_bounds {P : Type*}
    [PartialOrder P] [Fintype P] [DecidableEq P] {S : Multiset ℕ}
    (hS : S ≠ 0) (hpos : ∀ x ∈ S, 0 < x) (hPS : maxChainCardMultiset P = S)
    (hPcard : Fintype.card P ≤ S.sup + S.card - 1) {M : Finset P}
    (hM : M ∈ maximalChains P) (hMcard : M.card = S.sup) :
    let L₀ := ∑ k ∈ Finset.Iic (3 * S.card - 1), (compressedPolyAdjMatrix M) ^ k
    Fintype.card (CompressedVertex M) ≤ 3 * multisetBitSize S - 1 ∧
      (∀ k : ℕ, ∀ u v : CompressedVertex M,
        ((compressedPolyAdjMatrix M ^ k) u v).support.card ≤ S.card ∧
        ((compressedPolyAdjMatrix M ^ k) u v).eval 1 ≤ S.card ∧
        (∀ l ∈ ((compressedPolyAdjMatrix M ^ k) u v).support, l < S.sup) ∧
        (∀ l : ℕ, ((compressedPolyAdjMatrix M ^ k) u v).coeff l ≤ S.card)) ∧
      (∀ u v : CompressedVertex M,
        (L₀ u v).support.card ≤ S.card ∧
        (L₀ u v).eval 1 ≤ S.card ∧
        (∀ l ∈ (L₀ u v).support, l < S.sup) ∧
        (∀ l : ℕ, (L₀ u v).coeff l ≤ S.card)) := by
  have hm_pos : 0 < S.sup := hpos S.sup (sup_mem_of_ne_zero hS)
  have hMne : M.Nonempty := Finset.card_pos.mp (hMcard ▸ hm_pos)
  let _ : Nonempty P := ⟨hMne.choose⟩
  have hcert := compressedValidationCertificate_bounds hS hpos hPS hPcard hM hMcard
  refine ⟨hcert.1, fun k u v ↦ ?_, fun u v ↦ ?_⟩
  · refine ⟨?_, ?_, fun l hl ↦ ?_, fun l ↦ ?_⟩
    · rw [← hPS]; exact compressedPolyAdjMatrix_pow_apply_support_card_le hM k u v
    · rw [← hPS]; exact compressedPolyAdjMatrix_pow_apply_eval_one_le hM k u v
    · rw [Polynomial.mem_support_iff] at hl
      by_contra hlt
      apply hl
      exact compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_sup_le hM k
        (hPS ▸ le_of_not_gt hlt) u v
    · rw [← hPS]; exact compressedPolyAdjMatrix_pow_apply_coeff_le hM k l u v
  · refine ⟨?_, ?_, fun l hl ↦ ?_, fun l ↦ ?_⟩
    · rw [← hPS]; exact validationPolyZero_apply_support_card_le hM u v
    · rw [← hPS]; exact validationPolyZero_apply_eval_one_le hM u v
    · rw [Polynomial.mem_support_iff] at hl
      by_contra hlt
      apply hl
      simp_rw [Matrix.sum_apply, coeff_finset_sum]
      exact Finset.sum_eq_zero fun k _ ↦
        compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_sup_le hM k
          (hPS ▸ le_of_not_gt hlt) u v
    · exact (coeff_le_eval_one _ l).trans
        (by rw [← hPS]; exact validationPolyZero_apply_eval_one_le hM u v)

end ValidationPolynomial

end Papers.arxiv_2305_17541
