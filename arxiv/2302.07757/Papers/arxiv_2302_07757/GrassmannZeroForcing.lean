module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07757.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Papers.arxiv_2302_07757.GrassmannZeroForcingCoord
import Papers.arxiv_2302_07757.KneserWhiteSets
import Papers.arxiv_2302_07757.Preliminaries

/-!
# Zero Forcing Numbers of Generalized Grassmann Graphs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
results in Subsection 4.2 of `arXiv:2302.07757` (*On the diameter and
zero forcing number of some graph classes in the Johnson, Grassmann and Hamming association
scheme*), reusing the coordinate-subspace construction and zero forcing proof from
`GrassmannZeroForcingCoord.lean`:

1. `zeroForcing_genGrassmannGraph_ge`: lower bound
   $Z(J_{q,\{0,\dots,t\}}(n,k)) \ge \binom{n}{k}_q - \binom{2k - 2t}{k - t}$ for $n \ge 2k + 1$
   and $0 \le t < k$, proved via Z-Grundy domination and Füredi's skew Bollobás inequality for
   subspaces (`skew_bollobas_submodule`).
2. `zeroForcing_genGrassmannGraph_le`: upper bound
   $Z(J_{q,S}(n,k)) \le Z_t(J_{q,S}(n,k)) \le Z_c(J_{q,S}(n,k)) \le \binom{n}{k}_q -
   \binom{2k - 2t}{k - t}$ for $S \subseteq \{0, \dots, k-2\}$, $t = \max(S)$, and
   $n \ge \max(3k - 2t + 1, 2k + 1)$, with equality throughout when $S = \{0, \dots, t\}$.

## Main declarations

- `Papers.arxiv_2302_07757.zeroForcing_genGrassmannGraph_ge`
- `Papers.arxiv_2302_07757.zeroForcing_genGrassmannGraph_le`

## Source correspondence

- `main.tex`, Subsection 4.2 (, lines
  586–624), adapting the coordinate construction of Subsection 4.1 (,
  lines 542–559).

## Formalization Notes

None (see `Papers/arxiv_2302_07757/Preliminaries.lean` for the $t \le \min(r, s)$ boundary note
on ).
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### 1. Lower Bound -/

section LowerBound

/-- **Theorem **: for a finite field `F`, `t < k`, `2 * k + 1 ≤ n`,
and `S = Finset.range (t + 1)`, the zero forcing number of `genGrassmannGraph F n k S` is at
least `qBinom (Fintype.card F) n k - (2 * k - 2 * t).choose (k - t)`. -/
theorem zeroForcing_genGrassmannGraph_ge {F : Type*} [Field F] [Fintype F]
    {n k t : ℕ} (ht : t < k) (hn : 2 * k + 1 ≤ n) :
    qBinom (Fintype.card F) n k - (2 * k - 2 * t).choose (k - t) ≤
      (genGrassmannGraph F n k (Finset.range (t + 1))).zeroForcingNumber := by
  classical
  let V := {W : Submodule F (Fin n → F) // Module.finrank F W = k}
  have : Finite V := Subtype.finite
  let : Fintype V := Fintype.ofFinite V
  let G := genGrassmannGraph F n k (Finset.range (t + 1))
  obtain ⟨seq, hseq, hlen⟩ := G.exists_isZGrundySeq_length_eq
  let m := seq.length
  let w : Fin m → V := fun i ↦ (hseq i).choose
  have hw_mem : ∀ i : Fin m, w i ∈ G.zGrundyFootprint seq i := fun i ↦ (hseq i).choose_spec
  have hbol := skew_bollobas_submodule (F := F) (V := Fin n → F) (r := k) (s := k) (t := t)
    (m := m) ht.le ht.le (U := fun i ↦ (seq[i]).1) (W := fun i ↦ (w i).1)
    (fun i ↦ (seq[i]).2) (fun i ↦ (w i).2)
    (fun i ↦ by
      have hadj := ((genGrassmannGraph_adj _ _).mp
        ((G.mem_zGrundyFootprint_iff seq i (w i)).mp (hw_mem i)).1).2
      rw [Finset.mem_range] at hadj; exact Nat.lt_succ_iff.mp hadj)
    (fun i j hij ↦ by
      have hnot := ((G.mem_zGrundyFootprint_iff seq j (w j)).mp (hw_mem j)).2 i hij
      have hnotS : Module.finrank F ↥((seq[i]).1 ⊓ (w j).1) ∉ Finset.range (t + 1) :=
        fun hm ↦ hnot.2 ⟨hnot.1.symm, hm⟩
      rw [Finset.mem_range, not_lt] at hnotS; exact hnotS)
  have hkk : k + k - 2 * t = 2 * k - 2 * t := by omega
  dsimp only [m] at hbol
  rw [hkk, hlen] at hbol
  have hle_qbinom : n.choose k ≤ qBinom (Fintype.card F) n k := by
    have hc := Fintype.card_le_of_injective (coordSubspaceEmb F n k)
      (coordSubspaceEmb F n k).injective
    rwa [card_genJohnsonGraph_vert, card_genGrassmannGraph_vert] at hc
  have hno_underflow : (2 * k - 2 * t).choose (k - t) ≤ qBinom (Fintype.card F) n k :=
    (choose_two_mul_sub_le_choose ht.le hn).trans hle_qbinom
  have hsum_eq : qBinom (Fintype.card F) n k - (2 * k - 2 * t).choose (k - t) +
      (2 * k - 2 * t).choose (k - t) = qBinom (Fintype.card F) n k :=
    Nat.sub_add_cancel hno_underflow
  have hdual : G.zGrundyDominationNumber + G.zeroForcingNumber = qBinom (Fintype.card F) n k := by
    rw [← card_genGrassmannGraph_vert F n k]
    exact G.zGrundyDominationNumber_add_zeroForcingNumber_eq_card
  change _ ≤ G.zeroForcingNumber
  omega

end LowerBound

/-! ### 2. Connectivity of `G[B]` and Degree Lower Bound -/

section ConnectivityAndDegree

private noncomputable def coordSet (F : Type*) [Field F] {n k : ℕ}
    (U : {W : Submodule F (Fin n → F) // Module.finrank F W = k}) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ coordVec F n i ∈ U.1

private lemma coordSubspace_coordSet_le {F : Type*} [Field F] {n k : ℕ}
    (U : {W : Submodule F (Fin n → F) // Module.finrank F W = k}) :
    coordSubspace F (coordSet F U) ≤ U.1 := by
  classical
  rw [coordSubspace_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [Finset.mem_coe, coordSet, Finset.mem_filter] at hi
  exact hi.2

private lemma card_coordSet_le {F : Type*} [Field F] {n k : ℕ}
    (U : {W : Submodule F (Fin n → F) // Module.finrank F W = k}) :
    (coordSet F U).card ≤ k :=
  calc (coordSet F U).card
    _ = Module.finrank F (coordSubspace F (coordSet F U)) := (finrank_coordSubspace _).symm
    _ ≤ Module.finrank F U.1 := Submodule.finrank_mono (coordSubspace_coordSet_le U)
    _ = k := U.2

private lemma exists_pivotComplement {F : Type*} [Field F] {n k : ℕ}
    (U : Submodule F (Fin n → F)) (hU : Module.finrank F U = k) (hk : k ≤ n) :
    ∃ Pc : Finset (Fin n), Pc.card = n - k ∧ U ⊓ coordSubspace F Pc = ⊥ := by
  have hstep : ∀ m ≤ n - k, ∃ Q : Finset (Fin n), Q.card = m ∧ U ⊓ coordSubspace F Q = ⊥ := by
    intro m hm
    induction m with
    | zero => refine ⟨∅, Finset.card_empty, ?_⟩; rw [coordSubspace_def]; simp
    | succ m ih =>
      obtain ⟨Q, hQc, hQinf⟩ := ih (Nat.le_of_succ_le hm)
      have hdim_sup : Module.finrank F ↥(U ⊔ coordSubspace F Q) = k + m := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (coordSubspace F Q)
        rw [hQinf, finrank_bot, add_zero, hU, finrank_coordSubspace, hQc] at hmod; exact hmod
      have hex_i : ∃ i : Fin n, coordVec F n i ∉ U ⊔ coordSubspace F Q := by
        by_contra hAll; push Not at hAll
        have htop : coordSubspace F (Finset.univ : Finset (Fin n)) ≤ U ⊔ coordSubspace F Q := by
          rw [coordSubspace_def]
          exact Submodule.span_le.mpr (by rintro _ ⟨i, _, rfl⟩; exact hAll i)
        have hle := Submodule.finrank_mono htop
        rw [finrank_coordSubspace, Finset.card_univ, Fintype.card_fin, hdim_sup] at hle; omega
      obtain ⟨i, hi⟩ := hex_i
      have hiQ : i ∉ Q := fun h ↦
        hi (Submodule.mem_sup_right ((coordVec_mem_coordSubspace_iff (F := F) Q i).mpr h))
      have hi' : coordVec F n i ∉ coordSubspace F Q ⊔ U := by rwa [sup_comm]
      have hinf_eq : U ⊓ coordSubspace F (insert i Q) = ⊥ := by
        have heq : coordSubspace F (insert i Q) = coordSubspace F Q ⊔ F ∙ coordVec F n i := by
          have h1 := coordSubspace_union (F := F) {i} Q
          rw [← Finset.insert_eq] at h1
          rw [← h1, coordSubspace_singleton, sup_comm]
        rw [inf_comm, heq, Submodule.sup_span_singleton_inf_eq_of_notMem_sup hi', inf_comm, hQinf]
      exact ⟨insert i Q, by rw [Finset.card_insert_of_notMem hiQ, hQc], hinf_eq⟩
  exact hstep (n - k) le_rfl

private lemma exists_le_and_le_finrank_eq {F : Type*} [Field F] {n : ℕ}
    {W₀ U : Submodule F (Fin n → F)} (hW₀U : W₀ ≤ U) {t : ℕ}
    (hW₀t : Module.finrank F W₀ ≤ t) (htU : t ≤ Module.finrank F U) :
    ∃ I : Submodule F (Fin n → F), W₀ ≤ I ∧ I ≤ U ∧ Module.finrank F I = t := by
  have haux : ∀ d : ℕ, Module.finrank F W₀ + d ≤ Module.finrank F U →
      ∃ I : Submodule F (Fin n → F),
        W₀ ≤ I ∧ I ≤ U ∧ Module.finrank F I = Module.finrank F W₀ + d := by
    intro d
    induction d with
    | zero => exact fun _ ↦ ⟨W₀, le_rfl, hW₀U, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨I, hWI, hIU, hI⟩ := ih (by omega)
      have hnotle : ¬ U ≤ I := fun hUI ↦ by have := Submodule.finrank_mono hUI; omega
      obtain ⟨v, hvU, hvI⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
      refine ⟨I ⊔ F ∙ v, hWI.trans le_sup_left,
        sup_le hIU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU)), ?_⟩
      rw [Submodule.finrank_sup_span_singleton hvI, hI, add_assoc]
  obtain ⟨I, hWI, hIU, hI⟩ := haux (t - Module.finrank F W₀) (by omega)
  exact ⟨I, hWI, hIU, by omega⟩

private lemma exists_coord_reachable_of_black
    {F : Type*} [Field F] {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n) :
    ∀ d : ℕ, ∀ U : {W : Submodule F (Fin n → F) // Module.finrank F W = k},
      (hU : U ∈ blackSet F n k t) → k - (coordSet F U).card = d →
      ∃ A : Finset (Fin n), ∃ hAc : A.card = k, ∃ hAb : A ∉ whiteOne n k t ∪ whiteTwo n k t,
        ((genGrassmannGraph F n k S).induce (blackSet F n k t)).Reachable ⟨U, hU⟩
          ⟨coordSubspaceEmb F n k ⟨A, hAc⟩, by
            simp only [mem_blackSet_iff, coe_coordSubspaceEmb, coordSubspace_inj.eq_iff]
            exact ⟨fun C hC h ↦ hAb (Finset.mem_union_left _ (h ▸ hC)),
              fun C hC h ↦ hAb (Finset.mem_union_right _ (h ▸ hC))⟩⟩ := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U hU hd
    have hcard_le := card_coordSet_le U
    by_cases hd0 : d = 0
    · have hck : (coordSet F U).card = k := by omega
      have hU_eq : coordSubspace F (coordSet F U) = U.1 :=
        Submodule.eq_of_le_of_finrank_eq (coordSubspace_coordSet_le U)
          (by rw [finrank_coordSubspace, hck, U.2])
      have h_not_w : coordSet F U ∉ whiteOne n k t ∪ whiteTwo n k t := fun hmem ↦
        (Finset.mem_union.mp hmem).elim
          (fun h1 ↦ (mem_blackSet_iff.mp hU).1 (coordSet F U) h1 hU_eq.symm)
          (fun h2 ↦ (mem_blackSet_iff.mp hU).2 (coordSet F U) h2 hU_eq.symm)
      have hmem_b : coordSubspaceEmb F n k ⟨coordSet F U, hck⟩ ∈ blackSet F n k t := by
        simp only [mem_blackSet_iff, coe_coordSubspaceEmb, coordSubspace_inj.eq_iff]
        exact ⟨fun C hC h ↦ h_not_w (Finset.mem_union_left _ (h ▸ hC)),
          fun C hC h ↦ h_not_w (Finset.mem_union_right _ (h ▸ hC))⟩
      refine ⟨coordSet F U, hck, h_not_w, ?_⟩
      have hsub : (⟨U, hU⟩ : blackSet F n k t) =
          ⟨coordSubspaceEmb F n k ⟨coordSet F U, hck⟩, hmem_b⟩ :=
        Subtype.ext (Subtype.ext
          (hU_eq.symm.trans (coe_coordSubspaceEmb ⟨coordSet F U, hck⟩).symm))
      rw [hsub]
    · have hc_lt : (coordSet F U).card < k := by omega
      have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
      obtain ⟨Pc, hPc_card, hPc_inf⟩ := exists_pivotComplement U.1 U.2 (by omega)
      have hdisj_cPc : Disjoint (coordSet F U) Pc := by
        refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
        rw [coordSet, Finset.mem_filter] at hi1
        have hbot : coordVec F n i ∈ (⊥ : Submodule F (Fin n → F)) :=
          hPc_inf ▸ Submodule.mem_inf.mpr
            ⟨hi1.2, (coordVec_mem_coordSubspace_iff (F := F) Pc i).mpr hi2⟩
        rw [Submodule.mem_bot] at hbot
        simpa [coordVec_def] using congrFun hbot i
      by_cases htc : t ≤ (coordSet F U).card
      · obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := Finset.exists_subset_card_eq htc
        have hdisj_I₀ : Disjoint I₀ Pc := hdisj_cPc.mono_left hI₀_sub
        obtain ⟨J, hJ, hIJ_b⟩ := exists_avoid_white_union (n := n) (k := k) (t := t)
          htk hn2 hI₀_card hdisj_I₀ (Or.inl (by omega))
        rw [Finset.mem_powersetCard] at hJ
        let M := I₀ ∪ J
        have hMc : M.card = k := by
          rw [Finset.card_union_of_disjoint (hdisj_I₀.mono_right hJ.1), hI₀_card, hJ.2]; omega
        let vM := coordSubspaceEmb F n k ⟨M, hMc⟩
        have hvM_b : vM ∈ blackSet F n k t := by
          simp only [vM, M, mem_blackSet_iff, coe_coordSubspaceEmb, coordSubspace_inj.eq_iff]
          exact ⟨fun C hC h ↦ hIJ_b (Finset.mem_union_left _ (h ▸ hC)),
            fun C hC h ↦ hIJ_b (Finset.mem_union_right _ (h ▸ hC))⟩
        have hvM_val : vM.1 = coordSubspace F M := coe_coordSubspaceEmb ⟨M, hMc⟩
        have hI₀_le : coordSubspace F I₀ ≤ U.1 :=
          (coordSubspace_le_coordSubspace_iff.mpr hI₀_sub).trans (coordSubspace_coordSet_le U)
        have hJ_disj_U : coordSubspace F J ⊓ U.1 = ⊥ := by
          rw [inf_comm]
          exact eq_bot_iff.mpr (hPc_inf ▸ inf_le_inf_left U.1
            (coordSubspace_le_coordSubspace_iff.mpr hJ.1))
        have hinf_eq : U.1 ⊓ coordSubspace F M = coordSubspace F I₀ := by
          rw [inf_comm, show M = I₀ ∪ J from rfl, ← coordSubspace_union,
            sup_inf_assoc_of_le (coordSubspace F J) hI₀_le, hJ_disj_U, sup_bot_eq]
        have hne : U ≠ vM := fun heq ↦ by
          have hc : Module.finrank F ↥(U.1 ⊓ vM.1) = k := by rw [← heq, inf_idem, U.2]
          rw [hvM_val, hinf_eq, finrank_coordSubspace, hI₀_card] at hc; omega
        have hadj : (genGrassmannGraph F n k S).Adj U vM := by
          rw [genGrassmannGraph_adj]; refine ⟨hne, ?_⟩
          rw [hvM_val, hinf_eq, finrank_coordSubspace, hI₀_card, ht_eq]
          exact Finset.max'_mem S hS_ne
        exact ⟨M, hMc, hIJ_b, Adj.reachable (show ((genGrassmannGraph F n k S).induce
          (blackSet F n k t)).Adj ⟨U, hU⟩ ⟨vM, hvM_b⟩ from hadj)⟩
      · have hct : (coordSet F U).card < t := Nat.lt_of_not_ge htc
        obtain ⟨I, hcs_le_I, hI_le_U, hI_dim⟩ := exists_le_and_le_finrank_eq (t := t)
          (coordSubspace_coordSet_le U) (by rw [finrank_coordSubspace]; exact hct.le)
          (by rw [U.2]; omega)
        let bad := (whiteOne n k t ∪ whiteTwo n k t).image (fun A ↦ A ∩ Pc)
        have hbad_lt : bad.card < (Pc.powersetCard (k - t)).card := by
          have h1 := Finset.card_image_le (s := whiteOne n k t ∪ whiteTwo n k t) (f := (· ∩ Pc))
          have hlt := choose_lt_choose_of_lt (r := k - t) (a := 2 * k - 2 * t) (b := n - k)
            (by omega) (by omega) (by omega)
          rw [card_whiteOne_union_whiteTwo htk hn2] at h1
          rw [Finset.card_powersetCard, hPc_card]; dsimp only [bad]; omega
        obtain ⟨J, hJ, hJ_nbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
        rw [Finset.mem_powersetCard] at hJ
        let U' := I ⊔ coordSubspace F J
        have hIJ_inf : I ⊓ coordSubspace F J = ⊥ := eq_bot_iff.mpr
          (hPc_inf ▸ inf_le_inf hI_le_U (coordSubspace_le_coordSubspace_iff.mpr hJ.1))
        have hU'_dim : Module.finrank F U' = k := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq I (coordSubspace F J)
          rw [hIJ_inf, finrank_bot, add_zero, hI_dim, finrank_coordSubspace, hJ.2] at hmod
          dsimp only [U']; omega
        let u' : {W : Submodule F (Fin n → F) // Module.finrank F W = k} := ⟨U', hU'_dim⟩
        have hnot_w : ∀ A ∈ whiteOne n k t ∪ whiteTwo n k t, U' ≠ coordSubspace F A := by
          intro A hA hUA
          have hA_card : A.card = k := (Finset.mem_union.mp hA).elim
            (fun h1 ↦ ((mem_whiteOne_iff htk hn2).mp h1).1)
            (fun h2 ↦ ((mem_whiteTwo_iff htk hn2).mp h2).1)
          have hJ_sub : J ⊆ A ∩ Pc := Finset.subset_inter (fun j hjJ ↦ by
            rw [← coordVec_mem_coordSubspace_iff (F := F) A j, ← hUA]
            exact Submodule.mem_sup_right
              ((coordVec_mem_coordSubspace_iff (F := F) J j).mpr hjJ)) hJ.1
          have hAPc_inf : I ⊓ coordSubspace F (A ∩ Pc) = ⊥ := eq_bot_iff.mpr
            (hPc_inf ▸ inf_le_inf hI_le_U
              (coordSubspace_le_coordSubspace_iff.mpr Finset.inter_subset_right))
          have hI_le_A : I ≤ coordSubspace F A := hUA ▸ (le_sup_left : I ≤ U')
          have hAPc_dim := Submodule.finrank_mono (sup_le hI_le_A
            (coordSubspace_le_coordSubspace_iff.mpr (Finset.inter_subset_left (s₂ := Pc))))
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq I (coordSubspace F (A ∩ Pc))
          rw [hAPc_inf, finrank_bot, add_zero, hI_dim, finrank_coordSubspace] at hmod
          rw [hmod, finrank_coordSubspace, hA_card] at hAPc_dim
          exact hJ_nbad (Finset.mem_image.mpr
            ⟨A, hA, (Finset.eq_of_subset_of_card_le hJ_sub (by omega)).symm⟩)
        have hu'_b : u' ∈ blackSet F n k t := mem_blackSet_iff.mpr
          ⟨fun A hA ↦ hnot_w A (Finset.mem_union_left _ hA),
           fun A hA ↦ hnot_w A (Finset.mem_union_right _ hA)⟩
        have hJ_disj_U : coordSubspace F J ⊓ U.1 = ⊥ := by
          rw [inf_comm]
          exact eq_bot_iff.mpr (hPc_inf ▸ inf_le_inf_left U.1
            (coordSubspace_le_coordSubspace_iff.mpr hJ.1))
        have hinf_U : U.1 ⊓ U' = I := by
          rw [inf_comm, show U' = I ⊔ coordSubspace F J from rfl,
            sup_inf_assoc_of_le (coordSubspace F J) hI_le_U, hJ_disj_U, sup_bot_eq]
        have hne : U ≠ u' := fun heq ↦ by
          have hc : Module.finrank F ↥(U.1 ⊓ u'.1) = k := by rw [← heq, inf_idem, U.2]
          change Module.finrank F ↥(U.1 ⊓ U') = k at hc
          rw [hinf_U, hI_dim] at hc; omega
        have hadj : (genGrassmannGraph F n k S).Adj U u' := by
          rw [genGrassmannGraph_adj]; refine ⟨hne, ?_⟩
          change Module.finrank F ↥(U.1 ⊓ U') ∈ S
          rw [hinf_U, hI_dim, ht_eq]; exact Finset.max'_mem S hS_ne
        have hc_sub : coordSet F U ∪ J ⊆ coordSet F u' := fun i hi ↦ by
          rw [coordSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hi with hiU | hiJ
          · exact Submodule.mem_sup_left
              (hcs_le_I ((coordVec_mem_coordSubspace_iff (F := F) (coordSet F U) i).mpr hiU))
          · exact Submodule.mem_sup_right ((coordVec_mem_coordSubspace_iff (F := F) J i).mpr hiJ)
        have hcard_gt : (coordSet F U).card < (coordSet F u').card := by
          have h1 := Finset.card_le_card hc_sub
          rw [Finset.card_union_of_disjoint (hdisj_cPc.mono_right hJ.1), hJ.2] at h1; omega
        have hd'_lt : k - (coordSet F u').card < d := by
          have hcu' := card_coordSet_le u'; omega
        obtain ⟨A, hAc, hA_b, hreach⟩ := ih (k - (coordSet F u').card) hd'_lt u' hu'_b rfl
        exact ⟨A, hAc, hA_b, (Adj.reachable (show ((genGrassmannGraph F n k S).induce
          (blackSet F n k t)).Adj ⟨U, hU⟩ ⟨u', hu'_b⟩ from hadj)).trans hreach⟩

private lemma induce_blackSet_connected
    {F : Type*} [Field F] {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n) :
    ((genGrassmannGraph F n k S).induce (blackSet F n k t)).Connected := by
  obtain ⟨v₀, hv₀⟩ := blackSet_nonempty (F := F) htk (le_trans (le_max_right _ _) hn)
  exact {
    preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
      obtain ⟨A₁, hA₁c, hA₁b, hr₁⟩ :=
        exists_coord_reachable_of_black htk hS_ne ht_eq hn (k - (coordSet F u).card) u hu rfl
      obtain ⟨A₂, hA₂c, hA₂b, hr₂⟩ :=
        exists_coord_reachable_of_black htk hS_ne ht_eq hn (k - (coordSet F v).card) v hv rfl
      exact hr₁.trans ((reachable_induce_coordSubspace (F := F) (S := S) htk hS_ne ht_eq hn
        hA₁c hA₂c hA₁b hA₂b).trans hr₂.symm)
    nonempty := ⟨⟨v₀, hv₀⟩⟩
  }

private lemma genGrassmannGraph_deg_ge_two
    {F : Type*} [Field F] [Finite F] {n k t : ℕ} {S : Finset ℕ}
    (htk : t + 2 ≤ k) (hS_ne : S.Nonempty) (ht_eq : t = S.max' hS_ne)
    (hn2 : 2 * k + 1 ≤ n)
    (v : {W : Submodule F (Fin n → F) // Module.finrank F W = k}) :
    ∃ w₁ w₂ : {W : Submodule F (Fin n → F) // Module.finrank F W = k},
      w₁ ≠ w₂ ∧ (genGrassmannGraph F n k S).Adj v w₁ ∧
      (genGrassmannGraph F n k S).Adj v w₂ := by
  let V_sub := {b : Submodule F (Fin n → F) //
    Module.finrank F b = k ∧ Module.finrank F ↥(b ⊓ v.1) = t}
  have hcard_eq : Nat.card V_sub =
      qBinom (Nat.card F) k t * qBinom (Nat.card F) (n - k) (k - t) *
        Nat.card F ^ ((k - t) * (k - t)) := by
    have h := Submodule.natCard_finrank_eq_and_finrank_inf_eq v.1 (h := t) (k := k) (by omega)
    rwa [v.2, Module.finrank_fin_fun] at h
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have h1 : 1 ≤ qBinom (Nat.card F) k t := Nat.qBinom_pos _ (by omega)
  have h2 : 1 ≤ qBinom (Nat.card F) (n - k) (k - t) := Nat.qBinom_pos _ (by omega)
  have h3 : 2 ≤ Nat.card F ^ ((k - t) * (k - t)) := by
    have hexp : 1 ≤ (k - t) * (k - t) := Nat.mul_pos (by omega) (by omega)
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ((k - t) * (k - t)) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ Nat.card F ^ ((k - t) * (k - t)) := Nat.pow_le_pow_left hq _
  have hcard_ge : 2 ≤ Nat.card V_sub := by
    rw [hcard_eq]
    calc 2 ≤ 1 * 1 * 2 := by norm_num
      _ ≤ qBinom (Nat.card F) k t * qBinom (Nat.card F) (n - k) (k - t) *
          Nat.card F ^ ((k - t) * (k - t)) := by gcongr
  have : Finite V_sub := Subtype.finite
  have : Nontrivial V_sub := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card V_sub)
  obtain ⟨b₁, b₂, hbne⟩ := exists_pair_ne V_sub
  let w₁ : {W : Submodule F (Fin n → F) // Module.finrank F W = k} := ⟨b₁.1, b₁.2.1⟩
  let w₂ : {W : Submodule F (Fin n → F) // Module.finrank F W = k} := ⟨b₂.1, b₂.2.1⟩
  have hne : w₁ ≠ w₂ := fun h ↦
    hbne (Subtype.ext (by simpa [w₁, w₂] using congrArg Subtype.val h))
  have hadj₁ : (genGrassmannGraph F n k S).Adj v w₁ := by
    rw [genGrassmannGraph_adj]; refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 := b₁.2.2; rw [← congrArg Subtype.val h, inf_idem, v.2] at h1; omega
    · rw [inf_comm, b₁.2.2, ht_eq]; exact Finset.max'_mem S hS_ne
  have hadj₂ : (genGrassmannGraph F n k S).Adj v w₂ := by
    rw [genGrassmannGraph_adj]; refine ⟨fun h ↦ ?_, ?_⟩
    · have h2 := b₂.2.2; rw [← congrArg Subtype.val h, inf_idem, v.2] at h2; omega
    · rw [inf_comm, b₂.2.2, ht_eq]; exact Finset.max'_mem S hS_ne
  exact ⟨w₁, w₂, hne, hadj₁, hadj₂⟩

end ConnectivityAndDegree

/-! ### 3. Main Upper Bound and Tightness Theorem -/

section UpperBound

/-- **Corollary **: for a finite field `F`, `S ⊆ Finset.range (k - 1)`
nonempty with `t = S.max' hS_ne`, and `max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n`,
`Z(G) ≤ Z_t(G) ≤ Z_c(G) ≤ qBinom (Fintype.card F) n k - (2 * k - 2 * t).choose (k - t)`,
where `G = genGrassmannGraph F n k S`, and equality holds throughout when
`S = Finset.range (t + 1)`. -/
theorem zeroForcing_genGrassmannGraph_le {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} {S : Finset ℕ} (hS_sub : S ⊆ Finset.range (k - 1))
    (hS_ne : S.Nonempty)
    (hn : max (3 * k - 2 * S.max' hS_ne + 1) (2 * k + 1) ≤ n) :
    ((genGrassmannGraph F n k S).zeroForcingNumber ≤
        totalZeroForcingNumber (genGrassmannGraph F n k S) ∧
      totalZeroForcingNumber (genGrassmannGraph F n k S) ≤
        connectedZeroForcingNumber (genGrassmannGraph F n k S) ∧
      connectedZeroForcingNumber (genGrassmannGraph F n k S) ≤
        qBinom (Fintype.card F) n k -
          (2 * k - 2 * S.max' hS_ne).choose (k - S.max' hS_ne)) ∧
      (S = Finset.range (S.max' hS_ne + 1) →
        (genGrassmannGraph F n k S).zeroForcingNumber =
          qBinom (Fintype.card F) n k -
            (2 * k - 2 * S.max' hS_ne).choose (k - S.max' hS_ne) ∧
        totalZeroForcingNumber (genGrassmannGraph F n k S) =
          qBinom (Fintype.card F) n k -
            (2 * k - 2 * S.max' hS_ne).choose (k - S.max' hS_ne) ∧
        connectedZeroForcingNumber (genGrassmannGraph F n k S) =
          qBinom (Fintype.card F) n k -
            (2 * k - 2 * S.max' hS_ne).choose (k - S.max' hS_ne)) := by
  classical
  let t := S.max' hS_ne
  have ht_lt : t < k - 1 := Finset.mem_range.mp (hS_sub (Finset.max'_mem S hS_ne))
  have htk : t + 2 ≤ k := by omega
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  let V := {W : Submodule F (Fin n → F) // Module.finrank F W = k}
  have : Finite V := Subtype.finite
  let : Fintype V := Fintype.ofFinite V
  let G := genGrassmannGraph F n k S
  have hB_zf : G.IsZeroForcingSet (blackSet F n k t) :=
    blackSet_isZeroForcingSet htk hS_ne rfl hn
  have hB_conn : (G.induce (blackSet F n k t)).Connected :=
    induce_blackSet_connected htk hS_ne rfl hn
  have hB_ne : (blackSet F n k t).Nonempty := blackSet_nonempty htk hn2
  have hB_card : (blackSet F n k t).ncard =
      qBinom (Fintype.card F) n k - (2 * k - 2 * t).choose (k - t) :=
    blackSet_ncard htk hn2
  have : Nonempty V := let ⟨v, _⟩ := hB_ne; ⟨v⟩
  have hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ :=
    genGrassmannGraph_deg_ge_two htk hS_ne rfl hn2
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦
    let ⟨w₁, _, _, hw₁, _⟩ := hdeg v; ⟨w₁, hw₁⟩
  have hG_conn : G.Connected :=
    connected_of_isZeroForcingSet_of_induce_connected hB_ne hB_zf hB_conn
  have hge2 : ∀ C : Set V, IsConnectedZeroForcingSet G C → 2 ≤ C.ncard := fun C hC ↦
    two_le_ncard_of_isZeroForcingSet_of_deg_ge_two hdeg C
      ((isConnectedZeroForcingSet_iff G C).mp hC).1
  have hZ_le_Zt : G.zeroForcingNumber ≤ totalZeroForcingNumber G :=
    zeroForcingNumber_le_totalZeroForcingNumber hnoiso
  have hZt_le_Zc : totalZeroForcingNumber G ≤ connectedZeroForcingNumber G :=
    totalZeroForcingNumber_le_connectedZeroForcingNumber hG_conn hge2
  have hZc_le : connectedZeroForcingNumber G ≤
      qBinom (Fintype.card F) n k - (2 * k - 2 * t).choose (k - t) :=
    hB_card ▸ connectedZeroForcingNumber_le_of_isConnectedZeroForcingSet
      ((isConnectedZeroForcingSet_iff G (blackSet F n k t)).mpr ⟨hB_zf, hB_conn⟩)
  refine ⟨⟨hZ_le_Zt, hZt_le_Zc, hZc_le⟩, fun hS_eq ↦ ?_⟩
  have hge := zeroForcing_genGrassmannGraph_ge (F := F) (n := n) (k := k) (t := t)
    (by omega) hn2
  have hS_eq' : S = Finset.range (t + 1) := hS_eq
  rw [← hS_eq'] at hge
  dsimp only [G, t] at hZ_le_Zt hZt_le_Zc hZc_le hge
  exact ⟨by omega, by omega, by omega⟩

end UpperBound

end Papers.arxiv_2302_07757
