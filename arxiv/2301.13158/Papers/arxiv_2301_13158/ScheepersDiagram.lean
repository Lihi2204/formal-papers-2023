module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13158.GroupableCovers
public import PaperLib.Topology.SelectionPrinciples.Covers
public import PaperLib.Topology.SelectionPrinciples.Basic
public import Mathlib.Tactic.TFAE
public import Mathlib.Topology.Compactness.Lindelof

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing

/-!
# The Scheepers Diagram Last Theorem and Groupable Covering Properties

Formalization of Section 3 (`\label{sec:Peng}`, *The Scheepers Diagram Last Theorem*) of Boaz
Tsaban, *"Selection principles and proofs from the Book"* (`arXiv:2301.13158`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Foundational $k$-cover and
groupable cover definitions and Lemmas 3.1 and 3.3 are imported from
`Papers.arxiv_2301_13158.GroupableCovers`.

## Main declarations

- `exists_finset_gamma_kGroupable`,
  `HasUnionFinSelection.hasFinSelection_gammaOpenCovers_omegaOpenCovers`: Theorem 3.2
  (`\label{thm:peng}`, Peng's Scheepers Diagram Last Theorem).
- `HasUnionFinSelection.hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers`,
  `HasFinSelection.hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers`,
  `HasFinSelection.hasUnionFinSelection_gammaOpenCovers_gammaOpenCovers`,
  `HasUnionFinSelection.hasUnionFinSelection_properOpenCovers_of_countable`,
  `HasFinSelection.hasUnionFinSelection_properOpenCovers_gammaOpenCovers`,
  `tfae_hurewicz_countable_gamma_omegaGroupable_largeGroupable`,
  `tfae_hurewicz_gamma_omegaGroupable_largeGroupable`: Theorem 3.4 and pairwise implications.
- `hasUnionFinSelection_properOpenCovers_gammaOpenCovers_nat`,
  `hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers_nat`,
  `hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers_nat`,
  `hasFinSelection_gammaOpenCovers_omegaOpenCovers_nat`,
  `not_hasUnionFinSelection_properOpenCovers_gammaOpenCovers_baire`,
  `not_hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers_baire`,
  `not_hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers_baire`: non-degenerate positive
  witnesses on $\mathbb{N}$ and negative witnesses on Baire space $\mathbb{N}^{\mathbb{N}}$.
-/

public section

open scoped Function

namespace Papers.arxiv_2301_13158

/-! ### Theorem 3.2 (`\label{thm:peng}`, Peng's Scheepers Diagram Last Theorem) -/

section PengTheorem

variable {X : Type*} [TopologicalSpace X]

private lemma gammaOpenCovers_subset_properOpenCovers :
    Topology.gammaOpenCovers X ⊆ Topology.properOpenCovers X :=
  (Topology.gammaOpenCovers_subset_omegaOpenCovers X).trans
    ((Topology.omegaOpenCovers_subset_largeOpenCovers X).trans
      (Topology.largeOpenCovers_subset_properOpenCovers X))

private lemma exists_disjoint_gamma_enums {𝒰 : ℕ → Set (Set X)}
    (h𝒰 : ∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) :
    ∃ U' : ℕ → ℕ → Set X,
      (∀ n m, U' n m ∈ 𝒰 n) ∧
      (∀ n x, ∀ᶠ m in Filter.atTop, x ∈ U' n m) ∧
      ∀ n₁ m₁ n₂ m₂, (n₁, m₁) ≠ (n₂, m₂) → U' n₁ m₁ ≠ U' n₂ m₂ := by
  classical
  choose E hE_inj hE_sub hE_evt using fun n ↦
    (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 n)).2.exists_injective_seq_eventually_mem
  have hstep : ∀ (p : ℕ) (prev : ∀ q, q < p → Set X),
      ∃ r : ℕ, (Nat.unpair p).2 ≤ r ∧
        E (Nat.unpair p).1 r ∉ Set.range (fun q : Fin p ↦ prev q.1 q.2) := by
    intro p prev
    let n := (Nat.unpair p).1
    let m := (Nat.unpair p).2
    let used : Set (Set X) := Set.range (fun q : Fin p ↦ prev q.1 q.2)
    have hpre_fin : {r : ℕ | E n r ∈ used}.Finite :=
      (Set.finite_range _).preimage (hE_inj n).injOn
    obtain ⟨r, hr_ge, hr_not⟩ := ((Set.Ici_infinite m).sdiff hpre_fin).nonempty
    exact ⟨r, hr_ge, hr_not⟩
  choose idx hidx_ge hidx_not using hstep
  let seq : ℕ → Set X := WellFounded.fix Nat.lt_wfRel.wf fun p prev ↦
    E (Nat.unpair p).1 (idx p prev)
  have hseq_eq : ∀ p, seq p = E (Nat.unpair p).1 (idx p fun q _ ↦ seq q) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _
  refine ⟨fun n m ↦ seq (Nat.pair n m), fun n m ↦ ?_, fun n x ↦ ?_, fun n₁ m₁ n₂ m₂ hne ↦ ?_⟩
  · dsimp only
    rw [hseq_eq]
    simpa [Nat.unpair_pair] using hE_sub n ⟨_, rfl⟩
  · obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hE_evt n x)
    refine Filter.eventually_atTop.mpr ⟨R, fun m hm ↦ ?_⟩
    dsimp only
    rw [hseq_eq]
    have hge : (Nat.unpair (Nat.pair n m)).2 ≤ idx (Nat.pair n m) fun q _ ↦ seq q :=
      hidx_ge (Nat.pair n m) _
    rw [Nat.unpair_pair] at hge ⊢
    exact hR _ (hm.trans hge)
  · let p₁ := Nat.pair n₁ m₁
    let p₂ := Nat.pair n₂ m₂
    have hp_ne : p₁ ≠ p₂ := fun hEq ↦ hne (Prod.ext_iff.mpr (Nat.pair_eq_pair.mp hEq))
    wlog hlt : p₁ < p₂ generalizing n₁ m₁ n₂ m₂ p₁ p₂
    · exact (this n₂ m₂ n₁ m₁ hne.symm hp_ne.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hp_ne.symm)).symm
    change seq p₁ ≠ seq p₂
    rw [hseq_eq p₂]
    intro hEq
    exact hidx_not p₂ (fun q _ ↦ seq q) ⟨⟨p₁, hlt⟩, hEq⟩

private lemma exists_hurewicz_dominating_seq
    (hHurGam : Topology.HasUnionFinSelection
      (Topology.gammaOpenCovers X) (Topology.gammaOpenCovers X))
    (W : ℕ → ℕ → Set X) (hW_open : ∀ n m, IsOpen (W n m))
    (hW_mono : ∀ n ⦃m₁ m₂⦄, m₁ ≤ m₂ → W n m₁ ⊆ W n m₂)
    (hW_evt : ∀ n x, ∀ᶠ m in Filter.atTop, x ∈ W n m) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ W n (g n) := by
  classical
  have hHurGam' : Topology.HasUnionFinSelection
      (Topology.gammaCoversIn {U : Set X | IsOpen U})
      (Topology.gammaCoversIn {U : Set X | IsOpen U}) := by
    rwa [← Topology.gammaOpenCovers_def]
  have hSeq := Topology.hasUnionFinSelection_gammaCoversIn_gamma_implies_eventually_mem
    (fun _ hU _ hV ↦ Set.mem_ofPred_eq.mpr
      ((Set.mem_ofPred_eq.mp hU).inter (Set.mem_ofPred_eq.mp hV))) hHurGam'
  let S : Set ℕ := {n : ℕ | ∀ m, W n m ≠ Set.univ}
  have hex_M : ∃ M : ℕ → ℕ, ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ W n (M n) := by
    by_cases hS : S.Finite
    · choose M₀ hM₀ using fun n : ℕ ↦
        show ∃ m, (∃ r, W n r = Set.univ) → W n m = Set.univ by
          by_cases h : ∃ r, W n r = Set.univ
          · obtain ⟨r, hr⟩ := h; exact ⟨r, fun _ ↦ hr⟩
          · exact ⟨0, fun h' ↦ (h h').elim⟩
      refine ⟨M₀, fun x ↦ ?_⟩
      obtain ⟨N₀, hN₀⟩ := hS.bddAbove
      refine Filter.eventually_atTop.mpr ⟨N₀ + 1, fun n hn ↦ ?_⟩
      have hnS : n ∉ S := fun hnS ↦ Nat.not_lt.mpr (hN₀ hnS) (Nat.lt_of_succ_le hn)
      simp only [S, Set.mem_ofPred_eq, not_forall, not_not] at hnS
      rw [hM₀ n hnS]
      exact Set.mem_univ x
    · have hS_inf : S.Infinite := hS
      let φ : ℕ → ℕ := Nat.nth (· ∈ S)
      have hφ_mono : StrictMono φ := Nat.nth_strictMono hS_inf
      have hφ_mem : ∀ r, φ r ∈ S := fun r ↦ Nat.nth_mem_of_infinite hS_inf r
      have hW_gam : ∀ r, Set.range (W (φ r)) ∈ Topology.gammaCoversIn {U : Set X | IsOpen U} := by
        intro r
        rw [← Topology.gammaOpenCovers_def]
        refine Topology.mem_gammaOpenCovers_iff.mpr
          ⟨by rintro _ ⟨m, rfl⟩; exact hW_open (φ r) m,
            Topology.isGammaCover_range_of_eventually_mem (hφ_mem r) (hW_evt (φ r))⟩
      obtain ⟨V, hV_sub, hV_evt⟩ := hSeq (fun r ↦ Set.range (W (φ r))) hW_gam
      have hV_not_univ : ∀ r, ⋃₀ V r ≠ Set.univ := by
        intro r huniv
        have hV_fin : (V r).Finite := (hV_sub r).2
        choose idx hidx using fun A : V r ↦ show ∃ m, W (φ r) m = A.1 from (hV_sub r).1 A.2
        let fIdx : hV_fin.toFinset → ℕ := fun A ↦ idx ⟨A.1, hV_fin.mem_toFinset.mp A.2⟩
        let M_r : ℕ := hV_fin.toFinset.attach.sup fIdx
        have hsub_M : ⋃₀ V r ⊆ W (φ r) M_r := by
          intro y hy
          obtain ⟨A, hA, hyA⟩ := Set.mem_sUnion.mp hy
          have hle : idx ⟨A, hA⟩ ≤ M_r :=
            Finset.le_sup (f := fIdx) (Finset.mem_attach _ ⟨A, hV_fin.mem_toFinset.mpr hA⟩)
          exact hW_mono (φ r) hle (hidx ⟨A, hA⟩ ▸ hyA)
        exact hφ_mem r M_r (Set.eq_univ_of_univ_subset (huniv ▸ hsub_M))
      have hV_all_evt : ∀ x : X, ∀ᶠ r in Filter.atTop, x ∈ ⋃₀ V r := by
        rcases hV_evt with hall | ⟨r, hr⟩
        · exact hall
        · exact (hV_not_univ r hr).elim
      choose M_sub hM_sub using fun r : ℕ ↦ show ∃ m, ⋃₀ V r ⊆ W (φ r) m by
        have hV_fin : (V r).Finite := (hV_sub r).2
        choose idx hidx using fun A : V r ↦ show ∃ m, W (φ r) m = A.1 from (hV_sub r).1 A.2
        let fIdx : hV_fin.toFinset → ℕ := fun A ↦ idx ⟨A.1, hV_fin.mem_toFinset.mp A.2⟩
        refine ⟨hV_fin.toFinset.attach.sup fIdx, ?_⟩
        intro y hy
        obtain ⟨A, hA, hyA⟩ := Set.mem_sUnion.mp hy
        have hle : idx ⟨A, hA⟩ ≤ hV_fin.toFinset.attach.sup fIdx :=
          Finset.le_sup (f := fIdx) (Finset.mem_attach _ ⟨A, hV_fin.mem_toFinset.mpr hA⟩)
        exact hW_mono (φ r) hle (hidx ⟨A, hA⟩ ▸ hyA)
      choose M_out hM_out using fun n : ℕ ↦
        show ∃ m, (∃ r, W n r = Set.univ) → W n m = Set.univ by
          by_cases h : ∃ r, W n r = Set.univ
          · obtain ⟨r, hr⟩ := h; exact ⟨r, fun _ ↦ hr⟩
          · exact ⟨0, fun h' ↦ (h h').elim⟩
      let M : ℕ → ℕ := fun n ↦
        if hn : n ∈ S then M_sub (Nat.count (· ∈ S) n) else M_out n
      refine ⟨M, fun x ↦ ?_⟩
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hV_all_evt x)
      refine Filter.eventually_atTop.mpr ⟨φ R, fun n hn ↦ ?_⟩
      dsimp only [M]
      split_ifs with hnS
      · have hcount_eq : φ (Nat.count (· ∈ S) n) = n := Nat.nth_count hnS
        have hR_le : R ≤ Nat.count (· ∈ S) n :=
          hφ_mono.le_iff_le.mp (hcount_eq.symm ▸ hn)
        have hxW := hM_sub (Nat.count (· ∈ S) n) (hR _ hR_le)
        rwa [hcount_eq] at hxW
      · have hex_u : ∃ r, W n r = Set.univ := by
          simpa only [S, Set.mem_ofPred_eq, not_forall, not_not] using hnS
        rw [hM_out n hex_u]
        exact Set.mem_univ x
  obtain ⟨M, hM⟩ := hex_M
  let g : ℕ → ℕ := Nat.rec (M 0) fun n prev ↦ max (prev + 1) (M (n + 1))
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [g]
    exact lt_of_lt_of_le (Nat.lt_succ_self (g n)) (le_max_left _ _)
  have hM_le : ∀ n, M n ≤ g n
    | 0 => le_rfl
    | n + 1 => le_max_right _ _
  exact ⟨g, hg_mono, fun x ↦ (hM x).mono fun n hx ↦ hW_mono n (hM_le n) hx⟩

private lemma exists_finset_gamma_kGroupable_succ
    (hHurGam : Topology.HasUnionFinSelection
      (Topology.gammaOpenCovers X) (Topology.gammaOpenCovers X))
    (k : ℕ) (𝒰 : ℕ → Set (Set X)) (h𝒰 : ∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) :
    ∃ ℱ : ℕ → Finset (Set X),
      (∀ n, (ℱ n : Set (Set X)) ⊆ 𝒰 n) ∧
      Pairwise (Disjoint on ℱ) ∧
      (⋃ n, (ℱ n : Set (Set X))) ∈ kGroupableOpenCovers (k + 1) X := by
  classical
  have hInfX : Infinite X := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact (Topology.isGammaCover_iff.mp
      (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 0)).2).2.1 (Set.toFinite (𝒰 0))
  obtain ⟨U', hU'_mem, hU'_evt, hU'_disj⟩ := exists_disjoint_gamma_enums h𝒰
  let U : ℕ → ℕ → Set X := fun n m ↦ ⋂ j ∈ Finset.Iic n, U' j m
  have hU_sub_U' : ∀ n m, U n m ⊆ U' n m := fun n m ↦
    Set.biInter_subset_of_mem (Finset.mem_Iic.mpr le_rfl)
  have hU_anti : ∀ ⦃n₁ n₂ : ℕ⦄ (m : ℕ), n₁ ≤ n₂ → U n₂ m ⊆ U n₁ m := fun _ _ m hn ↦
    Set.biInter_mono (Finset.Iic_subset_Iic.mpr hn) fun _ _ ↦ Set.Subset.rfl
  have hU_open : ∀ n m, IsOpen (U n m) := fun n m ↦
    isOpen_biInter_finset fun j _ ↦
      (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 j)).1 (U' j m) (hU'_mem j m)
  have hU_evt : ∀ n x, ∀ᶠ m in Filter.atTop, x ∈ U n m := by
    intro n x
    refine ((Filter.eventually_all_finset (Finset.Iic n)).mpr fun j _ ↦ hU'_evt j x).mono ?_
    intro m hm
    exact Set.mem_iInter₂.mpr hm
  let V : (ℕ → ℕ) → ℕ → ℕ → Set X := fun f n i ↦ ⋂ m ∈ Finset.Icc i (f i), U n m
  let W : (ℕ → ℕ) → ℕ → ℕ → Set X := fun f n m ↦
    ⋃ i ∈ (Finset.Icc n m).filter (fun i ↦ f i ≤ m), V f n i
  have hstep : ∀ f : ℕ → ℕ, StrictMono f →
      ∃ f' : ℕ → ℕ, StrictMono f' ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ W f n (f' n) := by
    intro f hf
    refine exists_hurewicz_dominating_seq hHurGam (W f) ?_ ?_ ?_
    · intro n m
      refine isOpen_biUnion fun i _ ↦ isOpen_biInter_finset fun r _ ↦ hU_open n r
    · intro n m₁ m₂ hm
      refine Set.biUnion_mono (fun i hi ↦ ?_) (fun _ _ ↦ Set.Subset.rfl)
      obtain ⟨hiIcc, hfim₁⟩ := Finset.mem_filter.mp hi
      obtain ⟨hni, him₁⟩ := Finset.mem_Icc.mp hiIcc
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hni, him₁.trans hm⟩, hfim₁.trans hm⟩
    · intro n x
      obtain ⟨N_x, hN_x⟩ := Filter.eventually_atTop.mp (hU_evt n x)
      let i₀ := max n N_x
      refine Filter.eventually_atTop.mpr ⟨f i₀, fun m hm ↦ ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨i₀, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_max_left n N_x, (hf.id_le i₀).trans hm⟩, hm⟩
      · refine Set.mem_iInter₂.mpr fun r hr ↦ hN_x r ?_
        exact (le_max_right n N_x).trans (Finset.mem_Icc.mp hr).1
  choose nextF hnextF_mono hnextF_evt using hstep
  let G : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec ⟨id, strictMono_id⟩ fun _ p ↦ ⟨nextF p.1 p.2, hnextF_mono p.1 p.2⟩
  let g : ℕ → ℕ → ℕ := fun l ↦ (G l).1
  have hg_mono : ∀ l, StrictMono (g l) := fun l ↦ (G l).2
  have hg_evt : ∀ l x, ∀ᶠ n in Filter.atTop, x ∈ W (g l) n (g (l + 1) n) :=
    fun l x ↦ hnextF_evt (g l) (hg_mono l) x
  let ℱ : ℕ → Finset (Set X) := fun n ↦ (Finset.Iic (g (k + 1) n)).image (U' n)
  have hℱ_sub : ∀ n, (ℱ n : Set (Set X)) ⊆ 𝒰 n := by
    intro n S hS
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
    exact hm ▸ hU'_mem n m
  have hℱ_disj : Pairwise (Disjoint on ℱ) := by
    intro a b hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSa hSb
    obtain ⟨ma, _, hma⟩ := Finset.mem_image.mp hSa
    obtain ⟨mb, _, hmb⟩ := Finset.mem_image.mp hSb
    exact hU'_disj b mb a ma (fun hpair ↦ hab (Prod.mk.inj hpair).1.symm) (hmb.trans hma.symm)
  have hcov_k : ∀ A : Finset X, A.card = k + 1 →
      ∀ᶠ n₀ in Filter.atTop, ∃ S ∈ ℱ n₀, (A : Set X) ⊆ S := by
    intro A hA
    let e : Fin (k + 1) ≃ A := (A.equivFin.trans (finCongr hA)).symm
    let x : Fin (k + 1) → X := fun j ↦ (e j : X)
    have hall_evt : ∀ᶠ n in Filter.atTop,
        ∀ j : Fin (k + 1), x j ∈ W (g j.1) n (g (j.1 + 1) n) :=
      Filter.eventually_all.mpr fun j ↦ hg_evt j.1 (x j)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall_evt
    refine Filter.eventually_atTop.mpr ⟨N, fun n₀ hn₀ ↦ ?_⟩
    have hback : ∀ r ≤ k + 1, ∃ m : ℕ,
        n₀ ≤ m ∧
        g (k + 1 - r) m ≤ g (k + 1) n₀ ∧
        ∀ j : Fin (k + 1), k + 1 - r ≤ j.1 →
          ∀ s ∈ Finset.Icc m (g (k + 1 - r) m), x j ∈ U n₀ s := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨n₀, le_rfl, le_rfl, fun j hj _ _ ↦ ?_⟩
        omega
      | succ r ih =>
        intro hr
        obtain ⟨m, hm_ge, hm_le, hm_mem⟩ := ih (Nat.le_of_succ_le hr)
        let l := k + 1 - (r + 1)
        have hl_lt : l < k + 1 := by omega
        have hl_succ : l + 1 = k + 1 - r := by omega
        let j₀ : Fin (k + 1) := ⟨l, hl_lt⟩
        have hxj₀ : x j₀ ∈ W (g l) m (g (l + 1) m) := hN m (hn₀.trans hm_ge) j₀
        obtain ⟨i, hi_filt, hi_V⟩ := Set.mem_iUnion₂.mp hxj₀
        obtain ⟨hiIcc, hgli⟩ := Finset.mem_filter.mp hi_filt
        obtain ⟨hmi, _⟩ := Finset.mem_Icc.mp hiIcc
        refine ⟨i, hm_ge.trans hmi, ?_, fun j hj s hs ↦ ?_⟩
        · calc
            g (k + 1 - (r + 1)) i = g l i := rfl
            _ ≤ g (l + 1) m := hgli
            _ = g (k + 1 - r) m := by rw [hl_succ]
            _ ≤ g (k + 1) n₀ := hm_le
        · have hs_prev : s ∈ Finset.Icc m (g (k + 1 - r) m) := by
            rw [Finset.mem_Icc] at hs ⊢
            refine ⟨hmi.trans hs.1, hs.2.trans ?_⟩
            calc
              g (k + 1 - (r + 1)) i = g l i := rfl
              _ ≤ g (l + 1) m := hgli
              _ = g (k + 1 - r) m := by rw [hl_succ]
          by_cases hjl : j.1 = l
          · have hjj₀ : j = j₀ := Fin.ext hjl
            rw [hjj₀]
            exact hU_anti s hm_ge (Set.mem_iInter₂.mp hi_V s hs)
          · have hj_prev : k + 1 - r ≤ j.1 := by omega
            exact hm_mem j hj_prev s hs_prev
    obtain ⟨m, _, hm_le, hm_mem⟩ := hback (k + 1) le_rfl
    have hsub0 : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
    rw [hsub0] at hm_le hm_mem
    have hm_le' : m ≤ g (k + 1) n₀ := by simpa [g, G] using hm_le
    have hm_self : m ∈ Finset.Icc m (g 0 m) := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    refine ⟨U' n₀ m, Finset.mem_image.mpr ⟨m, Finset.mem_Iic.mpr hm_le', rfl⟩, fun y hy ↦ ?_⟩
    let j := e.symm ⟨y, hy⟩
    have hy_eq : x j = y := by simp [x, j]
    rw [← hy_eq]
    exact hU_sub_U' n₀ m (hm_mem j (Nat.zero_le _) m hm_self)
  have hopen : ∀ S ∈ ⋃ n, (ℱ n : Set (Set X)), IsOpen S := by
    intro S hS
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hS
    exact (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 n)).1 S (hℱ_sub n hn)
  have huniv_not : Set.univ ∉ ⋃ n, (ℱ n : Set (Set X)) := by
    intro huniv
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp huniv
    exact (Topology.isProperCover_iff.mp
      (Topology.isGammaCover_iff.mp
        (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 n)).2).1).2 (hℱ_sub n hn)
  have hcov_all : ⋃₀ (⋃ n, (ℱ n : Set (Set X))) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    obtain ⟨A, hA_sub, hA_card⟩ :=
      (Set.infinite_univ.sdiff (Set.finite_singleton y)).exists_subset_card_eq k
    let B : Finset X := insert y A
    have hy_not_A : y ∉ A := fun hyA ↦ (hA_sub hyA).2 rfl
    have hB_card : B.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hy_not_A, hA_card]
    obtain ⟨n₀, S, hS, hBS⟩ := (hcov_k B hB_card).exists
    exact Set.mem_sUnion.mpr
      ⟨S, Set.mem_iUnion.mpr ⟨n₀, hS⟩, hBS (Finset.mem_coe.mpr (Finset.mem_insert_self y A))⟩
  have hℱ_ne : ∀ n, (ℱ n).Nonempty := fun n ↦
    ⟨U' n 0, Finset.mem_image.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _), rfl⟩⟩
  exact ⟨ℱ, hℱ_sub, hℱ_disj, mem_kGroupableOpenCovers_iff.mpr ⟨hopen,
    isKGroupableCover_iff.mpr ⟨Topology.isProperCover_iff.mpr ⟨hcov_all, huniv_not⟩,
      ℱ, hℱ_ne, hℱ_disj, rfl, hcov_k⟩⟩⟩

private lemma exists_finset_gamma_kGroupable_of_gamma
    (hHurGam : Topology.HasUnionFinSelection
      (Topology.gammaOpenCovers X) (Topology.gammaOpenCovers X))
    (k : ℕ) (𝒰 : ℕ → Set (Set X)) (h𝒰 : ∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) :
    ∃ ℱ : ℕ → Finset (Set X),
      (∀ n, (ℱ n : Set (Set X)) ⊆ 𝒰 n) ∧
      Pairwise (Disjoint on ℱ) ∧
      (⋃ n, (ℱ n : Set (Set X))) ∈ kGroupableOpenCovers k X := by
  cases k with
  | zero =>
    obtain ⟨ℱ, hsub, hdisj, h1⟩ := exists_finset_gamma_kGroupable_succ hHurGam 0 𝒰 h𝒰
    have h1' := mem_kGroupableOpenCovers_iff.mp h1
    exact ⟨ℱ, hsub, hdisj, mem_kGroupableOpenCovers_iff.mpr ⟨h1'.1, h1'.2.zero_of_one⟩⟩
  | succ k =>
    exact exists_finset_gamma_kGroupable_succ hHurGam k 𝒰 h𝒰

/-- Constructive finite-subset witness for Peng's theorem: under Hurewicz's property
$U_{\mathrm{fin}}(\mathcal{O}(X), \Gamma(X))$, every sequence in $\Gamma(X)$ admits pairwise
disjoint finite subsets whose union is an open $k$-groupable cover of $X$. -/
theorem exists_finset_gamma_kGroupable
    (hHur : Topology.HasUnionFinSelection
      (Topology.properOpenCovers X) (Topology.gammaOpenCovers X))
    (k : ℕ) (𝒰 : ℕ → Set (Set X)) (h𝒰 : ∀ n, 𝒰 n ∈ Topology.gammaOpenCovers X) :
    ∃ ℱ : ℕ → Finset (Set X),
      (∀ n, (ℱ n : Set (Set X)) ⊆ 𝒰 n) ∧
      Pairwise (Disjoint on ℱ) ∧
      (⋃ n, (ℱ n : Set (Set X))) ∈ kGroupableOpenCovers k X :=
  exists_finset_gamma_kGroupable_of_gamma
    (hHur.mono gammaOpenCovers_subset_properOpenCovers Set.Subset.rfl) k 𝒰 h𝒰

/-- **Theorem 3.2 (`\label{thm:peng}`, Peng's Scheepers Diagram Last Theorem)**:
Hurewicz's property $U_{\mathrm{fin}}(\mathcal{O}(X), \Gamma(X))$ implies
$S_{\mathrm{fin}}(\Gamma(X), \Omega(X))$. -/
theorem HasUnionFinSelection.hasFinSelection_gammaOpenCovers_omegaOpenCovers
    (hHur : Topology.HasUnionFinSelection
      (Topology.properOpenCovers X) (Topology.gammaOpenCovers X)) :
    Topology.HasFinSelection (Topology.gammaOpenCovers X) (Topology.omegaOpenCovers X) := by
  refine hasFinSelection_omegaOpenCovers_iff_forall_kOpenCovers.mpr fun k ↦ ?_
  refine Topology.hasFinSelection_iff.mpr fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨ℱ, hsub, _, hkg⟩ := exists_finset_gamma_kGroupable hHur k 𝒰 h𝒰
  exact ⟨fun n ↦ (ℱ n : Set (Set X)), fun n ↦ ⟨hsub n, (ℱ n).finite_toSet⟩,
    kGroupableOpenCovers_subset_kOpenCovers k X hkg⟩

end PengTheorem

/-! ### Theorem 3.4: Groupable characterizations of Hurewicz's property -/

section Theorem34

variable {X : Type*} [TopologicalSpace X]

/-- **Theorem 3.4, $(1) \Rightarrow (2)$**:
Hurewicz's property $U_{\mathrm{fin}}(\mathcal{O}(X), \Gamma(X))$ implies
$S_{\mathrm{fin}}(\Gamma(X), \Omega^{\mathrm{gp}}(X))$. -/
theorem HasUnionFinSelection.hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers
    (hHur : Topology.HasUnionFinSelection
      (Topology.properOpenCovers X) (Topology.gammaOpenCovers X)) :
    Topology.HasFinSelection (Topology.gammaOpenCovers X) (omegaGroupableOpenCovers X) := by
  refine hasFinSelection_omegaGroupableOpenCovers_iff_forall_kGroupableOpenCovers.mpr fun k ↦ ?_
  refine Topology.hasFinSelection_iff.mpr fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨ℱ, hsub, _, hkg⟩ := exists_finset_gamma_kGroupable hHur k 𝒰 h𝒰
  exact ⟨fun n ↦ (ℱ n : Set (Set X)), fun n ↦ ⟨hsub n, (ℱ n).finite_toSet⟩, hkg⟩

/-- **Theorem 3.4, $(2) \Rightarrow (3)$**:
$S_{\mathrm{fin}}(\Gamma(X), \Omega^{\mathrm{gp}}(X))$ implies
$S_{\mathrm{fin}}(\Gamma(X), \Lambda^{\mathrm{gp}}(X))$. -/
theorem HasFinSelection.hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers
    (h : Topology.HasFinSelection (Topology.gammaOpenCovers X) (omegaGroupableOpenCovers X)) :
    Topology.HasFinSelection (Topology.gammaOpenCovers X) (largeGroupableOpenCovers X) :=
  h.mono Set.Subset.rfl (omegaGroupableOpenCovers_subset_largeGroupableOpenCovers X)

/-- **Theorem 3.4, $(3) \Rightarrow U_{\mathrm{fin}}(\Gamma(X), \Gamma(X))$**:
$S_{\mathrm{fin}}(\Gamma(X), \Lambda^{\mathrm{gp}}(X))$ implies
$U_{\mathrm{fin}}(\Gamma(X), \Gamma(X))$ on every topological space $X$. -/
theorem HasFinSelection.hasUnionFinSelection_gammaOpenCovers_gammaOpenCovers
    (h : Topology.HasFinSelection (Topology.gammaOpenCovers X) (largeGroupableOpenCovers X)) :
    Topology.HasUnionFinSelection (Topology.gammaOpenCovers X) (Topology.gammaOpenCovers X) := by
  classical
  have hOpenInter : ∀ U ∈ ({U : Set X | IsOpen U} : Set (Set X)),
      ∀ V ∈ ({U : Set X | IsOpen U} : Set (Set X)), U ∩ V ∈ {U : Set X | IsOpen U} :=
    fun _ hU _ hV ↦ hU.inter hV
  have hOpenUnion : ∀ U ∈ ({U : Set X | IsOpen U} : Set (Set X)),
      ∀ V ∈ ({U : Set X | IsOpen U} : Set (Set X)), U ∪ V ∈ {U : Set X | IsOpen U} :=
    fun _ hU _ hV ↦ hU.union hV
  rw [Topology.gammaOpenCovers_def]
  refine (Topology.hasUnionFinSelection_gammaCoversIn_gamma_iff_eventually_mem
    hOpenInter hOpenUnion).mpr fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨𝒲, h𝒲_mem, _, h𝒲_ref⟩ := Topology.exists_refining_seq_gammaCoversIn hOpenInter h𝒰
  have h𝒲_gam : ∀ n, 𝒲 n ∈ Topology.gammaOpenCovers X := fun n ↦ by
    rw [Topology.gammaOpenCovers_def]
    exact (Topology.mem_countableSubfamilies_iff.mp (h𝒲_mem n)).1
  obtain ⟨𝒱, h𝒱_sub, h𝒱_lg⟩ := Topology.hasFinSelection_iff.mp h 𝒲 h𝒲_gam
  obtain ⟨_, P, _, hP_disj, hP_un, hP_cov⟩ :=
    isLargeGroupableCover_iff.mp (mem_largeGroupableOpenCovers_iff.mp h𝒱_lg).2
  have hstep : ∀ (n : ℕ) (prev : ∀ m, m < n → ℕ),
      ∃ k : ℕ, (∀ m (hm : m < n), prev m hm < k) ∧
        (P k : Set (Set X)) ⊆ ⋃ m ≥ n, 𝒲 m := by
    intro n prev
    let badV : Set (Set X) := ⋃ m < n, 𝒱 m
    have hbadV_fin : badV.Finite :=
      (Set.finite_lt_nat n).biUnion fun m _ ↦ (h𝒱_sub m).2
    have huniq : ∀ U ∈ badV, ∀ k₁ k₂ : ℕ, U ∈ P k₁ → U ∈ P k₂ → k₁ = k₂ := by
      intro U _ k₁ k₂ h₁ h₂
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj hne) h₁ h₂
    have hbadK_fin : {k : ℕ | ∃ U ∈ badV, U ∈ P k}.Finite := by
      refine (hbadV_fin.biUnion (t := fun U ↦ {k : ℕ | U ∈ P k}) fun U hU ↦ ?_).subset ?_
      · exact Set.Subsingleton.finite fun k₁ h₁ k₂ h₂ ↦ huniq U hU k₁ k₂ h₁ h₂
      · rintro k ⟨U, hUV, hUP⟩
        exact Set.mem_biUnion hUV hUP
    let boundPrev : ℕ :=
      ((Finset.range n).attach.image fun m ↦ prev m.1 (Finset.mem_range.mp m.2)).sup id
    let k := max (boundPrev + 1) (hbadK_fin.toFinset.sup id + 1)
    refine ⟨k, fun m hm ↦ ?_, fun U hU ↦ ?_⟩
    · have hle : prev m hm ≤ boundPrev := Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨⟨m, Finset.mem_range.mpr hm⟩, Finset.mem_attach _ _, rfl⟩)
      omega
    · have hU_un : U ∈ ⋃ r, (P r : Set (Set X)) := Set.mem_iUnion.mpr ⟨k, hU⟩
      rw [hP_un] at hU_un
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hU_un
      have hm_ge : n ≤ m := by
        by_contra hlt
        have hbadU : U ∈ badV := Set.mem_iUnion₂.mpr ⟨m, Nat.lt_of_not_ge hlt, hm⟩
        have hk_mem : k ∈ hbadK_fin.toFinset := hbadK_fin.mem_toFinset.mpr ⟨U, hbadU, hU⟩
        have hle : k ≤ hbadK_fin.toFinset.sup id := Finset.le_sup (f := id) hk_mem
        omega
      exact Set.mem_iUnion₂.mpr ⟨m, hm_ge, (h𝒱_sub m).1 hm⟩
  choose stepFn hstep_gt hstep_sub using hstep
  let idx : ℕ → ℕ := WellFounded.fix Nat.lt_wfRel.wf stepFn
  have hidx_eq : ∀ n, idx n = stepFn n (fun m _ ↦ idx m) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf stepFn
  have hidx_mono : StrictMono idx := by
    intro a b hab
    rw [hidx_eq b]
    exact hstep_gt b (fun m _ ↦ idx m) a hab
  have hidx_sub : ∀ n, (P (idx n) : Set (Set X)) ⊆ ⋃ m ≥ n, 𝒲 m := fun n ↦ by
    rw [hidx_eq n]
    exact hstep_sub n (fun m _ ↦ idx m)
  choose liftO hliftO_mem hliftO_sub using fun (n : ℕ) (U : P (idx n)) ↦
    show ∃ O ∈ 𝒰 n, U.1 ⊆ O by
      obtain ⟨m, hm_ge, hm_mem⟩ := Set.mem_iUnion₂.mp (hidx_sub n U.2)
      exact (Topology.isRefinement_iff.mp (h𝒲_ref hm_ge)) U.1 hm_mem
  let ℱ : ℕ → Set (Set X) := fun n ↦ ↑((P (idx n)).attach.image fun U ↦ liftO n U)
  refine ⟨ℱ, fun n ↦ ⟨?_, ((P (idx n)).attach.image _).finite_toSet⟩, Or.inl fun x ↦ ?_⟩
  · intro S hS
    obtain ⟨U, _, hU⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
    exact hU ▸ hliftO_mem n U
  · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hP_cov x)
    refine Filter.eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩
    obtain ⟨U, hUP, hxU⟩ := Set.mem_sUnion.mp (hK (idx n) (hn.trans (hidx_mono.id_le n)))
    refine Set.mem_sUnion.mpr ⟨liftO n ⟨U, hUP⟩, ?_, hliftO_sub n ⟨U, hUP⟩ hxU⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨⟨U, hUP⟩, Finset.mem_attach _ _, rfl⟩)

/-- In a Lindelöf space $X$, Hurewicz's property on countable proper open covers lifts to all
proper open covers. -/
theorem HasUnionFinSelection.hasUnionFinSelection_properOpenCovers_of_countable
    [LindelofSpace X] {Ψ : Set (Set (Set X))}
    (h : Topology.HasUnionFinSelection
      (Topology.countableSubfamilies (Topology.properOpenCovers X)) Ψ) :
    Topology.HasUnionFinSelection (Topology.properOpenCovers X) Ψ := by
  refine Topology.hasUnionFinSelection_iff.mpr fun 𝒰 h𝒰 ↦ ?_
  choose 𝒱 h𝒱_sub h𝒱_cnt h𝒱_cov using fun n : ℕ ↦
    show ∃ 𝒱, 𝒱 ⊆ 𝒰 n ∧ 𝒱.Countable ∧ 𝒱 ∈ Topology.properOpenCovers X by
      have hUn := Topology.mem_properOpenCovers_iff.mp (h𝒰 n)
      have hpUn := Topology.isProperCover_iff.mp hUn.2
      obtain ⟨𝒱, hsub, hcnt, hcov⟩ := LindelofSpace.isLindelof_univ.elim_countable_subcover_image
        hUn.1 (by rw [← Set.sUnion_eq_biUnion, hpUn.1])
      refine ⟨𝒱, hsub, hcnt, Topology.mem_properOpenCovers_iff.mpr ⟨fun U hU ↦ hUn.1 U (hsub hU),
        Topology.isProperCover_iff.mpr
          ⟨Set.eq_univ_of_univ_subset (Set.sUnion_eq_biUnion ▸ hcov),
            fun huniv ↦ hpUn.2 (hsub huniv)⟩⟩⟩
  obtain ⟨V, hV, hres⟩ := Topology.hasUnionFinSelection_iff.mp h 𝒱 fun n ↦
    Topology.mem_countableSubfamilies_iff.mpr ⟨h𝒱_cov n, h𝒱_cnt n⟩
  exact ⟨V, fun n ↦ ⟨(hV n).1.trans (h𝒱_sub n), (hV n).2⟩, hres⟩

/-- **Theorem 3.4, $(3) \Rightarrow (1)$** (for Lindelöf spaces $X$):
$S_{\mathrm{fin}}(\Gamma(X), \Lambda^{\mathrm{gp}}(X))$ implies
$U_{\mathrm{fin}}(\mathcal{O}(X), \Gamma(X))$. -/
theorem HasFinSelection.hasUnionFinSelection_properOpenCovers_gammaOpenCovers
    [LindelofSpace X]
    (h : Topology.HasFinSelection (Topology.gammaOpenCovers X) (largeGroupableOpenCovers X)) :
    Topology.HasUnionFinSelection (Topology.properOpenCovers X) (Topology.gammaOpenCovers X) := by
  have hOpenUnion : ∀ U ∈ ({U : Set X | IsOpen U} : Set (Set X)),
      ∀ V ∈ ({U : Set X | IsOpen U} : Set (Set X)), U ∪ V ∈ {U : Set X | IsOpen U} :=
    fun _ hU _ hV ↦ hU.union hV
  have hcnt : Topology.HasUnionFinSelection
      (Topology.countableSubfamilies (Topology.properOpenCovers X))
      (Topology.gammaOpenCovers X) := by
    rw [Topology.properOpenCovers_def, Topology.gammaOpenCovers_def]
    exact (Topology.hasUnionFinSelection_countable_properCoversIn_iff_gammaCoversIn
      hOpenUnion (Topology.gammaCoversIn {U : Set X | IsOpen U})).mpr
      (by
        rw [← Topology.gammaOpenCovers_def]
        exact HasFinSelection.hasUnionFinSelection_gammaOpenCovers_gammaOpenCovers h)
  exact HasUnionFinSelection.hasUnionFinSelection_properOpenCovers_of_countable hcnt

/-- **Theorem 3.4 (countable-cover TFAE on arbitrary spaces)**:
$U_{\mathrm{fin}}(\mathcal{O}_{\mathrm{cnt}}(X), \Gamma(X))$,
$S_{\mathrm{fin}}(\Gamma(X), \Omega^{\mathrm{gp}}(X))$, and
$S_{\mathrm{fin}}(\Gamma(X), \Lambda^{\mathrm{gp}}(X))$ are equivalent. -/
theorem tfae_hurewicz_countable_gamma_omegaGroupable_largeGroupable :
    List.TFAE [
      Topology.HasUnionFinSelection
        (Topology.countableSubfamilies (Topology.properOpenCovers X))
        (Topology.gammaOpenCovers X),
      Topology.HasFinSelection (Topology.gammaOpenCovers X) (omegaGroupableOpenCovers X),
      Topology.HasFinSelection (Topology.gammaOpenCovers X) (largeGroupableOpenCovers X)
    ] := by
  have hOpenUnion : ∀ U ∈ ({U : Set X | IsOpen U} : Set (Set X)),
      ∀ V ∈ ({U : Set X | IsOpen U} : Set (Set X)), U ∪ V ∈ {U : Set X | IsOpen U} :=
    fun _ hU _ hV ↦ hU.union hV
  tfae_have 1 → 2 := fun h ↦ by
    have hHurGam : Topology.HasUnionFinSelection
        (Topology.gammaOpenCovers X) (Topology.gammaOpenCovers X) := by
      rw [Topology.gammaOpenCovers_def]
      refine (Topology.hasUnionFinSelection_countable_properCoversIn_iff_gammaCoversIn
        hOpenUnion (Topology.gammaCoversIn {U : Set X | IsOpen U})).mp ?_
      rwa [← Topology.properOpenCovers_def, ← Topology.gammaOpenCovers_def]
    refine hasFinSelection_omegaGroupableOpenCovers_iff_forall_kGroupableOpenCovers.mpr fun k ↦ ?_
    refine Topology.hasFinSelection_iff.mpr fun 𝒰 h𝒰 ↦ ?_
    obtain ⟨ℱ, hsub, _, hkg⟩ := exists_finset_gamma_kGroupable_of_gamma hHurGam k 𝒰 h𝒰
    exact ⟨fun n ↦ (ℱ n : Set (Set X)), fun n ↦ ⟨hsub n, (ℱ n).finite_toSet⟩, hkg⟩
  tfae_have 2 → 3 := HasFinSelection.hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers
  tfae_have 3 → 1 := fun h ↦ by
    rw [Topology.properOpenCovers_def, Topology.gammaOpenCovers_def]
    refine (Topology.hasUnionFinSelection_countable_properCoversIn_iff_gammaCoversIn
      hOpenUnion (Topology.gammaCoversIn {U : Set X | IsOpen U})).mpr ?_
    rw [← Topology.gammaOpenCovers_def]
    exact HasFinSelection.hasUnionFinSelection_gammaOpenCovers_gammaOpenCovers h
  tfae_finish

/-- **Theorem 3.4**: For every Lindelöf topological space $X$, the following are equivalent:
1. $U_{\mathrm{fin}}(\mathcal{O}(X), \Gamma(X))$ (Hurewicz's property),
2. $S_{\mathrm{fin}}(\Gamma(X), \Omega^{\mathrm{gp}}(X))$,
3. $S_{\mathrm{fin}}(\Gamma(X), \Lambda^{\mathrm{gp}}(X))$. -/
theorem tfae_hurewicz_gamma_omegaGroupable_largeGroupable [LindelofSpace X] :
    List.TFAE [
      Topology.HasUnionFinSelection (Topology.properOpenCovers X) (Topology.gammaOpenCovers X),
      Topology.HasFinSelection (Topology.gammaOpenCovers X) (omegaGroupableOpenCovers X),
      Topology.HasFinSelection (Topology.gammaOpenCovers X) (largeGroupableOpenCovers X)
    ] := by
  tfae_have 1 → 2 :=
    HasUnionFinSelection.hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers
  tfae_have 2 → 3 :=
    HasFinSelection.hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers
  tfae_have 3 → 1 :=
    HasFinSelection.hasUnionFinSelection_properOpenCovers_gammaOpenCovers
  tfae_finish

end Theorem34

/-! ### Non-degenerate positive ($\mathbb{N}$) and negative ($\mathbb{N}^{\mathbb{N}}$) witnesses -/

section Witnesses

/-- Non-degenerate positive witness on $\mathbb{N}$: the discrete space $\mathbb{N}$ has
Hurewicz's property $U_{\mathrm{fin}}(\mathcal{O}(\mathbb{N}), \Gamma(\mathbb{N}))$. -/
theorem hasUnionFinSelection_properOpenCovers_gammaOpenCovers_nat :
    Topology.HasUnionFinSelection
      (Topology.properOpenCovers ℕ) (Topology.gammaOpenCovers ℕ) := by
  classical
  refine Topology.hasUnionFinSelection_iff.mpr fun 𝒰 h𝒰 ↦ ?_
  choose cov hcov_mem hcov_in using fun n k ↦
    (Topology.mem_properOpenCovers_iff.mp (h𝒰 n)).2.exists_mem k
  let V : ℕ → Set (Set ℕ) := fun n ↦ ↑((Finset.Iic n).image (cov n))
  have hV_sub : ∀ n, V n ⊆ 𝒰 n := by
    intro n U hU
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    exact hcov_mem n k
  refine ⟨V, fun n ↦ ⟨hV_sub n, ((Finset.Iic n).image (cov n)).finite_toSet⟩, ?_⟩
  by_cases hex : ∃ n, ⋃₀ V n = Set.univ
  · exact Or.inr hex
  · push Not at hex
    refine Or.inl (Topology.mem_gammaOpenCovers_iff.mpr ⟨?_,
      Topology.isGammaCover_range_of_eventually_mem hex fun x ↦
        Filter.eventually_atTop.mpr ⟨x, fun n hn ↦ Set.mem_sUnion.mpr ⟨cov n x,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_Iic.mpr hn, rfl⟩),
          hcov_in n x⟩⟩⟩)
    rintro _ ⟨n, rfl⟩
    exact isOpen_sUnion fun U hU ↦
      (Topology.mem_properOpenCovers_iff.mp (h𝒰 n)).1 U (hV_sub n hU)

/-- Non-degenerate positive witness on $\mathbb{N}$:
$S_{\mathrm{fin}}(\Gamma(\mathbb{N}), \Omega^{\mathrm{gp}}(\mathbb{N}))$ holds. -/
theorem hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers_nat :
    Topology.HasFinSelection (Topology.gammaOpenCovers ℕ) (omegaGroupableOpenCovers ℕ) :=
  HasUnionFinSelection.hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers
    hasUnionFinSelection_properOpenCovers_gammaOpenCovers_nat

/-- Non-degenerate positive witness on $\mathbb{N}$:
$S_{\mathrm{fin}}(\Gamma(\mathbb{N}), \Lambda^{\mathrm{gp}}(\mathbb{N}))$ holds. -/
theorem hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers_nat :
    Topology.HasFinSelection (Topology.gammaOpenCovers ℕ) (largeGroupableOpenCovers ℕ) :=
  HasFinSelection.hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers
    hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers_nat

/-- Non-degenerate positive witness on $\mathbb{N}$:
$S_{\mathrm{fin}}(\Gamma(\mathbb{N}), \Omega(\mathbb{N}))$ holds. -/
theorem hasFinSelection_gammaOpenCovers_omegaOpenCovers_nat :
    Topology.HasFinSelection (Topology.gammaOpenCovers ℕ) (Topology.omegaOpenCovers ℕ) :=
  HasUnionFinSelection.hasFinSelection_gammaOpenCovers_omegaOpenCovers
    hasUnionFinSelection_properOpenCovers_gammaOpenCovers_nat

/-- Non-degenerate negative witness on Baire space $\mathbb{N}^{\mathbb{N}}$:
$\mathbb{N}^{\mathbb{N}}$ does not satisfy Hurewicz's property
$U_{\mathrm{fin}}(\mathcal{O}(\mathbb{N}^{\mathbb{N}}), \Gamma(\mathbb{N}^{\mathbb{N}}))$. -/
theorem not_hasUnionFinSelection_properOpenCovers_gammaOpenCovers_baire :
    ¬ Topology.HasUnionFinSelection
      (Topology.properOpenCovers (ℕ → ℕ)) (Topology.gammaOpenCovers (ℕ → ℕ)) := by
  classical
  intro h
  let U : ℕ → ℕ → Set (ℕ → ℕ) := fun n m ↦ {f : ℕ → ℕ | f n ≤ m}
  let 𝒰 : ℕ → Set (Set (ℕ → ℕ)) := fun n ↦ Set.range (U n)
  have h𝒰 : ∀ n, 𝒰 n ∈ Topology.properOpenCovers (ℕ → ℕ) := by
    intro n
    refine Topology.mem_properOpenCovers_iff.mpr
      ⟨?_, Topology.isProperCover_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨m, rfl⟩
      exact show IsOpen ((fun f : ℕ → ℕ ↦ f n) ⁻¹' {k : ℕ | k ≤ m}) from
        (isOpen_discrete _).preimage (continuous_apply n)
    · exact Set.eq_univ_iff_forall.mpr fun f ↦
        Set.mem_sUnion.mpr ⟨U n (f n), ⟨f n, rfl⟩, show f n ≤ f n from le_rfl⟩
    · rintro ⟨m, hm⟩
      have hmem : (fun _ : ℕ ↦ m + 1) ∈ U n m := hm ▸ Set.mem_univ _
      exact Nat.not_succ_le_self m hmem
  obtain ⟨V, hV, hres⟩ := Topology.hasUnionFinSelection_iff.mp h 𝒰 h𝒰
  choose idx hidx using fun (n : ℕ) (A : V n) ↦
    show ∃ m, U n m = A.1 from (hV n).1 A.2
  let b : ℕ → ℕ := fun n ↦
    (hV n).2.toFinset.attach.sup fun A ↦ idx n ⟨A.1, (hV n).2.mem_toFinset.mp A.2⟩
  let g : ℕ → ℕ := fun n ↦ b n + 1
  have hg_not_mem : ∀ n, g ∉ ⋃₀ V n := by
    intro n hg
    obtain ⟨A, hA, hgA⟩ := Set.mem_sUnion.mp hg
    have hle : idx n ⟨A, hA⟩ ≤ b n := Finset.le_sup
      (f := fun A : {x // x ∈ (hV n).2.toFinset} ↦
        idx n ⟨A.1, (hV n).2.mem_toFinset.mp A.2⟩)
      (Finset.mem_attach _ ⟨A, (hV n).2.mem_toFinset.mpr hA⟩)
    have hgn : g ∈ U n (idx n ⟨A, hA⟩) := hidx n ⟨A, hA⟩ ▸ hgA
    dsimp only [U] at hgn
    exact Nat.not_succ_le_self (b n) (hgn.trans hle)
  rcases hres with hgam | ⟨n, hn⟩
  · obtain ⟨W, ⟨n, rfl⟩, hgn⟩ :=
      (Topology.isGammaCover_iff.mp
        (Topology.mem_gammaOpenCovers_iff.mp hgam).2).1.exists_mem g
    exact hg_not_mem n hgn
  · exact hg_not_mem n (hn ▸ Set.mem_univ g)

/-- Non-degenerate negative witness on Baire space $\mathbb{N}^{\mathbb{N}}$:
$S_{\mathrm{fin}}(\Gamma(\mathbb{N}^{\mathbb{N}}),
\Lambda^{\mathrm{gp}}(\mathbb{N}^{\mathbb{N}}))$ fails. -/
theorem not_hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers_baire :
    ¬ Topology.HasFinSelection
      (Topology.gammaOpenCovers (ℕ → ℕ)) (largeGroupableOpenCovers (ℕ → ℕ)) :=
  fun h ↦ not_hasUnionFinSelection_properOpenCovers_gammaOpenCovers_baire
    (HasFinSelection.hasUnionFinSelection_properOpenCovers_gammaOpenCovers h)

/-- Non-degenerate negative witness on Baire space $\mathbb{N}^{\mathbb{N}}$:
$S_{\mathrm{fin}}(\Gamma(\mathbb{N}^{\mathbb{N}}),
\Omega^{\mathrm{gp}}(\mathbb{N}^{\mathbb{N}}))$ fails. -/
theorem not_hasFinSelection_gammaOpenCovers_omegaGroupableOpenCovers_baire :
    ¬ Topology.HasFinSelection
      (Topology.gammaOpenCovers (ℕ → ℕ)) (omegaGroupableOpenCovers (ℕ → ℕ)) :=
  fun h ↦ not_hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers_baire
    (HasFinSelection.hasFinSelection_gammaOpenCovers_largeGroupableOpenCovers h)

end Witnesses

end Papers.arxiv_2301_13158
