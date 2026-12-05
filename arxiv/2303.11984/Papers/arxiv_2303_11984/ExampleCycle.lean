module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11984.LexicographicForest
public import PaperLib.AlgebraicTopology.DiscreteMorse.FundamentalTheorem
public import PaperLib.AlgebraicTopology.DiscreteMorse.LexicographicMatching
public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.AlgebraicTopology.Homotopy.SmashProduct
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Independence Complexes of Cycles and Lexicographic Products `L_m[C_n]` (Example 5.5)

Formalization of Example 5.5 (`L1062-1073`) and Kozlov [Proposition 5.2]{Kozlov99} from Kengo Okura,
*On the Homotopy Type of the Polyhedral Join over the Independence Complex of a Forest*
(`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.kozlov_cycle_indepComplex_3k`,
  `Papers.arxiv_2303_11984.kozlov_cycle_indepComplex_3k_add_1`,
  `Papers.arxiv_2303_11984.kozlov_cycle_indepComplex_3k_add_2`,
  `Papers.arxiv_2303_11984.kozlov_cycle_indepComplex`: Kozlov's homotopy classification of
  `|I(C_n)|` (`n ≥ 3`).
- `Papers.arxiv_2303_11984.example_5_5_line_one`,
  `Papers.arxiv_2303_11984.example_5_5_line_two`,
  `Papers.arxiv_2303_11984.example_5_5_line_three`,
  `Papers.arxiv_2303_11984.example_5_5_line_large`: explicit homotopy type of
  `|I(L_m[C_n])|` for every `m ≥ 1` and `n ≥ 3`.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Example 5.5, `L1062-1073`).

## Formalization notes

None.
-/

public section

noncomputable section

open Metric Set Topology PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.DiscreteVectorField
open scoped ContinuousMap BigOperators

namespace Papers.arxiv_2303_11984

/-! ### 1. Sphere-Bouquet Alignment and Cycle Graph Combinatorics -/

section CycleAndBouquetHelpers

private def sphereBouquetToNSphereWedge {m d : ℕ} :
    TopCat.sphereBouquet m d ≃ₜ nSphereWedge m d := by
  let eLin : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin (d + 1)) (Fin.last d))
  let eSph : TopCat.sphere.{0} d ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    Homeomorph.ulift.trans (eLin.sphereHomeomorph 1)
  have heSph : eSph (TopCat.sphereBasepoint.{0} d) = sphereBase d := by
    apply Subtype.ext
    rw [sphereBase_def, TauCeti.coe_sphereNorthPole]
    change ((eLin.sphereHomeomorph 1 (TopCat.sphereBasepoint.{0} d).down :
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : EuclideanSpace ℝ (Fin (d + 1))) = _
    rw [LinearIsometryEquiv.sphereHomeomorph_apply_eq_smul, LinearIsometryEquiv.coe_smul_sphere,
      TopCat.sphereBasepoint_down_val, EuclideanSpace.piLpCongrLeft_single, Equiv.swap_apply_left]
  let hIso : TopCat.sphereBouquet m d ≅
      TopCat.of (TauCeti.WedgeSum (fun _ : Fin m ↦ TopCat.sphereBasepoint.{0} d)) :=
    CategoryTheory.eqToIso ((TopCat.sphereBouquet_def m d).trans
      (TopCat.sphereWedge_def (fun _ : Fin m ↦ d)))
  exact (TopCat.homeoOfIso hIso).trans
    (TauCeti.WedgeSum.congrHomeomorph (fun _ : Fin m ↦ eSph) (fun _ ↦ heSph))

private lemma cycle_mem_indepComplex_iff {n : ℕ} (hn : 4 ≤ n) {σ : Finset (Fin n)} :
    σ ∈ (SimpleGraph.cycleGraph n).indepComplex ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, ¬ (u - v).val = 1 := by
  have : NeZero n := ⟨by omega⟩
  simp only [SimpleGraph.mem_indepComplex_iff, SimpleGraph.IsIndepSet, Set.Pairwise,
    Finset.mem_coe, SimpleGraph.cycleGraph_adj']
  constructor
  · rintro ⟨hne, hpair⟩
    refine ⟨hne, fun u hu v hv huv1 ↦ ?_⟩
    have huv : u ≠ v := fun h ↦ by
      subst h
      have hsub : u - u = (0 : Fin n) := sub_self u
      rw [hsub, Fin.val_zero] at huv1
      omega
    exact hpair hu hv huv (Or.inl huv1)
  · rintro ⟨hne, hno⟩
    refine ⟨hne, fun u hu v hv _ hadj ↦ ?_⟩
    rcases hadj with h1 | h1
    · exact hno u hu v hv h1
    · exact hno v hv u hu h1

private lemma cycle_not_adj_succ {n : ℕ} [NeZero n] (hn : 4 ≤ n) {σ : Finset (Fin n)}
    (hσ : σ ∈ (SimpleGraph.cycleGraph n).indepComplex) {v : Fin n} (hv : v ∈ σ) :
    v + 1 ∉ σ ∧ v - 1 ∉ σ := by
  have hno := (cycle_mem_indepComplex_iff hn).1 hσ |>.2
  have hn1 : (1 : ℕ) < n := by omega
  have h1val : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt hn1)
  constructor
  · intro hv1
    apply hno (v + 1) hv1 v hv
    rw [add_sub_cancel_left, h1val]
  · intro hv1
    apply hno v hv (v - 1) hv1
    rw [sub_sub_cancel, h1val]

private lemma mem_indepComplex_insert_cycle_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n) {v : Fin n}
    {σ : Finset (Fin n)} (hσ : σ ∈ (SimpleGraph.cycleGraph n).indepComplex) :
    insert v σ ∈ (SimpleGraph.cycleGraph n).indepComplex ↔
      v - 1 ∉ σ ∧ v + 1 ∉ σ := by
  constructor
  · intro hins
    have h := cycle_not_adj_succ hn hins (Finset.mem_insert_self v σ)
    exact ⟨fun hv1 ↦ h.2 (Finset.mem_insert_of_mem hv1),
      fun hv1 ↦ h.1 (Finset.mem_insert_of_mem hv1)⟩
  · rintro ⟨hprev, hnext⟩
    refine (cycle_mem_indepComplex_iff hn).2 ⟨Finset.insert_nonempty v σ, fun a ha b hb hdiff ↦ ?_⟩
    have hn1 : (1 : ℕ) < n := by omega
    have h1val : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt hn1)
    rcases Finset.mem_insert.1 ha with rfl | haσ <;> rcases Finset.mem_insert.1 hb with rfl | hbσ
    · rw [sub_self, Fin.val_zero] at hdiff; omega
    · have h1 : a - b = (1 : Fin n) := Fin.ext (by rw [hdiff, h1val])
      have hb_eq : b = a - 1 := by rw [← h1, sub_sub_cancel]
      exact hprev (hb_eq ▸ hbσ)
    · have h1 : a - b = (1 : Fin n) := Fin.ext (by rw [hdiff, h1val])
      have ha_eq : a = 1 + b := eq_add_of_sub_eq h1
      rw [add_comm] at ha_eq
      exact hnext (ha_eq ▸ haσ)
    · exact (cycle_mem_indepComplex_iff hn).1 hσ |>.2 a haσ b hbσ hdiff

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 :=
  (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))

private lemma fin_val_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n).val = 2 := by
  change 2 % n = 2
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_pred_eq_last_sub {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (0 : Fin n) - 1 = ⟨n - 1, by omega⟩ := by
  apply Fin.ext
  rw [Fin.sub_def]
  change (n - (1 : Fin n).val + (0 : Fin n).val) % n = n - 1
  rw [Fin.val_zero, fin_val_one hn, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

private lemma fin_mk_sub_one {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm0 : 0 < m) (hm : m < n) :
    (⟨m, hm⟩ : Fin n) - 1 = ⟨m - 1, by omega⟩ := by
  apply Fin.ext
  rw [Fin.sub_def]
  change (n - (1 : Fin n).val + m) % n = m - 1
  rw [fin_val_one hn, show n - 1 + m = (m - 1) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private lemma fin_mk_add_one {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : m + 1 < n) :
    (⟨m, by omega⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ := by
  apply Fin.ext
  rw [Fin.add_def]
  change (m + (1 : Fin n).val) % n = m + 1
  rw [fin_val_one hn, Nat.mod_eq_of_lt hm]

private lemma fin_mk_sub_mk_val_ne_one {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hdiff : b + 1 < a ∨ a + 1 < b) (hwrap : ¬ (a = 0 ∧ b = n - 1)) :
    ((⟨a, ha⟩ - ⟨b, hb⟩ : Fin n) : ℕ) ≠ 1 := by
  rw [Fin.sub_def]
  change (n - b + a) % n ≠ 1
  rcases le_or_gt b a with hba | hab
  · rw [show n - b + a = (a - b) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

end CycleAndBouquetHelpers

/-! ### 2. Inductive Characterization of `lexUnmatched (I(C_n)) m` (`n ≥ 4`) -/

section KozlovCycleHomotopy

private def CycleUnmatchedPred (n m : ℕ) [NeZero n] (σ : Finset (Fin n)) : Prop :=
  σ ∈ (SimpleGraph.cycleGraph n).indepComplex ∧
    (σ = {0} ∨
      ((0 : Fin n) ∉ σ ∧
        if m ≤ 1 then
          ((1 : Fin n) ∈ σ ∨ ∃ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) ∈ σ)
        else
          ((1 : Fin n) ∈ σ ∧ (∀ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) ∉ σ) ∧
              (∀ x ∈ σ, x.1 < m → x.1 % 3 = 1) ∧
              (∀ j : ℕ, j < m → 0 < j → j < n - 1 → j % 3 = 0 →
                j + 1 < n - 1 ∧ ∃ h : j + 1 < n, (⟨j + 1, h⟩ : Fin n) ∈ σ)) ∨
          ((1 : Fin n) ∉ σ ∧ (2 : Fin n) ∈ σ ∧
              (∃ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) ∈ σ) ∧
              (∀ x ∈ σ, x.1 < m → x.1 = n - 1 ∨ x.1 % 3 = 2) ∧
              (∀ j : ℕ, j < m → 2 ≤ j → j < n - 1 → j % 3 = 1 →
                ∃ h : j + 1 < n, (⟨j + 1, h⟩ : Fin n) ∈ σ))))

private lemma cycleUnmatched_one_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n) {σ : Finset (Fin n)} :
    σ ∈ lexUnmatched (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex 1 ↔
      CycleUnmatchedPred n 1 σ := by
  let K := (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex
  rw [mem_lexUnmatched_succ K (by omega : 0 < n), mem_lexUnmatched_zero]
  have hlast_eq : (0 : Fin n) - 1 = ⟨n - 1, by omega⟩ := fin_pred_eq_last_sub (by omega)
  have h0_mem : ({0} : Finset (Fin n)) ∈ (SimpleGraph.cycleGraph n).indepComplex :=
    (SimpleGraph.cycleGraph n).indepComplex.singleton_mem 0
  have hzero : (⟨0, by omega⟩ : Fin n) = (0 : Fin n) := rfl
  by_cases h0 : (0 : Fin n) ∈ σ
  · rw [ite_eq_left (by simpa [hzero] using h0)]
    constructor
    · rintro ⟨hσK, hner⟩
      have hσ_eq : σ = {0} := by
        by_contra hne
        have hne_er : (σ.erase 0).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          rcases (Finset.erase_eq_empty_iff σ 0).1 he with rfl | hsing
          · exact absurd h0 (Finset.notMem_empty _)
          · exact hne hsing
        have h_er : σ.erase 0 ∈ K :=
          (K.isRelLowerSet_faces hσK).2 (Finset.erase_subset 0 σ) hne_er
        exact hner (by simpa [hzero] using (mem_lexUnmatched_zero K |>.2 h_er))
      exact ⟨hσK, Or.inl hσ_eq⟩
    · rintro ⟨_, rfl | ⟨h0', _⟩⟩
      · refine ⟨h0_mem, fun hmem ↦ ?_⟩
        rw [mem_lexUnmatched_zero] at hmem
        have hne := (K.isRelLowerSet_faces hmem).1
        rw [hzero, Finset.erase_singleton] at hne
        exact hne.ne_empty rfl
      · exact (h0' h0).elim
  · rw [ite_eq_right (by simpa [hzero] using h0)]
    constructor
    · rintro ⟨hσK, hni⟩
      refine ⟨hσK, Or.inr ⟨h0, ?_⟩⟩
      simp only [le_refl, ↓reduceIte]
      by_contra hnone; push Not at hnone
      have hins : insert (⟨0, by omega⟩ : Fin n) σ ∈ K := by
        change insert (0 : Fin n) σ ∈ (SimpleGraph.cycleGraph n).indepComplex
        rw [mem_indepComplex_insert_cycle_iff hn hσK, hlast_eq, zero_add]
        exact ⟨hnone.2 (by omega), hnone.1⟩
      exact hni (mem_lexUnmatched_zero K |>.2 hins)
    · rintro ⟨hσK, hsing | ⟨_, hadj⟩⟩
      · exact (h0 (hsing ▸ Finset.mem_singleton_self 0)).elim
      · simp only [le_refl, ↓reduceIte] at hadj
        refine ⟨hσK, fun hins ↦ ?_⟩
        rw [mem_lexUnmatched_zero, hzero] at hins
        have hbad := (mem_indepComplex_insert_cycle_iff hn hσK).1 hins
        rw [hlast_eq, zero_add] at hbad
        rcases hadj with h1 | ⟨_, hl⟩
        · exact hbad.2 h1
        · exact hbad.1 hl

private lemma cycleUnmatched_step_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) {σ : Finset (Fin n)} :
    CycleUnmatchedPred n 1 σ ∧
      (if (1 : Fin n) ∈ σ then ¬ CycleUnmatchedPred n 1 (σ.erase 1)
       else ¬ CycleUnmatchedPred n 1 (insert 1 σ)) ↔
      CycleUnmatchedPred n 2 σ := by
  let G := SimpleGraph.cycleGraph n
  have h1val : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have h2val : (2 : Fin n).val = 2 := fin_val_two (by omega)
  have h10 : (1 : Fin n) - 1 = 0 := sub_self 1
  have h12 : (1 : Fin n) + 1 = 2 := by
    apply Fin.ext
    change ((1 : Fin n).val + (1 : Fin n).val) % n = (2 : Fin n).val
    rw [h1val, h2val, Nat.mod_eq_of_lt (by omega)]
  have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    rw [h1val, Fin.val_zero] at this
    omega
  let vLast : Fin n := ⟨n - 1, by omega⟩
  have h1nelast : (1 : Fin n) ≠ vLast := fun h ↦ by
    have := congrArg Fin.val h
    change (1 : Fin n).val = n - 1 at this
    rw [h1val] at this
    omega
  constructor
  · rintro ⟨⟨hσK, rfl | ⟨h0, hcond1⟩⟩, hstep⟩
    · have h1not : (1 : Fin n) ∉ ({0} : Finset (Fin n)) := Finset.notMem_singleton.2 h1ne0
      rw [ite_eq_right h1not] at hstep
      exact ⟨hσK, Or.inl rfl⟩
    · simp only [le_refl, ↓reduceIte] at hcond1
      by_cases h1 : (1 : Fin n) ∈ σ
      · rw [ite_eq_left h1] at hstep
        refine ⟨hσK, Or.inr ⟨h0, ?_⟩⟩
        have h21 : ¬ (2 ≤ 1) := by omega
        rw [ite_eq_right h21]
        left
        have hlast_not : ∀ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) ∉ σ := by
          intro hlt hlast
          apply hstep
          have hne_er : (σ.erase 1).Nonempty := ⟨vLast,
            Finset.mem_erase.2 ⟨h1nelast.symm, hlast⟩⟩
          refine ⟨(G.indepComplex.toPreAbstractSimplicialComplex.isRelLowerSet_faces hσK).2
            (Finset.erase_subset 1 σ) hne_er, Or.inr ⟨fun h ↦ h0 (Finset.erase_subset 1 σ h), ?_⟩⟩
          simp only [le_refl, ↓reduceIte]
          exact Or.inr ⟨hlt, Finset.mem_erase.2 ⟨h1nelast.symm, hlast⟩⟩
        refine ⟨h1, hlast_not, fun x hx hlt ↦ ?_, fun j hj h0j _ _ ↦ by omega⟩
        have hx0 : x.1 ≠ 0 :=
          fun h ↦ h0 (Fin.ext (h.trans (Fin.val_zero _).symm) ▸ hx)
        have hx1 : x.1 = 1 := by omega
        simp [hx1]
      · rw [ite_eq_right h1] at hstep
        obtain ⟨hlt_last, hlast_in⟩ := hcond1.resolve_left h1
        have h2_in : (2 : Fin n) ∈ σ := by
          by_contra h2not
          apply hstep
          have h0ins : (0 : Fin n) ∉ insert (1 : Fin n) σ := fun h ↦ by
            rcases Finset.mem_insert.1 h with h01 | h0σ
            · exact h1ne0 h01.symm
            · exact h0 h0σ
          have hinsK : insert (1 : Fin n) σ ∈ G.indepComplex :=
            (mem_indepComplex_insert_cycle_iff hn hσK).2 ⟨h10 ▸ h0, h12 ▸ h2not⟩
          refine ⟨hinsK, Or.inr ⟨h0ins, ?_⟩⟩
          simp only [le_refl, ↓reduceIte]
          exact Or.inl (Finset.mem_insert_self 1 σ)
        refine ⟨hσK, Or.inr ⟨h0, ?_⟩⟩
        have h21 : ¬ (2 ≤ 1) := by omega
        rw [ite_eq_right h21]
        right
        refine ⟨h1, h2_in, ⟨hlt_last, hlast_in⟩, fun x hx hlt ↦ ?_, fun j _ h2j _ _ ↦ by omega⟩
        have hx0 : x.1 ≠ 0 :=
          fun h ↦ h0 (Fin.ext (h.trans (Fin.val_zero _).symm) ▸ hx)
        have hx1 : x.1 ≠ 1 :=
          fun h ↦ h1 (Fin.ext (h.trans h1val.symm) ▸ hx)
        omega
  · rintro ⟨hσK, rfl | ⟨h0, hcond2⟩⟩
    · refine ⟨⟨hσK, Or.inl rfl⟩, ?_⟩
      rw [ite_eq_right (Finset.notMem_singleton.2 h1ne0)]
      rintro ⟨hinsK, _⟩
      have hbad := (cycle_not_adj_succ hn hinsK (Finset.mem_insert_self 1 {0})).2
      have h0in : (1 : Fin n) - 1 ∈ insert (1 : Fin n) ({0} : Finset (Fin n)) := by
        rw [h10]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 0)
      exact hbad h0in
    · have h21 : ¬ (2 ≤ 1) := by omega
      rw [ite_eq_right h21] at hcond2
      rcases hcond2 with ⟨h1, hlast_not, _, _⟩ | ⟨h1, h2, ⟨hlt_last, hlast_in⟩, _, _⟩
      · refine ⟨⟨hσK, Or.inr ⟨h0, by simp only [le_refl, ↓reduceIte]; exact Or.inl h1⟩⟩, ?_⟩
        rw [ite_eq_left h1]
        rintro ⟨_, hsing | ⟨_, hcond_er⟩⟩
        · have : (0 : Fin n) ∈ σ.erase 1 := hsing ▸ Finset.mem_singleton_self 0
          exact h0 (Finset.erase_subset 1 σ this)
        · simp only [le_refl, ↓reduceIte] at hcond_er
          rcases hcond_er with h1er | ⟨h_, hlaster⟩
          · exact Finset.notMem_erase 1 σ h1er
          · exact hlast_not h_ (Finset.erase_subset 1 σ hlaster)
      · refine ⟨⟨hσK, Or.inr ⟨h0, by
            simp only [le_refl, ↓reduceIte]; exact Or.inr ⟨hlt_last, hlast_in⟩⟩⟩, ?_⟩
        rw [ite_eq_right h1]
        rintro ⟨hinsK, _⟩
        exact (cycle_not_adj_succ hn hinsK (Finset.mem_insert_self 1 σ)).1
          (h12 ▸ Finset.mem_insert_of_mem h2)

private lemma cycleUnmatched_step_branchA_of_pred {n m : ℕ} [NeZero n] (hn : 4 ≤ n) (hm2 : 2 ≤ m)
    (hm : m < n) {σ : Finset (Fin n)} (hσK : σ ∈ (SimpleGraph.cycleGraph n).indepComplex)
    (h0 : (0 : Fin n) ∉ σ) (h1 : (1 : Fin n) ∈ σ)
    (hlast : ∀ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) ∉ σ)
    (hmod : ∀ x ∈ σ, x.1 < m → x.1 % 3 = 1)
    (hreq : ∀ j : ℕ, j < m → 0 < j → j < n - 1 → j % 3 = 0 →
      j + 1 < n - 1 ∧ ∃ h : j + 1 < n, (⟨j + 1, h⟩ : Fin n) ∈ σ) :
    (if (⟨m, hm⟩ : Fin n) ∈ σ then ¬ CycleUnmatchedPred n m (σ.erase ⟨m, hm⟩)
     else ¬ CycleUnmatchedPred n m (insert ⟨m, hm⟩ σ)) ↔
      (m % 3 = 1 ∨ (⟨m, hm⟩ : Fin n) ∉ σ) ∧
        (0 < m → m < n - 1 → m % 3 = 0 →
          m + 1 < n - 1 ∧ ∃ h : m + 1 < n, (⟨m + 1, h⟩ : Fin n) ∈ σ) := by
  let G := SimpleGraph.cycleGraph n
  let u : Fin n := ⟨m, hm⟩
  have hm1 : ¬ (m ≤ 1) := by omega
  have h1val : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have hu_ne0 : u ≠ 0 := fun h ↦ by have := congrArg Fin.val h; change m = 0 at this; omega
  have hu_ne1 : u ≠ 1 := fun h ↦ by
    have := congrArg Fin.val h; change m = (1 : Fin n).val at this; rw [h1val] at this; omega
  have hu_nelast : m < n - 1 → ∀ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) ∉ insert u σ :=
    fun hml h_ hmem ↦ Finset.mem_insert.1 hmem |>.elim (fun hh ↦ by
      have := congrArg Fin.val hh; simp [u] at this; omega) (hlast h_)
  by_cases hu : u ∈ σ
  · rw [ite_eq_left hu]
    constructor
    · intro hner
      have hu_mod : m % 3 = 1 := by
        by_contra hne_mod
        apply hner
        have hne_er : (σ.erase u).Nonempty := ⟨1, Finset.mem_erase.2 ⟨hu_ne1.symm, h1⟩⟩
        refine ⟨(G.indepComplex.toPreAbstractSimplicialComplex.isRelLowerSet_faces hσK).2
          (Finset.erase_subset u σ) hne_er, Or.inr ⟨fun h ↦ h0 (Finset.erase_subset u σ h), ?_⟩⟩
        rw [ite_eq_right hm1]
        left
        refine ⟨Finset.mem_erase.2 ⟨hu_ne1.symm, h1⟩,
          fun h_ h ↦ hlast h_ (Finset.erase_subset u σ h),
          fun x hx hlt ↦ hmod x (Finset.erase_subset u σ hx) hlt,
          fun j hj h0j hjlt hj0 ↦ ⟨(hreq j hj h0j hjlt hj0).1, by
            obtain ⟨hjn, hmem⟩ := (hreq j hj h0j hjlt hj0).2
            exact ⟨hjn, Finset.mem_erase.2 ⟨fun hjeq ↦ by
              have hv := congrArg Fin.val hjeq
              change j + 1 = m at hv; omega, hmem⟩⟩⟩⟩
      refine ⟨Or.inl hu_mod, fun _ _ hm0 ↦ ?_⟩
      omega
    · rintro ⟨hm1' | hnot, _⟩
      · rintro ⟨_, hsing | ⟨h0er, hcond⟩⟩
        · exact h0 (Finset.erase_subset u σ (hsing ▸ Finset.mem_singleton_self 0))
        · rw [ite_eq_right hm1] at hcond
          rcases hcond with ⟨_, _, _, hreq'⟩ | ⟨h1er, _⟩
          · have hm3_ge : 3 ≤ m - 1 := by omega
            have h30 : (m - 1) % 3 = 0 := by omega
            have h3pos : 0 < m - 1 := by omega
            have h3lt1 : m - 1 < m := by omega
            have h3ltn : m - 1 < n - 1 := by omega
            obtain ⟨_, hmin_n, hin⟩ := hreq' (m - 1) h3lt1 h3pos h3ltn h30
            have heq : (⟨m - 1 + 1, hmin_n⟩ : Fin n) = u := by apply Fin.ext; simp [u]; omega
            exact Finset.notMem_erase u σ (by
              have hin' := hin
              rw [heq] at hin'
              exact hin')
          · exact h1er (Finset.mem_erase.2 ⟨hu_ne1.symm, h1⟩)
      · exact (hnot hu).elim
  · rw [ite_eq_right hu]
    constructor
    · intro hni
      refine ⟨Or.inr hu, fun _ hmlt hm0 ↦ ?_⟩
      by_contra hbad
      by_cases hnxt : m + 1 < n - 1 ∧ ∃ h : m + 1 < n, (⟨m + 1, h⟩ : Fin n) ∈ σ
      · exact hbad hnxt
      · apply hni
        have hpred_not : u - 1 ∉ σ := by
          intro hp
          rw [fin_mk_sub_one (by omega) (by omega) hm] at hp
          have := hmod _ hp (by change m - 1 < m; omega)
          change (m - 1) % 3 = 1 at this
          omega
        have hsucc_not : u + 1 ∉ σ := by
          intro hs
          rw [fin_mk_add_one (by omega) (by omega : m + 1 < n)] at hs
          by_cases hlt1 : m + 1 < n - 1
          · exact hnxt ⟨hlt1, by omega, hs⟩
          · have heq : (⟨m + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
              apply Fin.ext; simp; omega
            exact hlast (by omega) (heq ▸ hs)
        have hinsK : insert u σ ∈ G.indepComplex :=
          (mem_indepComplex_insert_cycle_iff hn hσK).2 ⟨hpred_not, hsucc_not⟩
        have h0ins : (0 : Fin n) ∉ insert u σ := fun h ↦
          Finset.mem_insert.1 h |>.elim (fun hh ↦ hu_ne0 hh.symm) h0
        have hlast_ins : ∀ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) ∉ insert u σ :=
          hu_nelast (by omega)
        refine ⟨hinsK, Or.inr ⟨h0ins, ?_⟩⟩
        rw [ite_eq_right hm1]
        left
        refine ⟨Finset.mem_insert_of_mem h1, hlast_ins, fun x hx hxlt ↦ ?_,
          fun j hj h0j jlt j0 ↦ ?_⟩
        · rcases Finset.mem_insert.1 hx with rfl | hxσ
          · change m < m at hxlt; omega
          · exact hmod x hxσ hxlt
        · obtain ⟨hj1, hjn, hjmem⟩ := hreq j hj h0j jlt j0
          exact ⟨hj1, hjn, Finset.mem_insert_of_mem hjmem⟩
    · rintro ⟨_, hreq_m⟩ ⟨hinsK, hsing | ⟨_, hcond⟩⟩
      · have h0ins : (0 : Fin n) ∈ insert u σ := hsing ▸ Finset.mem_singleton_self 0
        rcases Finset.mem_insert.1 h0ins with h0u | h0σ
        · exact hu_ne0 h0u.symm
        · exact h0 h0σ
      · rw [ite_eq_right hm1] at hcond
        rcases hcond with ⟨_, hlast_ins, hmod_ins, hreq_ins⟩ | ⟨h1_ins, _⟩
        · by_cases hm0 : m % 3 = 0
          · have hmlt : m < n - 1 := by
              by_contra hge
              have heq : m = n - 1 := by omega
              have hu_last : u = ⟨n - 1, by omega⟩ := by apply Fin.ext; simp [u, heq]
              exact hlast_ins (by omega) (by rw [← hu_last]; exact Finset.mem_insert_self u σ)
            obtain ⟨hlt1, hmn, hm1_in⟩ := hreq_m (by omega) hmlt hm0
            have hbad := (cycle_not_adj_succ hn hinsK (Finset.mem_insert_self u σ)).1
            have hu1 : u + 1 = ⟨m + 1, by omega⟩ := fin_mk_add_one (by omega) (by omega)
            rw [hu1] at hbad
            exact hbad (Finset.mem_insert_of_mem hm1_in)
          · have hm_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
            rcases hm_cases with h_1 | h_2
            · have hm3_ge : 3 ≤ m - 1 := by omega
              have h_prev0 : (m - 1) % 3 = 0 := by omega
              have h_prev_pos : 0 < m - 1 := by omega
              have h_prev_ltn : m - 1 < n - 1 := by omega
              obtain ⟨_, hmn, hmin⟩ := hreq (m - 1) (by omega) h_prev_pos h_prev_ltn h_prev0
              have hmeq : (⟨m - 1 + 1, hmn⟩ : Fin n) = u := by apply Fin.ext; simp [u]; omega
              exact hu (hmeq ▸ hmin)
            · by_cases hm2_eq : m = 2
              · have hbad := (cycle_not_adj_succ hn hinsK (Finset.mem_insert_self u σ)).2
                have h1eq : u - 1 = 1 := by
                  rw [fin_mk_sub_one (by omega) (by omega) hm]
                  apply Fin.ext
                  change m - 1 = (1 : Fin n).val
                  rw [h1val, hm2_eq]
                have h1_ins : u - 1 ∈ insert u σ := by
                  rw [h1eq]; exact Finset.mem_insert_of_mem h1
                exact hbad h1_ins
              · have hm2_ge : 3 ≤ m - 2 := by omega
                have h2pos : 0 < m - 2 := by omega
                have h2ltn : m - 2 < n - 1 := by omega
                obtain ⟨_, hmn, hm1_in⟩ := hreq (m - 2) (by omega) h2pos h2ltn (by omega)
                have hbad := (cycle_not_adj_succ hn hinsK (Finset.mem_insert_self u σ)).2
                rw [fin_mk_sub_one (by omega) (by omega) hm] at hbad
                have heq : (⟨m - 2 + 1, hmn⟩ : Fin n) = ⟨m - 1, by omega⟩ := by
                  apply Fin.ext; simp; omega
                exact hbad (Finset.mem_insert_of_mem (heq ▸ hm1_in))
        · exact h1_ins (Finset.mem_insert_of_mem h1)

private lemma cycleUnmatched_step_branchB_of_pred {n m : ℕ} [NeZero n] (hn : 4 ≤ n) (hm2 : 2 ≤ m)
    (hm : m < n) {σ : Finset (Fin n)} (hσK : σ ∈ (SimpleGraph.cycleGraph n).indepComplex)
    (h0 : (0 : Fin n) ∉ σ) (h1 : (1 : Fin n) ∉ σ) (h2 : (2 : Fin n) ∈ σ)
    (hlast : ∃ h : n - 1 < n, (⟨n - 1, h⟩ : Fin n) ∈ σ)
    (hmod : ∀ x ∈ σ, x.1 < m → x.1 = n - 1 ∨ x.1 % 3 = 2)
    (hreq : ∀ j : ℕ, j < m → 2 ≤ j → j < n - 1 → j % 3 = 1 →
      ∃ h : j + 1 < n, (⟨j + 1, h⟩ : Fin n) ∈ σ) :
    (if (⟨m, hm⟩ : Fin n) ∈ σ then ¬ CycleUnmatchedPred n m (σ.erase ⟨m, hm⟩)
     else ¬ CycleUnmatchedPred n m (insert ⟨m, hm⟩ σ)) ↔
      (m = n - 1 ∨ m % 3 = 2 ∨ (⟨m, hm⟩ : Fin n) ∉ σ) ∧
        (2 ≤ m → m < n - 1 → m % 3 = 1 →
          ∃ h : m + 1 < n, (⟨m + 1, h⟩ : Fin n) ∈ σ) := by
  let G := SimpleGraph.cycleGraph n
  let u : Fin n := ⟨m, hm⟩
  have hm1 : ¬ (m ≤ 1) := by omega
  have h1val : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have h2val : (2 : Fin n).val = 2 := fin_val_two (by omega)
  have hu_ne0 : u ≠ 0 := fun h ↦ by have := congrArg Fin.val h; change m = 0 at this; omega
  have hu_ne1 : u ≠ 1 := fun h ↦ by
    have := congrArg Fin.val h; change m = (1 : Fin n).val at this; rw [h1val] at this; omega
  have hu_ne2 : m ≠ 2 → u ≠ 2 := fun hne h ↦ by
    have := congrArg Fin.val h; change m = (2 : Fin n).val at this; rw [h2val] at this; omega
  obtain ⟨hlt_last, hlast_in⟩ := hlast
  by_cases hu : u ∈ σ
  · rw [ite_eq_left hu]
    constructor
    · intro hner
      have hu_mod : m = n - 1 ∨ m % 3 = 2 := by
        by_contra hne_mod
        push Not at hne_mod
        have hu_nelast : u ≠ ⟨n - 1, hlt_last⟩ := fun h ↦ by
          have := congrArg Fin.val h; change m = n - 1 at this; exact hne_mod.1 this
        have hu_ne2' : u ≠ 2 := hu_ne2 (by omega)
        apply hner
        have hne_er : (σ.erase u).Nonempty := ⟨⟨n - 1, hlt_last⟩,
          Finset.mem_erase.2 ⟨hu_nelast.symm, hlast_in⟩⟩
        refine ⟨(G.indepComplex.toPreAbstractSimplicialComplex.isRelLowerSet_faces hσK).2
          (Finset.erase_subset u σ) hne_er, Or.inr ⟨fun h ↦ h0 (Finset.erase_subset u σ h), ?_⟩⟩
        rw [ite_eq_right hm1]
        right
        refine ⟨fun h ↦ h1 (Finset.erase_subset u σ h),
          Finset.mem_erase.2 ⟨hu_ne2'.symm, h2⟩,
          ⟨hlt_last, Finset.mem_erase.2 ⟨hu_nelast.symm, hlast_in⟩⟩,
          fun x hx hlt ↦ hmod x (Finset.erase_subset u σ hx) hlt,
          fun j hj h2j hjlt hj1 ↦ by
            obtain ⟨hjn, hmem⟩ := hreq j hj h2j hjlt hj1
            exact ⟨hjn, Finset.mem_erase.2 ⟨fun hjeq ↦ by
              have hv := congrArg Fin.val hjeq
              change j + 1 = m at hv; omega, hmem⟩⟩⟩
      refine ⟨hu_mod.elim Or.inl (fun h ↦ Or.inr (Or.inl h)), fun _ _ hm1' ↦ ?_⟩
      omega
    · rintro ⟨hu_mod, _⟩
      have h_ok : m = n - 1 ∨ m % 3 = 2 := by
        rcases hu_mod with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (h hu).elim
      rintro ⟨_, hsing | ⟨_, hcond⟩⟩
      · exact absurd (Finset.erase_subset u σ (hsing ▸ Finset.mem_singleton_self 0)) h0
      · rw [ite_eq_right hm1] at hcond
        rcases hcond with ⟨h1er, _⟩ | ⟨_, h2er, ⟨hlt_l', hlaster⟩, _, hreq'⟩
        · exact h1 (Finset.erase_subset u σ h1er)
        · rcases h_ok with heq_m | hm2'
          · have heq : (⟨n - 1, hlt_l'⟩ : Fin n) = u := Fin.ext (by simp [u, heq_m])
            exact Finset.notMem_erase u σ (by
              have hl' := hlaster
              rw [heq] at hl'
              exact hl')
          · by_cases hm_eq2 : m = 2
            · have heq : (2 : Fin n) = u := by
                apply Fin.ext
                change (2 : Fin n).val = m
                rw [h2val, hm_eq2]
              exact Finset.notMem_erase u σ (by
                have h2' := h2er
                rw [heq] at h2'
                exact h2')
            · have hm1_lt : m - 1 < m := by omega
              have h2le : 2 ≤ m - 1 := by omega
              have hm1_ltn : m - 1 < n - 1 := by omega
              have hm1_mod : (m - 1) % 3 = 1 := by omega
              obtain ⟨hjn, hin⟩ := hreq' (m - 1) hm1_lt h2le hm1_ltn hm1_mod
              have heq : (⟨m - 1 + 1, hjn⟩ : Fin n) = u := by
                apply Fin.ext; simp [u]; omega
              exact Finset.notMem_erase u σ (by
                have hin' := hin
                rw [heq] at hin'
                exact hin')
  · rw [ite_eq_right hu]
    constructor
    · intro hni
      refine ⟨Or.inr (Or.inr hu), fun hm2' hmlt hm1' ↦ ?_⟩
      by_contra hm1_not
      push Not at hm1_not
      apply hni
      have hpred_not : u - 1 ∉ σ := by
        intro hp
        rw [fin_mk_sub_one (by omega) (by omega) hm] at hp
        have := hmod _ hp (by change m - 1 < m; omega)
        change (m - 1 = n - 1 ∨ (m - 1) % 3 = 2) at this
        omega
      have hsucc_not : u + 1 ∉ σ := by
        intro hs
        rw [fin_mk_add_one (by omega) (by omega : m + 1 < n)] at hs
        exact hm1_not (by omega) hs
      have hinsK : insert u σ ∈ G.indepComplex :=
        (mem_indepComplex_insert_cycle_iff hn hσK).2 ⟨hpred_not, hsucc_not⟩
      have h0ins : (0 : Fin n) ∉ insert u σ := fun h ↦
        Finset.mem_insert.1 h |>.elim (fun hh ↦ hu_ne0 hh.symm) h0
      have h1ins : (1 : Fin n) ∉ insert u σ := fun h ↦
        Finset.mem_insert.1 h |>.elim (fun hh ↦ hu_ne1 hh.symm) h1
      refine ⟨hinsK, Or.inr ⟨h0ins, ?_⟩⟩
      rw [ite_eq_right hm1]
      right
      refine ⟨h1ins, Finset.mem_insert_of_mem h2, ⟨hlt_last, Finset.mem_insert_of_mem hlast_in⟩,
        fun x hx hxlt ↦ ?_, fun j hj h2j jlt j1 ↦ by
          obtain ⟨hjn, hjmem⟩ := hreq j hj h2j jlt j1
          exact ⟨hjn, Finset.mem_insert_of_mem hjmem⟩⟩
      rcases Finset.mem_insert.1 hx with rfl | hxσ
      · change m < m at hxlt; omega
      · exact hmod x hxσ hxlt
    · rintro ⟨_, hreq_m⟩ ⟨hinsK, hsing | ⟨_, hcond⟩⟩
      · have h0ins : (0 : Fin n) ∈ insert u σ := hsing ▸ Finset.mem_singleton_self 0
        rcases Finset.mem_insert.1 h0ins with h0u | h0σ
        · exact hu_ne0 h0u.symm
        · exact h0 h0σ
      · rw [ite_eq_right hm1] at hcond
        rcases hcond with ⟨h1_ins, _⟩ | ⟨_, _, _, _, _⟩
        · exact h1 (Finset.mem_insert.1 h1_ins |>.elim (fun hh ↦ absurd hh.symm hu_ne1) id)
        · by_cases hm_last : m = n - 1
          · have heq : u = ⟨n - 1, hlt_last⟩ := by apply Fin.ext; simp [u, hm_last]
            exact hu (heq ▸ hlast_in)
          · by_cases hm1' : m % 3 = 1
            · obtain ⟨hjn, hm1_in⟩ := hreq_m hm2 (by omega) hm1'
              have hbad := (cycle_not_adj_succ hn hinsK (Finset.mem_insert_self u σ)).1
              rw [fin_mk_add_one (by omega) hjn] at hbad
              exact hbad (Finset.mem_insert_of_mem hm1_in)
            · by_cases hm2' : m % 3 = 2
              · by_cases hm_eq2 : m = 2
                · have heq : u = 2 := by
                    apply Fin.ext
                    change m = (2 : Fin n).val
                    rw [h2val, hm_eq2]
                  exact hu (heq ▸ h2)
                · have hm1_lt : m - 1 < m := by omega
                  have h2le : 2 ≤ m - 1 := by omega
                  have hm1_ltn : m - 1 < n - 1 := by omega
                  obtain ⟨hjn, hin⟩ := hreq (m - 1) hm1_lt h2le hm1_ltn (by omega)
                  have heq : (⟨m - 1 + 1, hjn⟩ : Fin n) = u := by
                    apply Fin.ext; simp [u]; omega
                  exact hu (heq ▸ hin)
              · have hm_0 : m % 3 = 0 := by omega
                by_cases hm3 : m = 3
                · have hbad := (cycle_not_adj_succ hn hinsK (Finset.mem_insert_self u σ)).2
                  rw [fin_mk_sub_one (by omega) (by omega) hm] at hbad
                  have heq : (⟨m - 1, by omega⟩ : Fin n) = 2 := by
                    apply Fin.ext
                    change m - 1 = (2 : Fin n).val
                    rw [h2val, hm3]
                  exact hbad (Finset.mem_insert_of_mem (heq ▸ h2))
                · have hm2_lt : m - 2 < m := by omega
                  have h2le : 2 ≤ m - 2 := by omega
                  have hm2_ltn : m - 2 < n - 1 := by omega
                  obtain ⟨hjn, hin⟩ := hreq (m - 2) hm2_lt h2le hm2_ltn (by omega)
                  have hbad := (cycle_not_adj_succ hn hinsK (Finset.mem_insert_self u σ)).2
                  rw [fin_mk_sub_one (by omega) (by omega) hm] at hbad
                  have heq : (⟨m - 2 + 1, hjn⟩ : Fin n) = ⟨m - 1, by omega⟩ := by
                    apply Fin.ext; simp; omega
                  exact hbad (Finset.mem_insert_of_mem (heq ▸ hin))

private lemma cycleUnmatched_step_ge_two {n m : ℕ} [NeZero n] (hn : 4 ≤ n) (hm2 : 2 ≤ m)
    (hm : m < n) {σ : Finset (Fin n)} :
    CycleUnmatchedPred n m σ ∧
      (if (⟨m, hm⟩ : Fin n) ∈ σ then ¬ CycleUnmatchedPred n m (σ.erase ⟨m, hm⟩)
       else ¬ CycleUnmatchedPred n m (insert ⟨m, hm⟩ σ)) ↔
      CycleUnmatchedPred n (m + 1) σ := by
  let u : Fin n := ⟨m, hm⟩
  have hm1 : ¬ (m ≤ 1) := by omega
  have hm1' : ¬ (m + 1 ≤ 1) := by omega
  have hu_ne0 : u ≠ 0 := fun h ↦ by have := congrArg Fin.val h; change m = 0 at this; omega
  constructor
  · rintro ⟨⟨hσK, rfl | ⟨h0, hcond⟩⟩, hstep⟩
    · have hun : u ∉ ({0} : Finset (Fin n)) := Finset.notMem_singleton.2 hu_ne0
      rw [ite_eq_right hun] at hstep
      exact ⟨hσK, Or.inl rfl⟩
    · rw [ite_eq_right hm1] at hcond
      refine ⟨hσK, Or.inr ⟨h0, ?_⟩⟩
      rw [ite_eq_right hm1']
      rcases hcond with ⟨h1, hlast, hmod, hreq⟩ | ⟨h1, h2, hlast, hmod, hreq⟩
      · obtain ⟨h_mod, h_req⟩ := (cycleUnmatched_step_branchA_of_pred hn hm2 hm hσK h0 h1 hlast
          hmod hreq).1 hstep
        left
        refine ⟨h1, hlast, fun x hx hlt ↦ ?_, fun j hj h0j jlt j0 ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hxlt | hxeq
          · exact hmod x hx hxlt
          · have hxu : x = u := Fin.ext hxeq
            subst hxu
            exact h_mod.elim id (fun hnot ↦ absurd hx hnot)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjlt | rfl
          · exact hreq j hjlt h0j jlt j0
          · exact h_req h0j jlt j0
      · obtain ⟨h_mod, h_req⟩ := (cycleUnmatched_step_branchB_of_pred hn hm2 hm hσK h0 h1 h2 hlast
          hmod hreq).1 hstep
        right
        refine ⟨h1, h2, hlast, fun x hx hlt ↦ ?_, fun j hj h2j jlt j1 ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hxlt | hxeq
          · exact hmod x hx hxlt
          · have hxu : x = u := Fin.ext hxeq
            subst hxu
            exact h_mod.elim Or.inl (fun h ↦ h.elim Or.inr (fun hnot ↦ absurd hx hnot))
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjlt | rfl
          · exact hreq j hjlt h2j jlt j1
          · exact h_req h2j jlt j1
  · rintro ⟨hσK, rfl | ⟨h0, hcond⟩⟩
    · refine ⟨⟨hσK, Or.inl rfl⟩, ?_⟩
      rw [ite_eq_right (Finset.notMem_singleton.2 hu_ne0)]
      rintro ⟨_, hsing | ⟨h0ins, _⟩⟩
      · have hmem : insert u ({0} : Finset (Fin n)) = {0} := hsing
        have huin : u ∈ ({0} : Finset (Fin n)) := hmem ▸ Finset.mem_insert_self u {0}
        exact hu_ne0 (Finset.mem_singleton.1 huin)
      · exact h0ins (Finset.mem_insert_of_mem (Finset.mem_singleton_self 0))
    · rw [ite_eq_right hm1'] at hcond
      rcases hcond with ⟨h1, hlast, hmod, hreq⟩ | ⟨h1, h2, hlast, hmod, hreq⟩
      · have hmod' : ∀ x ∈ σ, x.1 < m → x.1 % 3 = 1 := fun x hx hxlt ↦
          hmod x hx (Nat.lt_succ_of_lt hxlt)
        have hreq' : ∀ j : ℕ, j < m → 0 < j → j < n - 1 → j % 3 = 0 →
            j + 1 < n - 1 ∧ ∃ h : j + 1 < n, (⟨j + 1, h⟩ : Fin n) ∈ σ :=
          fun j hj h0j jlt j0 ↦ hreq j (Nat.lt_succ_of_lt hj) h0j jlt j0
        refine ⟨⟨hσK, Or.inr ⟨h0, by rw [ite_eq_right hm1]; exact Or.inl ⟨h1, hlast, hmod',
          hreq'⟩⟩⟩,
          (cycleUnmatched_step_branchA_of_pred hn hm2 hm hσK h0 h1 hlast hmod' hreq').2 ?_⟩
        refine ⟨?_, fun h0m hmlt hm0 ↦ hreq m (Nat.lt_succ_self m) h0m hmlt hm0⟩
        by_cases hu : u ∈ σ
        · exact Or.inl (hmod u hu (Nat.lt_succ_self m))
        · exact Or.inr hu
      · have hmod' : ∀ x ∈ σ, x.1 < m → x.1 = n - 1 ∨ x.1 % 3 = 2 := fun x hx hxlt ↦
          hmod x hx (Nat.lt_succ_of_lt hxlt)
        have hreq' : ∀ j : ℕ, j < m → 2 ≤ j → j < n - 1 → j % 3 = 1 →
            ∃ h : j + 1 < n, (⟨j + 1, h⟩ : Fin n) ∈ σ :=
          fun j hj h2j jlt j1 ↦ hreq j (Nat.lt_succ_of_lt hj) h2j jlt j1
        refine ⟨⟨hσK, Or.inr ⟨h0, by
            rw [ite_eq_right hm1]; exact Or.inr ⟨h1, h2, hlast, hmod', hreq'⟩⟩⟩,
          (cycleUnmatched_step_branchB_of_pred hn hm2 hm hσK h0 h1 h2 hlast hmod' hreq').2 ?_⟩
        refine ⟨?_, fun hm2' hmlt hm1' ↦ hreq m (Nat.lt_succ_self m) hm2' hmlt hm1'⟩
        by_cases hu : u ∈ σ
        · rcases hmod u hu (Nat.lt_succ_self m) with heq | hm2'
          · exact Or.inl heq
          · exact Or.inr (Or.inl hm2')
        · exact Or.inr (Or.inr hu)

private lemma mem_lexUnmatched_cycle_eq {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ σ : Finset (Fin n),
      σ ∈ lexUnmatched (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex m ↔
        CycleUnmatchedPred n m σ
  | 0, hm1, _, _ => by omega
  | 1, _, _, σ => cycleUnmatched_one_iff hn
  | 2, _, hmn, σ => by
    let K := (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex
    have ih : ∀ τ, τ ∈ lexUnmatched K 1 ↔ CycleUnmatchedPred n 1 τ :=
      mem_lexUnmatched_cycle_eq hn 1 le_rfl (by omega)
    have hstep := mem_lexUnmatched_succ K (by omega : 1 < n) (σ := σ)
    have h1val : (⟨1, by omega⟩ : Fin n) = (1 : Fin n) := Fin.ext (fin_val_one (by omega)).symm
    simp only [ih, h1val] at hstep
    exact hstep.trans (cycleUnmatched_step_one hn)
  | m + 3, _, hmn, σ => by
    let K := (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex
    have hmn' : m + 2 < n := hmn
    have ih : ∀ τ, τ ∈ lexUnmatched K (m + 2) ↔ CycleUnmatchedPred n (m + 2) τ :=
      mem_lexUnmatched_cycle_eq hn (m + 2) (by omega) hmn'.le
    have hstep := mem_lexUnmatched_succ K hmn' (σ := σ)
    have hge := cycleUnmatched_step_ge_two hn (by omega : 2 ≤ m + 2) hmn' (σ := σ)
    simp only [ih] at hstep
    exact hstep.trans hge

private def cycleCritA (n k : ℕ) (hk : 3 * k ≤ n) : Finset (Fin n) :=
  (Finset.range k).attach.image fun j ↦
    ⟨3 * j.1 + 1, by
      have hj : j.1 < k := Finset.mem_range.1 j.2
      omega⟩

private def cycleCritB (n k : ℕ) (hk : 3 * k ≤ n) : Finset (Fin n) :=
  (Finset.range k).attach.image fun j ↦
    ⟨3 * j.1 + 2, by
      have hj : j.1 < k := Finset.mem_range.1 j.2
      omega⟩

private def cycleCritB2 (n k : ℕ) (hn : n = 3 * k + 2) : Finset (Fin n) :=
  insert ⟨n - 1, by omega⟩ ((Finset.range k).attach.image fun j ↦
    ⟨3 * j.1 + 2, by
      have hj : j.1 < k := Finset.mem_range.1 j.2
      omega⟩)

private lemma card_cycleCritA {n k : ℕ} (hk : 3 * k ≤ n) :
    (cycleCritA n k hk).card = k := by
  rw [cycleCritA, Finset.card_image_of_injective _ (fun a b h ↦ by
    have := congrArg Fin.val h; apply Subtype.ext; change 3 * a.1 + 1 = 3 * b.1 + 1 at this
    omega), Finset.card_attach, Finset.card_range]

private lemma card_cycleCritB {n k : ℕ} (hk : 3 * k ≤ n) :
    (cycleCritB n k hk).card = k := by
  rw [cycleCritB, Finset.card_image_of_injective _ (fun a b h ↦ by
    have := congrArg Fin.val h; apply Subtype.ext; change 3 * a.1 + 2 = 3 * b.1 + 2 at this
    omega), Finset.card_attach, Finset.card_range]

private lemma card_cycleCritB2 {n k : ℕ} (hn : n = 3 * k + 2) :
    (cycleCritB2 n k hn).card = k + 1 := by
  rw [cycleCritB2, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun a b h ↦ by
    have := congrArg Fin.val h; apply Subtype.ext; change 3 * a.1 + 2 = 3 * b.1 + 2 at this
    omega), Finset.card_attach, Finset.card_range]
  intro hmem
  rcases Finset.mem_image.1 hmem with ⟨⟨j, hj⟩, _, hjeq⟩
  rw [Finset.mem_range] at hj
  have := congrArg Fin.val hjeq
  change 3 * j + 2 = n - 1 at this
  omega

private lemma mem_cycleCritA_iff {n k : ℕ} (hk : 3 * k ≤ n) (x : Fin n) :
    x ∈ cycleCritA n k hk ↔ ∃ j, ∃ hj : j < k, x = ⟨3 * j + 1, by
      have : j + 1 ≤ k := hj
      omega⟩ := by
  rw [cycleCritA, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, hj⟩, _, rfl⟩
    exact ⟨j, Finset.mem_range.1 hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, Finset.mem_range.2 hj⟩, Finset.mem_attach _ _, rfl⟩

private lemma mem_cycleCritB_iff {n k : ℕ} (hk : 3 * k ≤ n) (x : Fin n) :
    x ∈ cycleCritB n k hk ↔ ∃ j, ∃ hj : j < k, x = ⟨3 * j + 2, by
      have : j + 1 ≤ k := hj
      omega⟩ := by
  rw [cycleCritB, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, hj⟩, _, rfl⟩
    exact ⟨j, Finset.mem_range.1 hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, Finset.mem_range.2 hj⟩, Finset.mem_attach _ _, rfl⟩

private lemma mem_cycleCritB2_iff {n k : ℕ} (heq : n = 3 * k + 2) (x : Fin n) :
    x ∈ cycleCritB2 n k heq ↔
      x = ⟨n - 1, by omega⟩ ∨ ∃ j, ∃ hj : j < k, x = ⟨3 * j + 2, by
        have : j + 1 ≤ k := hj
        omega⟩ := by
  rw [cycleCritB2, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨⟨j, hj⟩, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, Finset.mem_range.1 hj, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨j, Finset.mem_range.2 hj⟩, Finset.mem_attach _ _, rfl⟩

private lemma cycleCritA_mem_indepComplex {n k : ℕ} (hn : 4 ≤ n) (hk : 3 * k ≤ n) (hk1 : 1 ≤ k) :
    cycleCritA n k hk ∈ (SimpleGraph.cycleGraph n).indepComplex := by
  refine (cycle_mem_indepComplex_iff hn).2 ⟨⟨⟨1, by omega⟩,
    (mem_cycleCritA_iff hk _).2 ⟨0, hk1, rfl⟩⟩, fun u hu v hv huv ↦ ?_⟩
  rcases (mem_cycleCritA_iff hk u).1 hu with ⟨a, ha, rfl⟩
  rcases (mem_cycleCritA_iff hk v).1 hv with ⟨b, hb, rfl⟩
  have ha' : a + 1 ≤ k := ha
  have hb' : b + 1 ≤ k := hb
  by_cases hab : a = b
  · subst hab
    have : NeZero n := ⟨by omega⟩
    rw [sub_self, Fin.val_zero] at huv
    omega
  · exact fin_mk_sub_mk_val_ne_one (by omega) (by omega) (by omega) (by omega) huv

private lemma cycleCritB_mem_indepComplex {n k : ℕ} (hn : 4 ≤ n) (hk : 3 * k ≤ n) (hk1 : 1 ≤ k) :
    cycleCritB n k hk ∈ (SimpleGraph.cycleGraph n).indepComplex := by
  refine (cycle_mem_indepComplex_iff hn).2 ⟨⟨⟨2, by omega⟩,
    (mem_cycleCritB_iff hk _).2 ⟨0, hk1, rfl⟩⟩, fun u hu v hv huv ↦ ?_⟩
  rcases (mem_cycleCritB_iff hk u).1 hu with ⟨a, ha, rfl⟩
  rcases (mem_cycleCritB_iff hk v).1 hv with ⟨b, hb, rfl⟩
  have ha' : a + 1 ≤ k := ha
  have hb' : b + 1 ≤ k := hb
  by_cases hab : a = b
  · subst hab
    have : NeZero n := ⟨by omega⟩
    rw [sub_self, Fin.val_zero] at huv
    omega
  · exact fin_mk_sub_mk_val_ne_one (by omega) (by omega) (by omega) (by omega) huv

private lemma cycleCritB2_mem_indepComplex {n k : ℕ} (hn : 4 ≤ n) (heq : n = 3 * k + 2) :
    cycleCritB2 n k heq ∈ (SimpleGraph.cycleGraph n).indepComplex := by
  refine (cycle_mem_indepComplex_iff hn).2 ⟨Finset.insert_nonempty _ _, fun u hu v hv huv ↦ ?_⟩
  rcases (mem_cycleCritB2_iff heq u).1 hu with rfl | ⟨a, ha, rfl⟩ <;>
    rcases (mem_cycleCritB2_iff heq v).1 hv with rfl | ⟨b, hb, rfl⟩
  · have : NeZero n := ⟨by omega⟩
    rw [sub_self, Fin.val_zero] at huv
    omega
  · have hb' : b + 1 ≤ k := hb
    exact fin_mk_sub_mk_val_ne_one (by omega) (by omega) (by omega) (by omega) huv
  · have ha' : a + 1 ≤ k := ha
    exact fin_mk_sub_mk_val_ne_one (by omega) (by omega) (by omega) (by omega) huv
  · have ha' : a + 1 ≤ k := ha
    have hb' : b + 1 ≤ k := hb
    by_cases hab : a = b
    · subst hab
      have : NeZero n := ⟨by omega⟩
      rw [sub_self, Fin.val_zero] at huv
      omega
    · exact fin_mk_sub_mk_val_ne_one (by omega) (by omega) (by omega) (by omega) huv

private lemma lexCritical_cycle_mem_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n) (σ : Finset (Fin n)) :
    (lexMatching
      (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex).IsCritical σ ↔
      σ ∈ (SimpleGraph.cycleGraph n).indepComplex ∧
        (σ = {0} ∨ 0 ∉ σ ∧
          ((⟨1, by omega⟩ ∈ σ ∧ (∀ h : n - 1 < n, ⟨n - 1, h⟩ ∉ σ) ∧
            (∀ x ∈ σ, x.1 < n → x.1 % 3 = 1) ∧
            (∀ j < n, 0 < j → j < n - 1 → j % 3 = 0 →
              j + 1 < n - 1 ∧ ∃ h : j + 1 < n, ⟨j + 1, h⟩ ∈ σ)) ∨
          (⟨1, by omega⟩ ∉ σ ∧ ⟨2, by omega⟩ ∈ σ ∧
            (∃ h : n - 1 < n, ⟨n - 1, h⟩ ∈ σ) ∧
            (∀ x ∈ σ, x.1 < n → x.1 = n - 1 ∨ x.1 % 3 = 2) ∧
            (∀ j < n, 2 ≤ j → j < n - 1 → j % 3 = 1 → ∃ h : j + 1 < n, ⟨j + 1, h⟩ ∈ σ)))) := by
  rw [lexMatching_isCritical_iff, mem_lexUnmatched_cycle_eq hn n (by omega) le_rfl]
  have hn1 : ¬ (n ≤ 1) := by omega
  constructor
  · rintro ⟨hσK, hsing | ⟨h0, hcond⟩⟩
    · exact ⟨hσK, Or.inl hsing⟩
    · rw [ite_eq_right hn1] at hcond
      rcases hcond with ⟨h1, hlast, hmod, hreq⟩ | ⟨h1, h2, hlast, hmod, hreq⟩
      · have h1eq : (1 : Fin n) = ⟨1, by omega⟩ := Fin.ext (fin_val_one (by omega))
        exact ⟨hσK, Or.inr ⟨h0, Or.inl ⟨h1eq ▸ h1, hlast, hmod, hreq⟩⟩⟩
      · have h1eq : (1 : Fin n) = ⟨1, by omega⟩ := Fin.ext (fin_val_one (by omega))
        have h2eq : (2 : Fin n) = ⟨2, by omega⟩ := Fin.ext (fin_val_two (by omega))
        exact ⟨hσK, Or.inr ⟨h0, Or.inr ⟨fun h ↦ h1 (h1eq ▸ h), h2eq ▸ h2, hlast, hmod, hreq⟩⟩⟩
  · rintro ⟨hσK, hsing | ⟨h0, hcond⟩⟩
    · exact ⟨hσK, Or.inl hsing⟩
    · refine ⟨hσK, Or.inr ⟨h0, ?_⟩⟩
      rw [ite_eq_right hn1]
      rcases hcond with ⟨h1, hlast, hmod, hreq⟩ | ⟨h1, h2, hlast, hmod, hreq⟩
      · have h1eq : (⟨1, by omega⟩ : Fin n) = 1 := Fin.ext (fin_val_one (by omega)).symm
        exact Or.inl ⟨h1eq ▸ h1, hlast, hmod, hreq⟩
      · have h1eq : (⟨1, by omega⟩ : Fin n) = 1 := Fin.ext (fin_val_one (by omega)).symm
        have h2eq : (⟨2, by omega⟩ : Fin n) = 2 := Fin.ext (fin_val_two (by omega)).symm
        exact Or.inr ⟨fun h ↦ h1 (h1eq ▸ h), h2eq ▸ h2, hlast, hmod, hreq⟩

private lemma lexCritical_cycle_3k_iff {n k : ℕ} [NeZero n] (hn : 4 ≤ n) (heq : n = 3 * k)
    {σ : Finset (Fin n)} :
    (lexMatching (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex).IsCritical
      σ ↔ σ = {0} ∨ σ = cycleCritA n k (by omega) ∨ σ = cycleCritB n k (by omega) := by
  rw [lexCritical_cycle_mem_iff hn σ]
  constructor
  · rintro ⟨_, hsing | ⟨_, hcond⟩⟩
    · exact Or.inl hsing
    · rcases hcond with ⟨h1, _, hmod, hreq⟩ | ⟨_, h2, ⟨hlt_last, hlast_in⟩, hmod, hreq⟩
      · right; left
        ext x
        rw [mem_cycleCritA_iff]
        constructor
        · intro hx
          have hxm : x.1 % 3 = 1 := hmod x hx x.2
          refine ⟨x.1 / 3, by omega, Fin.ext (by simp; omega)⟩
        · rintro ⟨j, hj, rfl⟩
          induction j with
          | zero => exact h1
          | succ j _ =>
            obtain ⟨hjn, h_in⟩ := (hreq (3 * j + 3) (by omega) (by omega) (by omega) (by omega)).2
            have h_eq : (⟨3 * j + 3 + 1, hjn⟩ : Fin n) = ⟨3 * (j + 1) + 1, by omega⟩ := by
              apply Fin.ext; simp; omega
            exact h_eq ▸ h_in
      · right; right
        ext x
        rw [mem_cycleCritB_iff]
        constructor
        · intro hx
          rcases hmod x hx x.2 with hlast_x | hxm
          · refine ⟨k - 1, by omega, Fin.ext (by simp; omega)⟩
          · refine ⟨x.1 / 3, by omega, Fin.ext (by simp; omega)⟩
        · rintro ⟨j, hj, rfl⟩
          induction j with
          | zero => exact h2
          | succ j _ =>
            obtain ⟨hjn, h_in⟩ := hreq (3 * j + 4) (by omega) (by omega) (by omega) (by omega)
            have h_eq : (⟨3 * j + 4 + 1, hjn⟩ : Fin n) = ⟨3 * (j + 1) + 2, by omega⟩ := by
              apply Fin.ext; simp; omega
            exact h_eq ▸ h_in
  · rintro (hsing | hca | hcb)
    · rw [hsing]
      exact ⟨(SimpleGraph.cycleGraph n).indepComplex.singleton_mem 0, Or.inl rfl⟩
    · rw [hca]
      refine ⟨cycleCritA_mem_indepComplex hn (by omega) (by omega), Or.inr ⟨?_, Or.inl ?_⟩⟩
      · intro h0
        rcases (mem_cycleCritA_iff _ 0).1 h0 with ⟨j, _, hjeq⟩
        have := congrArg Fin.val hjeq
        rw [Fin.val_zero] at this
        simp at this
      · refine ⟨(mem_cycleCritA_iff _ _).2 ⟨0, by omega, Fin.ext rfl⟩,
          fun hlt hl ↦ ?_, fun x hx _ ↦ ?_, fun j hj h0j hjlt hj0 ↦ ?_⟩
        · rcases (mem_cycleCritA_iff _ _).1 hl with ⟨j, hj, hjeq⟩
          have := congrArg Fin.val hjeq
          change n - 1 = 3 * j + 1 at this
          omega
        · rcases (mem_cycleCritA_iff _ _).1 hx with ⟨j, _, rfl⟩
          change (3 * j + 1) % 3 = 1
          omega
        · exact ⟨by omega, by omega, (mem_cycleCritA_iff _ _).2 ⟨(j + 1) / 3, by omega,
            Fin.ext (by simp; omega)⟩⟩
    · rw [hcb]
      refine ⟨cycleCritB_mem_indepComplex hn (by omega) (by omega), Or.inr ⟨?_, Or.inr ?_⟩⟩
      · intro h0
        rcases (mem_cycleCritB_iff _ 0).1 h0 with ⟨j, _, hjeq⟩
        have := congrArg Fin.val hjeq
        rw [Fin.val_zero] at this
        simp at this
      · refine ⟨fun h1 ↦ ?_, (mem_cycleCritB_iff _ _).2 ⟨0, by omega, Fin.ext rfl⟩,
          ⟨by omega, (mem_cycleCritB_iff _ _).2 ⟨k - 1, by omega, Fin.ext (by simp; omega)⟩⟩,
          fun x hx _ ↦ ?_, fun j hj h2j hjlt hj1 ↦ ?_⟩
        · rcases (mem_cycleCritB_iff _ _).1 h1 with ⟨j, _, hjeq⟩
          have := congrArg Fin.val hjeq
          change 1 = 3 * j + 2 at this
          omega
        · rcases (mem_cycleCritB_iff _ _).1 hx with ⟨j, _, rfl⟩
          right
          change (3 * j + 2) % 3 = 2
          omega
        · exact ⟨by omega, (mem_cycleCritB_iff _ _).2 ⟨(j + 1) / 3, by omega,
            Fin.ext (by simp; omega)⟩⟩

private lemma lexCritical_cycle_3k1_iff {n k : ℕ} [NeZero n] (hn : 4 ≤ n) (heq : n = 3 * k + 1)
    {σ : Finset (Fin n)} :
    (lexMatching (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex).IsCritical
      σ ↔ σ = {0} ∨ σ = cycleCritA n k (by omega) := by
  rw [lexCritical_cycle_mem_iff hn σ]
  have h1val : (1 : Fin n).val = 1 := fin_val_one (by omega)
  constructor
  · rintro ⟨hσK, hsing | ⟨_, hcond⟩⟩
    · exact Or.inl hsing
    · rcases hcond with ⟨h1, hlast, hmod, hreq⟩ | ⟨_, h2, ⟨hlt_last, hlast_in⟩, _, hreq⟩
      · right
        ext x
        rw [mem_cycleCritA_iff]
        constructor
        · intro hx
          have hxm : x.1 % 3 = 1 := hmod x hx x.2
          have hxn : x.1 ≠ n - 1 := fun hxlast ↦
            hlast (by omega) (by convert hx using 1; exact Fin.ext hxlast.symm)
          refine ⟨x.1 / 3, by omega, Fin.ext (by simp; omega)⟩
        · rintro ⟨j, hj, rfl⟩
          induction j with
          | zero => exact h1
          | succ j _ =>
            obtain ⟨hjn, h_in⟩ := (hreq (3 * j + 3) (by omega) (by omega) (by omega) (by omega)).2
            have h_eq : (⟨3 * j + 3 + 1, hjn⟩ : Fin n) = ⟨3 * (j + 1) + 1, by omega⟩ := by
              apply Fin.ext; simp; omega
            exact h_eq ▸ h_in
      · exfalso
        rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
        · have h21 : (⟨2, by omega⟩ : Fin n) + 1 = ⟨n - 1, hlt_last⟩ := by
            apply Fin.ext
            change (2 + (1 : Fin n).val) % n = n - 1
            rw [h1val]
            have : n = 4 := by omega
            subst this; decide
          exact (cycle_not_adj_succ hn hσK h2).1 (h21 ▸ hlast_in)
        · obtain ⟨hjn, h_in⟩ := hreq (n - 3) (by omega) (by omega) (by omega) (by omega)
          have h2eq : (⟨n - 3 + 1, hjn⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
            apply Fin.ext; simp; omega
          have hbad := (cycle_not_adj_succ hn hσK hlast_in).2
          rw [fin_mk_sub_one (by omega) (by omega) hlt_last] at hbad
          exact hbad (h2eq ▸ h_in)
  · rintro (hsing | hca)
    · rw [hsing]
      exact ⟨(SimpleGraph.cycleGraph n).indepComplex.singleton_mem 0, Or.inl rfl⟩
    · rw [hca]
      refine ⟨cycleCritA_mem_indepComplex hn (by omega) (by omega), Or.inr ⟨?_, Or.inl ?_⟩⟩
      · intro h0
        rcases (mem_cycleCritA_iff _ 0).1 h0 with ⟨j, _, hjeq⟩
        have := congrArg Fin.val hjeq
        rw [Fin.val_zero] at this
        simp at this
      · refine ⟨(mem_cycleCritA_iff _ _).2 ⟨0, by omega, Fin.ext rfl⟩,
          fun hlt hl ↦ ?_, fun x hx _ ↦ ?_, fun j hj h0j hjlt hj0 ↦ ?_⟩
        · rcases (mem_cycleCritA_iff _ _).1 hl with ⟨j, hj, hjeq⟩
          have := congrArg Fin.val hjeq
          change n - 1 = 3 * j + 1 at this
          omega
        · rcases (mem_cycleCritA_iff _ _).1 hx with ⟨j, _, rfl⟩
          change (3 * j + 1) % 3 = 1
          omega
        · exact ⟨by omega, by omega, (mem_cycleCritA_iff _ _).2 ⟨(j + 1) / 3, by omega,
            Fin.ext (by simp; omega)⟩⟩

private lemma lexCritical_cycle_3k2_iff {n k : ℕ} [NeZero n] (hn : 4 ≤ n) (heq : n = 3 * k + 2)
    {σ : Finset (Fin n)} :
    (lexMatching (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex).IsCritical
      σ ↔ σ = {0} ∨ σ = cycleCritB2 n k heq := by
  rw [lexCritical_cycle_mem_iff hn σ]
  constructor
  · rintro ⟨_, hsing | ⟨_, hcond⟩⟩
    · exact Or.inl hsing
    · rcases hcond with ⟨_, hlast, _, hreq⟩ | ⟨h1, h2, ⟨hlt_last, hlast_in⟩, hmod, hreq⟩
      · exfalso
        have hlt_bad := (hreq (n - 2) (by omega) (by omega) (by omega) (by omega)).1
        omega
      · right
        ext x
        rw [mem_cycleCritB2_iff]
        constructor
        · intro hx
          rcases hmod x hx x.2 with hlast_x | hxm
          · exact Or.inl (Fin.ext (by simpa using hlast_x))
          · exact Or.inr ⟨x.1 / 3, by omega, Fin.ext (by simp; omega)⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact hlast_in
          · induction j with
            | zero => exact h2
            | succ j _ =>
              obtain ⟨hjn, h_in⟩ := hreq (3 * j + 4) (by omega) (by omega) (by omega) (by omega)
              have h_eq : (⟨3 * j + 4 + 1, hjn⟩ : Fin n) = ⟨3 * (j + 1) + 2, by omega⟩ := by
                apply Fin.ext; simp; omega
              exact h_eq ▸ h_in
  · rintro (hsing | hcb2)
    · rw [hsing]
      exact ⟨(SimpleGraph.cycleGraph n).indepComplex.singleton_mem 0, Or.inl rfl⟩
    · rw [hcb2]
      refine ⟨cycleCritB2_mem_indepComplex hn heq, Or.inr ⟨?_, Or.inr ?_⟩⟩
      · intro h0
        rcases (mem_cycleCritB2_iff heq 0).1 h0 with h0l | ⟨j, _, hjeq⟩
        · have := congrArg Fin.val h0l
          rw [Fin.val_zero] at this
          change 0 = n - 1 at this
          omega
        · have := congrArg Fin.val hjeq
          rw [Fin.val_zero] at this
          simp at this
      · refine ⟨fun h1 ↦ ?_, (mem_cycleCritB2_iff heq _).2 (Or.inr ⟨0, by omega, Fin.ext rfl⟩),
          ⟨by omega, (mem_cycleCritB2_iff heq _).2 (Or.inl rfl)⟩,
          fun x hx _ ↦ ?_, fun j hj h2j hjlt hj1 ↦ ?_⟩
        · rcases (mem_cycleCritB2_iff heq _).1 h1 with h1l | ⟨j, _, hjeq⟩
          · have := congrArg Fin.val h1l
            change 1 = n - 1 at this
            omega
          · have := congrArg Fin.val hjeq
            change 1 = 3 * j + 2 at this
            omega
        · rcases (mem_cycleCritB2_iff heq x).1 hx with rfl | ⟨j, _, rfl⟩
          · exact Or.inl rfl
          · right
            change (3 * j + 2) % 3 = 2
            omega
        · exact ⟨by omega, (mem_cycleCritB2_iff heq _).2 (Or.inr ⟨(j + 1) / 3, by omega,
            Fin.ext (by simp; omega)⟩)⟩

private lemma kozlov_cycle_of_crit_one {n d : ℕ} [NeZero n] (hd : 1 ≤ d)
    (c : Finset (Fin n)) (hcard : c.card = d + 1)
    (hcrit : ∀ σ : Finset (Fin n),
      (lexMatching
        (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex).IsCritical σ ↔
        σ = {0} ∨ σ = c) :
    Nonempty (AbstractSimplicialComplex.Realization
      (SimpleGraph.cycleGraph n).indepComplex ≃ₕ nSphereWedge 1 d) := by
  classical
  have hcne : c ≠ {0} := fun h ↦ by have := congrArg Finset.card h; simp [hcard] at this; omega
  obtain ⟨eB⟩ := exists_homotopyEquiv_sphereBouquet_abstract (SimpleGraph.cycleGraph n).indepComplex
    (Set.toFinite _) (lexMatching_isGradient _) 1 d fun p ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun σ : Finset (Fin n) ↦
          (lexMatching
            (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex).IsCritical σ ∧
            σ.card = p + 1) =
          (if p = 0 then {{0}} else ∅) ∪ (if p = d then {c} else ∅) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hcrit]
        by_cases hp0 : p = 0 <;> by_cases hpd : p = d
        · omega
        · subst hp0
          simp only [↓reduceIte, hpd, Finset.mem_singleton, Finset.notMem_empty, or_false]
          refine ⟨?_, ?_⟩
          · rintro ⟨hσ | hσ, hsc⟩
            · exact hσ
            · exfalso; rw [hσ, hcard] at hsc; omega
          · intro hσ
            rw [hσ]
            exact ⟨Or.inl rfl, Finset.card_singleton 0⟩
        · subst hpd
          simp only [hp0, ↓reduceIte, Finset.notMem_empty, false_or, Finset.mem_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨hσ | hσ, hsc⟩
            · exfalso; rw [hσ, Finset.card_singleton] at hsc; omega
            · exact hσ
          · intro hσ
            rw [hσ]
            exact ⟨Or.inr rfl, hcard⟩
        · simp only [hp0, hpd, ↓reduceIte, Finset.notMem_empty, or_self, iff_false, not_and]
          rintro (hσ | hσ) hsc
          · rw [hσ, Finset.card_singleton] at hsc; exact hp0 (by omega)
          · rw [hσ, hcard] at hsc; exact hpd (by omega)
      rw [hfilt]
      by_cases hp0 : p = 0 <;> by_cases hpd : p = d
      · omega
      · subst hp0; simp [hpd]
      · subst hpd; simp [hp0]
      · simp [hp0, hpd]
  exact ⟨eB.trans sphereBouquetToNSphereWedge.toHomotopyEquiv⟩

private lemma kozlov_cycle_of_crit_two {n d : ℕ} [NeZero n] (hd : 1 ≤ d)
    (c₁ c₂ : Finset (Fin n)) (hc12 : c₁ ≠ c₂) (hc1 : c₁.card = d + 1) (hc2 : c₂.card = d + 1)
    (hcrit : ∀ σ : Finset (Fin n),
      (lexMatching
        (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex).IsCritical σ ↔
        σ = {0} ∨ σ = c₁ ∨ σ = c₂) :
    Nonempty (AbstractSimplicialComplex.Realization
      (SimpleGraph.cycleGraph n).indepComplex ≃ₕ nSphereWedge 2 d) := by
  classical
  obtain ⟨eB⟩ := exists_homotopyEquiv_sphereBouquet_abstract (SimpleGraph.cycleGraph n).indepComplex
    (Set.toFinite _) (lexMatching_isGradient _) 2 d fun p ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun σ : Finset (Fin n) ↦
          (lexMatching
            (SimpleGraph.cycleGraph n).indepComplex.toPreAbstractSimplicialComplex).IsCritical σ ∧
            σ.card = p + 1) =
          (if p = 0 then {{0}} else ∅) ∪ (if p = d then {c₁, c₂} else ∅) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hcrit]
        by_cases hp0 : p = 0 <;> by_cases hpd : p = d
        · omega
        · subst hp0
          simp only [↓reduceIte, hpd, Finset.mem_singleton, Finset.notMem_empty, or_false]
          refine ⟨?_, ?_⟩
          · rintro ⟨hσ | hσ | hσ, hsc⟩
            · exact hσ
            · exfalso; rw [hσ, hc1] at hsc; omega
            · exfalso; rw [hσ, hc2] at hsc; omega
          · intro hσ
            rw [hσ]
            exact ⟨Or.inl rfl, Finset.card_singleton 0⟩
        · subst hpd
          simp only [hp0, ↓reduceIte, Finset.notMem_empty, false_or, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨hσ | hσ | hσ, hsc⟩
            · exfalso; rw [hσ, Finset.card_singleton] at hsc; omega
            · exact Or.inl hσ
            · exact Or.inr hσ
          · rintro (hσ | hσ)
            · rw [hσ]; exact ⟨Or.inr (Or.inl rfl), hc1⟩
            · rw [hσ]; exact ⟨Or.inr (Or.inr rfl), hc2⟩
        · simp only [hp0, hpd, ↓reduceIte, Finset.notMem_empty, or_self, iff_false, not_and]
          rintro (hσ | hσ | hσ) hsc
          · rw [hσ, Finset.card_singleton] at hsc; exact hp0 (by omega)
          · rw [hσ, hc1] at hsc; exact hpd (by omega)
          · rw [hσ, hc2] at hsc; exact hpd (by omega)
      rw [hfilt]
      by_cases hp0 : p = 0 <;> by_cases hpd : p = d
      · omega
      · subst hp0; simp [hpd]
      · subst hpd; simp [hp0, hc12]
      · simp [hp0, hpd]
  exact ⟨eB.trans sphereBouquetToNSphereWedge.toHomotopyEquiv⟩

/-- Kozlov [Proposition 5.2]{Kozlov99} (`n = 3k`, `k ≥ 1`): `|I(C_{3k})| ≃ₕ S^{k-1} ∨ S^{k-1}`
(`nSphereWedge 2 (k - 1)`). -/
theorem kozlov_cycle_indepComplex_3k {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (AbstractSimplicialComplex.Realization
      (SimpleGraph.cycleGraph (3 * k)).indepComplex ≃ₕ nSphereWedge 2 (k - 1)) := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · have htop : (SimpleGraph.cycleGraph 3).indepComplex =
    (⊥ : AbstractSimplicialComplex (Fin 3)) := by
      rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.indepComplex_top]
    let e3 : AbstractSimplicialComplex.Realization
        (SimpleGraph.cycleGraph 3).indepComplex ≃ₜ nSphereWedge 2 0 :=
      ((Eq.rec (motive := fun K _ ↦
        AbstractSimplicialComplex.Realization (SimpleGraph.cycleGraph 3).indepComplex ≃ₜ
        AbstractSimplicialComplex.Realization K) (Homeomorph.refl _) htop).trans
        AbstractSimplicialComplex.realizationBotHomeomorph).trans
        (nSphereWedge_sphereZero_homeomorph 2).symm
    exact ⟨e3.toHomotopyEquiv⟩
  · have hn : 4 ≤ 3 * k := by omega
    have : NeZero (3 * k) := ⟨by omega⟩
    refine kozlov_cycle_of_crit_two (by omega : 1 ≤ k - 1)
      (cycleCritA (3 * k) k le_rfl) (cycleCritB (3 * k) k le_rfl) ?_ ?_ ?_ fun σ ↦
        lexCritical_cycle_3k_iff hn rfl
    · intro h
      have h1 : (⟨1, by omega⟩ : Fin (3 * k)) ∈ cycleCritA (3 * k) k le_rfl :=
        (mem_cycleCritA_iff le_rfl _).2 ⟨0, hk, rfl⟩
      rw [h] at h1
      rcases (mem_cycleCritB_iff le_rfl _).1 h1 with ⟨j, _, hjeq⟩
      have := congrArg Fin.val hjeq
      change 1 = 3 * j + 2 at this
      omega
    · rw [card_cycleCritA]; omega
    · rw [card_cycleCritB]; omega

/-- Kozlov [Proposition 5.2]{Kozlov99} (`n = 3k + 1`, `k ≥ 1`): `|I(C_{3k+1})| ≃ₕ S^{k-1}`
(`nSphereWedge 1 (k - 1)`). -/
theorem kozlov_cycle_indepComplex_3k_add_1 {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (AbstractSimplicialComplex.Realization
      (SimpleGraph.cycleGraph (3 * k + 1)).indepComplex ≃ₕ nSphereWedge 1 (k - 1)) := by
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · exact cycle4_indepComplex_homotopyEquiv
  · have hn : 4 ≤ 3 * k + 1 := by omega
    have : NeZero (3 * k + 1) := ⟨by omega⟩
    refine kozlov_cycle_of_crit_one (by omega : 1 ≤ k - 1)
      (cycleCritA (3 * k + 1) k (by omega)) ?_ fun σ ↦ lexCritical_cycle_3k1_iff hn rfl
    rw [card_cycleCritA]; omega

/-- Kozlov [Proposition 5.2]{Kozlov99} (`n = 3k + 2`, `k ≥ 1`): `|I(C_{3k+2})| ≃ₕ S^k`
(`nSphereWedge 1 k`). -/
theorem kozlov_cycle_indepComplex_3k_add_2 {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (AbstractSimplicialComplex.Realization
      (SimpleGraph.cycleGraph (3 * k + 2)).indepComplex ≃ₕ nSphereWedge 1 k) := by
  have hn : 4 ≤ 3 * k + 2 := by omega
  have : NeZero (3 * k + 2) := ⟨by omega⟩
  refine kozlov_cycle_of_crit_one hk (cycleCritB2 (3 * k + 2) k rfl) ?_ fun σ ↦
    lexCritical_cycle_3k2_iff hn rfl
  rw [card_cycleCritB2]

/-- Sphere multiplicity in Kozlov [Proposition 5.2]{Kozlov99} for `|I(C_n)|`:
`2` for `n = 3k`, `1` otherwise. -/
@[expose] def cycleSphereMult (n : ℕ) : ℕ :=
  if n % 3 = 0 then 2 else 1

/-- Sphere dimension in Kozlov [Proposition 5.2]{Kozlov99} for `|I(C_n)|`:
`n / 3` for `n = 3k + 2`, `n / 3 - 1` otherwise. -/
@[expose] def cycleSphereDim (n : ℕ) : ℕ :=
  if n % 3 = 2 then n / 3 else n / 3 - 1

/-- Homotopy classification of `|I(C_n)|` for all `n ≥ 3` (Kozlov [Proposition 5.2]{Kozlov99}). -/
theorem kozlov_cycle_indepComplex {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (AbstractSimplicialComplex.Realization
      (SimpleGraph.cycleGraph n).indepComplex ≃ₕ
      nSphereWedge (cycleSphereMult n) (cycleSphereDim n)) := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · have hmult : cycleSphereMult n = 2 := by simp [cycleSphereMult, hm0]
    have hdim : cycleSphereDim n = n / 3 - 1 := by simp [cycleSphereDim, hm0]
    have hneq : n = 3 * (n / 3) := by omega
    rw [hmult, hdim]
    obtain ⟨e⟩ := kozlov_cycle_indepComplex_3k (k := n / 3) (by omega)
    have he' : AbstractSimplicialComplex.Realization
        (SimpleGraph.cycleGraph n).indepComplex ≃ₕ nSphereWedge 2 (n / 3 - 1) := by
      have hk : n / 3 - 1 = (3 * (n / 3)) / 3 - 1 := by omega
      clear hk
      exact Eq.rec (motive := fun m (_ : 3 * (n / 3) = m) ↦
        AbstractSimplicialComplex.Realization (SimpleGraph.cycleGraph m).indepComplex ≃ₕ
        nSphereWedge 2 (n / 3 - 1)) e hneq.symm
    exact ⟨he'⟩
  · have hmult : cycleSphereMult n = 1 := by simp [cycleSphereMult, hm1]
    have hdim : cycleSphereDim n = n / 3 - 1 := by simp [cycleSphereDim, hm1]
    have hneq : n = 3 * (n / 3) + 1 := by omega
    rw [hmult, hdim]
    obtain ⟨e⟩ := kozlov_cycle_indepComplex_3k_add_1 (k := n / 3) (by omega)
    exact ⟨Eq.rec (motive := fun m (_ : 3 * (n / 3) + 1 = m) ↦
      AbstractSimplicialComplex.Realization (SimpleGraph.cycleGraph m).indepComplex ≃ₕ
      nSphereWedge 1 (n / 3 - 1)) e hneq.symm⟩
  · have hmult : cycleSphereMult n = 1 := by simp [cycleSphereMult, hm2]
    have hdim : cycleSphereDim n = n / 3 := by simp [cycleSphereDim, hm2]
    have hneq : n = 3 * (n / 3) + 2 := by omega
    rw [hmult, hdim]
    obtain ⟨e⟩ := kozlov_cycle_indepComplex_3k_add_2 (k := n / 3) (by omega)
    exact ⟨Eq.rec (motive := fun m (_ : 3 * (n / 3) + 2 = m) ↦
      AbstractSimplicialComplex.Realization (SimpleGraph.cycleGraph m).indepComplex ≃ₕ
      nSphereWedge 1 (n / 3)) e hneq.symm⟩

end KozlovCycleHomotopy

/-! ### 3. Example 5.5: Explicit Homotopy Types of `|I(L_m[C_n])|` (`m ≥ 1, n ≥ 3`) -/

section Example55

/-- **Example 5.5 (`m = 1`, `L1062-1073`)**: for all `n ≥ 3`,
`|I(L_1[C_n])| ≃ₕ ⋁_{cycleSphereMult n} S^{cycleSphereDim n}`. -/
theorem example_5_5_line_one {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (AbstractSimplicialComplex.Realization
      ((SimpleGraph.pathGraph 1).lexProd (SimpleGraph.cycleGraph n)).indepComplex ≃ₕ
      nSphereWedge (cycleSphereMult n) (cycleSphereDim n)) :=
  theorem_1_4_line_one (kozlov_cycle_indepComplex hn)

/-- **Example 5.5 (`m = 2`, `L1062-1073`)**: for all `n ≥ 3`,
`|I(L_2[C_n])| ≃ₕ (⋁_{cycleSphereMult n} S^{cycleSphereDim n}) ⊔
(⋁_{cycleSphereMult n} S^{cycleSphereDim n})`. -/
theorem example_5_5_line_two {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (AbstractSimplicialComplex.Realization
      ((SimpleGraph.pathGraph 2).lexProd (SimpleGraph.cycleGraph n)).indepComplex ≃ₕ
      nSphereWedge (cycleSphereMult n) (cycleSphereDim n) ⊕
        nSphereWedge (cycleSphereMult n) (cycleSphereDim n)) :=
  theorem_1_4_line_two (kozlov_cycle_indepComplex hn)

/-- **Example 5.5 (`m = 3`, `L1062-1073`)**: for all `n ≥ 3`,
`|I(L_3[C_n])| ≃ₕ (⋁_{(cycleSphereMult n)^2} S^{2·cycleSphereDim n + 1}) ⊔
(⋁_{cycleSphereMult n} S^{cycleSphereDim n})`. -/
theorem example_5_5_line_three {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (AbstractSimplicialComplex.Realization
      ((SimpleGraph.pathGraph 3).lexProd (SimpleGraph.cycleGraph n)).indepComplex ≃ₕ
      nSphereWedge ((cycleSphereMult n) ^ 2) (2 * cycleSphereDim n + 1) ⊕
        nSphereWedge (cycleSphereMult n) (cycleSphereDim n)) :=
  theorem_1_4_line_three (kozlov_cycle_indepComplex hn)

/-- **Example 5.5 (`m ≥ 4`, `L1062-1073`)**: for all `m ≥ 4` and `n ≥ 3`,
`|I(L_m[C_n])| ≃ₕ ⋁_{d = 0}^{m(k+1)} ⋁_{lineCoeff m ν k d} S^d` where
`ν = cycleSphereMult n` and `k = cycleSphereDim n`. -/
theorem example_5_5_line_large {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) :
    Nonempty (AbstractSimplicialComplex.Realization
      ((SimpleGraph.pathGraph m).lexProd (SimpleGraph.cycleGraph n)).indepComplex ≃ₕ
      TauCeti.WedgeSum (fun p : Σ d : Fin (m * (cycleSphereDim n + 1) + 1),
        Fin (lineCoeff m (cycleSphereMult n) (cycleSphereDim n) d) ↦ sphereBase p.1.1)) :=
  theorem_1_4_line_large hm (kozlov_cycle_indepComplex hn)

end Example55

end Papers.arxiv_2303_11984

end
